#!/usr/bin/env python3
"""Classify the TLA+ corpus by the language features each model uses.

A "model" is a (module, cfg) pair listed in an Examples manifest.json
with mode "exhaustive search", i.e. something TLC can check.  For each
model, the root module and all modules it EXTENDS or INSTANCEs are
scanned (comments removed) with regular expressions.  The model is
counted as inside the finite subset of doc/tla-subset.md if none of the
rejected features is found.

This is a static estimate: it does not evaluate anything.  The actual
acceptance rate of ebmc is measured by scripts/tla-crosscheck.py.

Usage: classify.py [--tsv out.tsv] > MANIFEST-table.md
"""

import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXAMPLES = os.path.join(HERE, "examples")
LIBDIRS = [os.path.join(HERE, "standard"),
           os.path.join(HERE, "community", "modules")]

# modules that the front-end implements natively
NATIVE = {"Naturals", "Integers", "FiniteSets", "TLC", "TLAPS"}


def strip_comments(text):
    out = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("*)", i):
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("\\*", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"' and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def module_body(text):
    # everything between the ---- MODULE header and the ==== footer
    m = re.search(r"-{4,}\s*MODULE\s+\w+\s*-{4,}", text)
    if m:
        text = text[m.end():]
    m = re.search(r"^={4,}", text, re.M)
    if m:
        text = text[:m.start()]
    return text


# Feature name -> regex.  Features marked in REJECTED are outside the
# finite subset.
FEATURES = [
    ("Seq", r"\bSeq\s*\(|\b(Append|Len|Head|Tail|SubSeq|SelectSeq)\s*\(|"
            r"\\o\b|\\circ\b"),
    ("records", r"\[\s*\w+\s*\|->|\.\s*[A-Za-z_]\w*"),
    ("record-sets", r"\[\s*\w+\s*:\s*[^\]]"),
    ("function-sets", r"(?<!\|)->"),
    ("tuples", r"<<"),
    ("CHOOSE", r"\bCHOOSE\b"),
    ("quantifiers", r"\\E\b|\\A\b|\\exists\b|\\forall\b"),
    ("fairness", r"\b[WS]F_"),
    ("temporal", r"\[\]\s*[^\[]|<>|~>"),
    ("ENABLED", r"\bENABLED\b"),
    ("INSTANCE", r"\bINSTANCE\b"),
    ("INSTANCE-WITH", r"\bINSTANCE\s+\w+\s+WITH\b"),
    ("named-INSTANCE", r"==\s*INSTANCE\b"),
    ("parameterized-INSTANCE", r"\w+\s*\([^()]*\)\s*==\s*INSTANCE\b"),
    ("RECURSIVE", r"\bRECURSIVE\b"),
    ("recursive-function", None),     # computed separately
    ("LAMBDA", r"\bLAMBDA\b"),
    ("higher-order", r"\w+\s*\(\s*[^()]*\b\w+\s*\(\s*_"),
    ("EE/AA", r"\\EE\b|\\AA\b"),
    ("action-composition", r"\\cdot\b"),
    ("proofs", r"\bPROOF\b|\bOBVIOUS\b|\bQED\b|<\d+>|\bBY\b"),
    ("THEOREM", r"\bTHEOREM\b|\bLEMMA\b|\bCOROLLARY\b|\bPROPOSITION\b"),
    ("ASSUME", r"\bASSUME\b|\bASSUMPTION\b"),
    ("SUBSET", r"\bSUBSET\b"),
    ("UNION", r"\bUNION\b"),
    ("LET", r"\bLET\b"),
    ("CASE", r"\bCASE\b"),
    ("strings", r'"'),
    ("div-mod", r"\\div\b|%"),
    ("Reals", r"\bReal\b"),
    ("TLC-fn-ops", r":>|@@"),
    ("TLC-unsupported", r"\b(ToString|TLCGet|TLCSet|RandomElement|"
                        r"JavaTime|TLCEval|Any|SortSeq)\b"),
    ("infinite-quantifier", r"\\[EA]\s+[\w\s,<>]+\\in\s+(Nat|Int)\b|"
                            r"CHOOSE\s+\w+\s*\\in\s+(Nat|Int)\b"),
]

REJECTED = {"Seq", "parameterized-INSTANCE", "RECURSIVE",
            "recursive-function", "LAMBDA", "higher-order", "EE/AA",
            "action-composition", "proofs", "Reals", "TLC-unsupported",
            "infinite-quantifier", "other-modules", "cfg-ACTION_CONSTRAINT",
            "cfg-POSTCONDITION", "missing-module"}

CFG_FEATURES = ["CONSTRAINT", "ACTION_CONSTRAINT", "SYMMETRY", "VIEW",
                "ALIAS", "POSTCONDITION", "PROPERTY", "PROPERTIES",
                "CHECK_DEADLOCK"]


def recursive_function(body):
    for m in re.finditer(r"^\s*(\w+)\s*\[[^\]\n]*\\in[^\]\n]*\]\s*==",
                         body, re.M):
        name = m.group(1)
        rest = body[m.end():m.end() + 2000]
        nxt = re.search(r"^\S", rest, re.M)
        rhs = rest[:nxt.start()] if nxt else rest
        if re.search(r"\b" + re.escape(name) + r"\s*\[", rhs):
            return True
    return False


def find_module(name, specdir):
    for d in [specdir] + LIBDIRS:
        p = os.path.join(d, name + ".tla")
        if os.path.isfile(p):
            return p
    return None


def imports(body):
    names = []
    for m in re.finditer(r"\bEXTENDS\s+(\w+(\s*,\s*\w+)*)", body):
        names += [x.strip() for x in m.group(1).split(",") if x.strip()]
    for m in re.finditer(r"\bINSTANCE\s+(\w+)", body):
        names.append(m.group(1))
    return names


def scan_model(root, cfg):
    specdir = os.path.dirname(root)
    feats = set()
    seen = set()
    todo = [os.path.splitext(os.path.basename(root))[0]]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name in ("Sequences",):
            # only usage counts, see the Seq feature
            continue
        if name in NATIVE:
            continue
        path = find_module(name, specdir)
        if path is None:
            feats.add("missing-module")
            continue
        if os.path.dirname(path) != specdir:
            feats.add("other-modules")
            continue
        with open(path, errors="replace") as f:
            body = module_body(strip_comments(f.read()))
        for fname, rx in FEATURES:
            if rx and re.search(rx, body, re.M):
                feats.add(fname)
        if recursive_function(body):
            feats.add("recursive-function")
        todo += imports(body)
    if cfg and os.path.isfile(cfg):
        with open(cfg, errors="replace") as f:
            ctext = strip_comments(f.read())
        for k in CFG_FEATURES:
            if re.search(r"\b" + k + r"\b", ctext):
                feats.add("cfg-" + k)
    return feats


def main():
    tsv = None
    if len(sys.argv) > 2 and sys.argv[1] == "--tsv":
        tsv = open(sys.argv[2], "w")
    rows = []
    for spec in sorted(os.listdir(os.path.join(EXAMPLES, "specifications"))):
        mf = os.path.join(EXAMPLES, "specifications", spec, "manifest.json")
        if not os.path.isfile(mf):
            continue
        with open(mf) as f:
            manifest = json.load(f)
        for module in manifest["modules"]:
            for model in module["models"]:
                if model["mode"] != "exhaustive search":
                    continue
                root = os.path.join(EXAMPLES, module["path"])
                cfg = os.path.join(EXAMPLES, model["path"])
                feats = scan_model(root, cfg)
                pluscal = "pluscal" in module.get("features", [])
                rej = sorted(feats & REJECTED)
                rows.append((spec, module["path"], model["path"],
                             model["result"], pluscal, sorted(feats), rej))
    n = len(rows)
    inside = sum(1 for r in rows if not r[6])
    specs = sorted({r[0] for r in rows})
    specs_inside = sorted({r[0] for r in rows if not r[6]})
    print("Models (exhaustive-search TLC models): %d" % n)
    print("Inside the finite subset: %d (%.1f%%)" % (inside, 100.0 * inside / n))
    print("Spec directories with at least one model: %d" % len(specs))
    print("Spec directories with at least one in-subset model: %d (%.1f%%)"
          % (len(specs_inside), 100.0 * len(specs_inside) / len(specs)))
    print()
    counts = {}
    for r in rows:
        for x in r[5]:
            counts[x] = counts.get(x, 0) + 1
    rcounts = {}
    for r in rows:
        for x in r[6]:
            rcounts[x] = rcounts.get(x, 0) + 1
    print("| feature | models using it | rejected |")
    print("|---|---|---|")
    for k in sorted(counts, key=lambda k: -counts[k]):
        print("| %s | %d | %s |" % (k, counts[k], "yes" if k in REJECTED else ""))
    print()
    only = {}
    for r in rows:
        if len(r[6]) == 1:
            only[r[6][0]] = only.get(r[6][0], 0) + 1
    print("Models rejected for exactly one reason:")
    print()
    for k in sorted(only, key=lambda k: -only[k]):
        print("- %s: %d" % (k, only[k]))
    print()
    print("| model | TLC result | PlusCal | in subset | rejected because | features |")
    print("|---|---|---|---|---|---|")
    for r in rows:
        print("| %s | %s | %s | %s | %s | %s |" % (
            r[2].replace("specifications/", ""), r[3],
            "yes" if r[4] else "", "no" if r[6] else "yes",
            ", ".join(r[6]), ", ".join(x for x in r[5] if x not in REJECTED)))
        if tsv:
            tsv.write("\t".join([r[1], r[2], r[3],
                                 "no" if r[6] else "yes",
                                 ",".join(r[6])]) + "\n")


if __name__ == "__main__":
    main()
