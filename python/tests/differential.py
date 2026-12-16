"""Differential test of pyebmc against the ebmc command line.

For each CORE test descriptor of the regression suites whose options
pyebmc can express, the model is run through the ebmc binary
(--json-result) and through pyebmc. The status of every property has to
agree.

Usage: python3 differential.py [--ebmc PATH] [--timeout SECONDS] [DIR ...]

Each pyebmc run is a subprocess, so that a crash of the engine is
reported as a failure of one test and does not end the sweep.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def parse_desc(desc: Path) -> Optional[Tuple[str, List[str]]]:
    """Returns the model and its options, or None if the test is not
    supported by the comparison."""
    lines = desc.read_text().splitlines()
    if len(lines) < 3 or not lines[0].startswith("CORE"):
        return None
    model = lines[1].strip()
    options = lines[2].split()
    if not (model.endswith((".sv", ".v", ".smv")) and (desc.parent / model).exists()):
        return None
    return model, options


def translate(options: List[str]) -> Optional[Dict[str, object]]:
    """The options of ebmc as arguments of check_property."""
    result: Dict[str, object] = {"engine": "bmc", "bound": None, "top": None}
    i = 0
    while i < len(options):
        o = options[i]
        if o == "--bound" and i + 1 < len(options):
            if not options[i + 1].isdigit():
                return None
            result["bound"] = int(options[i + 1])
            i += 2
        elif o in ("--top", "--module") and i + 1 < len(options):
            result["top"] = options[i + 1]
            i += 2
        elif o == "--bdd":
            result["engine"] = "bdd"
            i += 1
        elif o == "--ic3":
            result["engine"] = "ic3"
            i += 1
        elif o == "--k-induction":
            result["engine"] = "k-induction"
            i += 1
        else:
            return None
    if result["engine"] == "bmc" and result["bound"] is None:
        return None  # the heuristic engine selection is not exposed
    return result


def normalize(status: str) -> str:
    return status.split(" up to")[0].split(":")[0].strip()


def pyebmc_statuses(model: str, args: Dict[str, object]) -> Dict[str, str]:
    sys.path.insert(0, str(HERE.parent))
    import pyebmc

    status_names = {
        "proved": "PROVED",
        "proved_up_to_bound": "PROVED",
        "refuted": "REFUTED",
        "refuted_up_to_bound": "REFUTED",
        "unknown": "UNKNOWN",
        "unsupported": "UNSUPPORTED",
        "inconclusive": "INCONCLUSIVE",
        "failure": "FAILURE",
        "dropped": "DROPPED",
        "assumed": "ASSUMED",
    }

    with pyebmc.Design() as design:
        if model.endswith(".smv"):
            design.read_smv(model)
        else:
            design.read_verilog(model)
        if args["top"]:
            design.set_top(str(args["top"]))
        design.elaborate()
        kwargs: Dict[str, object] = {"engine": pyebmc.Engine(args["engine"])}
        if args["bound"] is not None:
            kwargs["bound"] = args["bound"]
        design.check_property(**kwargs)  # type: ignore[arg-type]
        return {
            p.identifier: status_names[p.status.value]
            for p in design.properties
            if p.status is not pyebmc.PropertyStatus.DISABLED
        }


def run_worker(desc: Path) -> int:
    parsed = parse_desc(desc)
    assert parsed is not None
    args = translate(parsed[1])
    assert args is not None
    os.chdir(desc.parent)
    print(json.dumps(pyebmc_statuses(parsed[0], args)))
    return 0


def cli_statuses(
    ebmc: Path, desc: Path, model: str, options: List[str], timeout: float
) -> Optional[Dict[str, str]]:
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "result.json"
        command = [str(ebmc), model, *options, "--json-result", str(out)]
        try:
            subprocess.run(
                command,
                cwd=desc.parent,
                capture_output=True,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return None
        if not out.exists():
            return None
        data = json.loads(out.read_text())
        return {
            p["identifier"]: normalize(p["status"])
            for p in data["properties"]
            if p["status"] != "DISABLED"
        }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--worker", type=Path)
    parser.add_argument("--ebmc", type=Path, default=ROOT / "src/ebmc/ebmc")
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("dirs", nargs="*", type=Path)
    options = parser.parse_args()

    if options.worker:
        return run_worker(options.worker)

    dirs = options.dirs or [ROOT / "regression/ebmc", ROOT / "regression/verilog"]
    total = agree = skipped = 0

    for desc in sorted(p for d in dirs for p in d.rglob("*.desc")):
        parsed = parse_desc(desc)
        args = translate(parsed[1]) if parsed else None
        if parsed is None or args is None:
            skipped += 1
            continue

        model, ebmc_options = parsed
        expected = cli_statuses(options.ebmc, desc, model, ebmc_options, options.timeout)
        if expected is None:
            skipped += 1
            continue

        total += 1
        try:
            run = subprocess.run(
                [sys.executable, __file__, "--worker", str(desc)],
                capture_output=True,
                text=True,
                timeout=options.timeout,
            )
            actual = json.loads(run.stdout) if run.returncode == 0 else None
            error = run.stderr.strip().splitlines()[-1:] if run.returncode else []
        except subprocess.TimeoutExpired:
            actual, error = None, ["timeout"]

        if actual == expected:
            agree += 1
        else:
            print(f"DIFF {desc.relative_to(ROOT)}: {' '.join(ebmc_options)}")
            print(f"  ebmc:    {expected}")
            print(f"  pyebmc:  {actual} {' '.join(error)}")

    print(f"{agree}/{total} agree, {skipped} skipped")
    return 0 if agree == total else 1


if __name__ == "__main__":
    sys.exit(main())
