/-
  Language standards and their reserved keywords (22.14, Annex B).

  The standard selects the keyword set of the lexer and gates the
  constructs that a later standard introduced (in the preprocessor, the
  lexer and the parser).  `` `begin_keywords "spec" `` / `` `end_keywords ``
  change the standard for a region of the source text.
-/
namespace SV

/-- The version specifiers of 22.14, in chronological order. -/
inductive Standard where
  | v1995 | v2001noconfig | v2001 | v2005
  | sv2005 | sv2009 | sv2012 | sv2017 | sv2023
  deriving Repr, Inhabited, BEq, DecidableEq

namespace Standard

def all : List Standard :=
  [.v1995, .v2001noconfig, .v2001, .v2005, .sv2005, .sv2009, .sv2012, .sv2017, .sv2023]

def index : Standard → Nat
  | .v1995 => 0 | .v2001noconfig => 1 | .v2001 => 2 | .v2005 => 3
  | .sv2005 => 4 | .sv2009 => 5 | .sv2012 => 6 | .sv2017 => 7 | .sv2023 => 8

instance : LE Standard := ⟨fun a b => a.index ≤ b.index⟩
instance (a b : Standard) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.index ≤ b.index))

/-- The version specifier, e.g. `1800-2017` (22.14). -/
def spec : Standard → String
  | .v1995 => "1364-1995" | .v2001noconfig => "1364-2001-noconfig"
  | .v2001 => "1364-2001" | .v2005 => "1364-2005"
  | .sv2005 => "1800-2005" | .sv2009 => "1800-2009" | .sv2012 => "1800-2012"
  | .sv2017 => "1800-2017" | .sv2023 => "1800-2023"

instance : ToString Standard := ⟨spec⟩

def ofSpec? (s : String) : Option Standard := all.find? (·.spec == s)

/-- A SystemVerilog (IEEE 1800) standard. -/
def isSV (s : Standard) : Bool := Standard.sv2005 ≤ s

/-- The default for a file, by extension, as in EBMC: `.sv` files are
1800-2017, all others 1364-2005. -/
def ofFile (path : String) : Standard :=
  if path.endsWith ".sv" || path.endsWith ".svh" then .sv2017 else .v2005

end Standard

/-- Keywords of 1364-1995 (22.14.2). -/
def keywords1995 : List String := [
  "always", "and", "assign", "begin", "buf", "bufif0", "bufif1", "case", "casex",
  "casez", "cmos", "deassign", "default", "defparam", "disable", "edge", "else",
  "end", "endcase", "endfunction", "endmodule", "endprimitive", "endspecify",
  "endtable", "endtask", "event", "for", "force", "forever", "fork", "function",
  "highz0", "highz1", "if", "ifnone", "initial", "inout", "input", "integer",
  "join", "large", "macromodule", "medium", "module", "nand", "negedge", "nmos",
  "nor", "not", "notif0", "notif1", "or", "output", "parameter", "pmos",
  "posedge", "primitive", "pull0", "pull1", "pulldown", "pullup", "rcmos",
  "real", "realtime", "reg", "release", "repeat", "rnmos", "rpmos", "rtran",
  "rtranif0", "rtranif1", "scalared", "small", "specify", "specparam",
  "strong0", "strong1", "supply0", "supply1", "table", "task", "time", "tran",
  "tranif0", "tranif1", "tri", "tri0", "tri1", "triand", "trior", "trireg",
  "vectored", "wait", "wand", "weak0", "weak1", "while", "wire", "wor", "xnor",
  "xor"]

/-- Added by 1364-2001 without configurations (22.14.4). -/
def keywords2001noconfig : List String := [
  "automatic", "endgenerate", "generate", "genvar", "localparam",
  "noshowcancelled", "pulsestyle_ondetect", "pulsestyle_onevent",
  "showcancelled", "signed", "unsigned"]

/-- Added by configurations in 1364-2001 (22.14.3). -/
def keywordsConfig : List String := [
  "cell", "config", "design", "endconfig", "incdir", "include", "instance",
  "liblist", "library", "use"]

/-- Added by 1364-2005 (22.14.5). -/
def keywords2005 : List String := ["uwire"]

/-- Added by 1800-2005 (22.14.6). -/
def keywordsSV2005 : List String := [
  "alias", "always_comb", "always_ff", "always_latch", "assert", "assume",
  "before", "bind", "bins", "binsof", "bit", "break", "byte", "chandle", "class",
  "clocking", "const", "constraint", "context", "continue", "cover",
  "covergroup", "coverpoint", "cross", "dist", "do", "endclass", "endclocking",
  "endgroup", "endinterface", "endpackage", "endprogram", "endproperty",
  "endsequence", "enum", "expect", "export", "extends", "extern", "final",
  "first_match", "foreach", "forkjoin", "iff", "ignore_bins", "illegal_bins",
  "import", "inside", "int", "interface", "intersect", "join_any", "join_none",
  "local", "logic", "longint", "matches", "modport", "new", "null", "package",
  "packed", "priority", "program", "property", "protected", "pure", "rand",
  "randc", "randcase", "randsequence", "ref", "return", "sequence", "shortint",
  "shortreal", "solve", "static", "string", "struct", "super", "tagged", "this",
  "throughout", "timeprecision", "timeunit", "type", "typedef", "union",
  "unique", "var", "virtual", "void", "wait_order", "wildcard", "with",
  "within"]

/-- Added by 1800-2009 (22.14.7). -/
def keywordsSV2009 : List String := [
  "accept_on", "checker", "endchecker", "eventually", "global", "implies",
  "let", "nexttime", "reject_on", "restrict", "s_always", "s_eventually",
  "s_nexttime", "s_until", "s_until_with", "strong", "sync_accept_on",
  "sync_reject_on", "unique0", "until", "until_with", "untyped", "weak"]

/-- Added by 1800-2012 (22.14.8); 1800-2017 and 1800-2023 add none. -/
def keywordsSV2012 : List String := ["implements", "interconnect", "nettype", "soft"]

/-- The reserved keywords of a standard. -/
def Standard.keywords (s : Standard) : List String :=
  keywords1995 ++
  (if Standard.v2001noconfig ≤ s then keywords2001noconfig else []) ++
  (if Standard.v2001 ≤ s then keywordsConfig else []) ++
  (if Standard.v2005 ≤ s then keywords2005 else []) ++
  (if Standard.sv2005 ≤ s then keywordsSV2005 else []) ++
  (if Standard.sv2009 ≤ s then keywordsSV2009 else []) ++
  (if Standard.sv2012 ≤ s then keywordsSV2012 else [])

end SV
