/-
  Documents: printed output that is built as a tree of pieces and
  written piece by piece (`Doc.write`), so that printing a tree does not
  build its text as one string.  The printers of parse trees
  (`parser/Show.lean`, `svtype --show-parse`) and of annotated trees
  (`elaboration/Print.lean`, `svtype`) produce documents: their size is
  linear in the size of the tree, and the text can be quadratic in the
  nesting depth because of the indentation.
-/

namespace SV

inductive Doc where
  /-- a piece of text -/
  | text (s : String)
  /-- the indentation of nesting depth `n`: `2 * n` spaces -/
  | indent (n : Nat)
  /-- the pieces in order -/
  | cat (ds : List Doc)
  deriving Inhabited

namespace Doc

def nil : Doc := .cat []

instance : Append Doc := ⟨fun a b => .cat [a, b]⟩

instance : HAppend Doc String Doc := ⟨fun a s => .cat [a, .text s]⟩

instance : Coe String Doc := ⟨.text⟩

/-- The text of an indentation of nesting depth `n`. -/
def spaces (n : Nat) : String := "".pushn ' ' (2 * n)

/-- Write the pieces of `d` with `out`, in order. -/
def write [Monad m] (out : String → m Unit) (d : Doc) : m Unit :=
  match d with
  | .text s => out s
  | .indent n => out (spaces n)
  | .cat ds => do
    for ⟨x, _⟩ in ds.attach do
      write out x
termination_by d
decreasing_by have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega

/-- The text of `d`. -/
def render (d : Doc) : String :=
  (write (m := StateM String) (fun s => modify (· ++ s)) d |>.run "").2

end Doc

/-- The pieces as one document. -/
def _root_.List.joinDoc (ds : List Doc) : Doc := .cat ds

end SV
