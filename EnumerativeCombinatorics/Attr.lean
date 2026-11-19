module

public meta import Lean

/-!
# The `enumerative_combinatorics` tag attribute

Records on a declaration the label of the definition or result of Stanley's
*Enumerative Combinatorics* that it formalizes. It sits on the declarations whose
statements together give that definition or result, not on auxiliary lemmas.

It is written as the attribute name followed by the label in quotes, on the line
above the declaration.
-/

public meta section

open Lean

/-- Attaches a label to a declaration: the attribute name, then the label in
quotes. -/
syntax (name := enumerative_combinatorics) "enumerative_combinatorics " str : attr

initialize Lean.registerBuiltinAttribute {
  name  := `enumerative_combinatorics
  descr := "marks a declaration as formalizing a blueprint entity"
  add   := fun _ _ _ => pure ()
}

end
