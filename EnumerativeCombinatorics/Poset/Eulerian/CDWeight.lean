/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions

/-!
# The weight of a `cd`-word (Section 3.17, p. 361)

`cdWeight w`: the weight of a `cd`-word, with `deg c = 1` and `deg d = 2`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The weight of a `cd`-word: `deg c = 1`, `deg d = 2`. -/
@[enumerative_combinatorics "def_3_17_p361_cd_weight"]
def cdWeight (w : List CDLetter) : ℕ :=
  (w.map fun x => match x with | .c => 1 | .d => 2).sum

end EnumerativeCombinatorics
