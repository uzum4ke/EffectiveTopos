module

public import EffectiveTopos.Computability.Kleene.ConstantCode

/-!
# A literal program computing the specializer

`specialize` is already an executable primitive-recursive operation on indices.
Here it is represented by a specific partial-recursive program, constructed
from arithmetic and the constant-program generator rather than chosen from a
code-existence theorem.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Kleene

open Nat.Partrec

theorem index_pair (c d : Code) :
    index (.pair c d) = 4 * Nat.pair (index c) (index d) + 4 := by
  simp [index, Code.encodeCode_eq, Code.encodeCode]
  omega

theorem index_comp (c d : Code) :
    index (.comp c d) = 4 * Nat.pair (index c) (index d) + 6 := by
  simp [index, Code.encodeCode_eq, Code.encodeCode]
  omega

theorem specialize_eq (e a : ℕ) :
    specialize e a =
      4 * Nat.pair e (4 * Nat.pair (index (Code.const a)) (index Code.id) + 4) + 6 := by
  simp only [specialize, Code.curry, index_comp, index_pair, index_program]

def pairIndexCode : Code :=
  .comp addCode (.pair (.comp doubleCode doubleCode) (Code.const 4))

@[simp]
theorem pairIndexCode_eval (n : ℕ) :
    pairIndexCode.eval n = Part.some (4 * n + 4) := by
  simp [pairIndexCode]
  omega

/-- A closed program computing `(e,a) ↦ specialize e a`. -/
def specializerCode : Code :=
  .comp nextConstantIndexCode
    (.pair .left
      (.comp pairIndexCode
        (.pair (.comp constantIndexCode .right) (Code.const (index Code.id)))))

@[simp]
theorem specializerCode_eval (e a : ℕ) :
    specializerCode.eval (Nat.pair e a) = Part.some (specialize e a) := by
  simp [specializerCode, specialize_eq]

end EffectiveTopos.Computability.Kleene
