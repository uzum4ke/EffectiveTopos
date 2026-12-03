module

public import EffectiveTopos.Computability.Kleene.Numbering

/-!
# An explicit program for the constant-program generator

The code in this file computes the numerical index of `Code.const n`.
It is built from the actual partial-recursive syntax, without selecting a
program from a proposition asserting that one exists.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Kleene

open Nat.Partrec

/-- Addition by primitive recursion on the second component of the input pair. -/
def addCode : Code := .prec Code.id (.comp .succ (.comp .right .right))

@[simp]
theorem addCode_eval (a b : ℕ) : addCode.eval (Nat.pair a b) = Part.some (a + b) := by
  change (Code.prec _ _).eval (Nat.pair a b) = _
  induction b with
  | zero => simp [Code.eval_prec_zero]
  | succ b ih =>
    simp [Code.eval_prec_succ, ih, Nat.add_assoc]

def doubleCode : Code := .comp addCode (.pair Code.id Code.id)

@[simp]
theorem doubleCode_eval (n : ℕ) : doubleCode.eval n = Part.some (2 * n) := by
  simp [doubleCode, ← two_mul]

/-- The arithmetic used in the Gödel index of `Code.comp Code.succ c`. -/
def nextConstantIndexCode : Code :=
  .comp addCode (.pair (.comp doubleCode doubleCode) (Code.const 6))

@[simp]
theorem nextConstantIndexCode_eval (n : ℕ) :
    nextConstantIndexCode.eval n = Part.some (4 * n + 6) := by
  simp [nextConstantIndexCode]
  omega

/-- Update the index of `Code.const n` to the index of `Code.const (n + 1)`. -/
def constantIndexStep : Code :=
  .comp nextConstantIndexCode (.pair (Code.const 1) (.comp .right .right))

@[simp]
theorem constantIndexStep_eval (a n previous : ℕ) :
    constantIndexStep.eval (Nat.pair a (Nat.pair n previous)) =
      Part.some (4 * Nat.pair 1 previous + 6) := by
  simp [constantIndexStep]

theorem constant_index_succ (n : ℕ) :
    index (Code.const (n + 1)) = 4 * Nat.pair 1 (index (Code.const n)) + 6 := by
  simp [index, Code.encodeCode_eq, Code.const, Code.encodeCode]
  omega

theorem constantIndexCore_eval (a n : ℕ) :
    (Code.prec (Code.const 0) constantIndexStep).eval (Nat.pair a n) =
      Part.some (index (Code.const n)) := by
  induction n with
  | zero =>
    simp only [Code.eval_prec_zero, Code.eval_const]
    rfl
  | succ n ih => simp [Code.eval_prec_succ, ih, constant_index_succ]

/-- A closed, explicit program implementing `n ↦ index (Code.const n)`. -/
def constantIndexCode : Code :=
  .comp (.prec (Code.const 0) constantIndexStep) (.pair (Code.const 0) Code.id)

@[simp]
theorem constantIndexCode_eval (n : ℕ) :
    constantIndexCode.eval n = Part.some (index (Code.const n)) := by
  simp [constantIndexCode, constantIndexCore_eval]

end EffectiveTopos.Computability.Kleene
