module

public import EffectiveTopos.Topos.NumericalMeaning

set_option linter.style.header false

/-!
# Arithmetic and function objects in the effective topos

These examples exercise the interpretation on global points, the NNO successor,
native indices, and evaluation of computable functions. No large Gödel index is evaluated.
-/

@[expose] public section

universe v

namespace EffectiveTopos.NumericalExamples

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

def addConstant (k : ℕ) : TotalComputableFunction :=
  ⟨fun n => n + k, (Primrec.nat_add.comp Primrec.id (Primrec.const k)).to_comp⟩

def multiplyConstant (k : ℕ) : TotalComputableFunction :=
  ⟨fun n => n * k, (Primrec.nat_mul.comp Primrec.id (Primrec.const k)).to_comp⟩

def square : TotalComputableFunction :=
  ⟨fun n => n * n, (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp⟩

example (n k : ℕ) :
    naturalPoint.{v} n ≫ numericalMap (addConstant k) = naturalPoint (n + k) := by
  simp [addConstant]

example (n k : ℕ) :
    naturalPoint.{v} n ≫ numericalMap (multiplyConstant k) = naturalPoint (n * k) := by
  simp [multiplyConstant]

example (n : ℕ) : naturalPoint.{v} n ≫ numericalMap square = naturalPoint (n * n) := by
  simp [square]

-- Composition has its ordinary order: double first, then add one.
example (n : ℕ) :
    naturalPoint.{v} n ≫ numericalMap (multiplyConstant 2) ≫ numericalMap (addConstant 1) =
      naturalPoint (n * 2 + 1) := by
  rw [← Category.assoc]
  simp [multiplyConstant, addConstant]

-- The existing NNO successor agrees with the computability interpretation.
example (n : ℕ) : naturalPoint.{v} n ≫ naturalSucc = naturalPoint (n + 1) := by simp

example : numericalMap.{v} (addConstant 0) = 𝟙 naturalNumbers := by
  have h : addConstant 0 = TotalComputableFunction.id :=
    TotalComputableFunction.ext (by simp [addConstant])
  rw [h, numericalMap_id]

-- Every categorical numerical map comes with one native program working on every input.
example (h : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    ∃ e, ∀ n, TuringMachine.universal e n = Part.some (numericalHomEquiv h n) :=
  ⟨(numericalHomEquiv h).nativeIndex, (numericalHomEquiv h).nativeIndex_spec⟩

-- Program indices themselves are not elements of the function object: functions are.
example (e : ℕ) (f : TotalComputableFunction) :
    Assembly.computableFunctions.{v}.realizes e (ULift.up f) ↔
      ∀ n, TuringMachine.universal e n = Part.some (f n) := Iff.rfl

example (n : ℕ) :
    Assembly.computableEvaluation ((ULift.up square, ULift.up n) :
      Assembly.product Assembly.computableFunctions.{v} Assembly.naturalNumbers.{v}) =
        ULift.up (n * n) := rfl

-- The explicit function assembly represents families parameterized by arbitrary quotient objects.
example (Z : NativeExactCompletion.{v}) :
    (product Z naturalNumbers ⟶ naturalNumbers) ≃ (Z ⟶ computableFunctionObject) :=
  numericalExponentialHomEquiv Z

example : (⊤_ NativeExactCompletion.{v} ⟶ naturalNumbers) ≃ ℕ := naturalGlobalElementsEquiv

example : (⊤_ NativeExactCompletion.{v} ⟶ (ihom naturalNumbers).obj naturalNumbers) ≃
    TotalComputableFunction := naturalExponentialGlobalElementsEquiv

end

end EffectiveTopos.NumericalExamples
