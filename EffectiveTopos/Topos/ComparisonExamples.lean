module

public import EffectiveTopos.Topos

set_option linter.style.header false

/-!
# Using the native/reference equivalence

The checks include unchanged numerical functions at the assembly level,
compatibility of successor on points, and recursion into arbitrary reference
quotient objects. They are polymorphic in the carrier universe.
-/

@[expose] public section

universe v

namespace EffectiveTopos.ComparisonExamples

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

-- Translating the tracker retains every input and output realizer.
example (X : NativeAssembly.{v}) (a : ℕ) (x : X) :
    (Assembly.nativeReferenceEquivalence.functor.obj X).realizes a x ↔ X.realizes a x := Iff.rfl

example (f : TotalComputableFunction) (n : ℕ) :
    Assembly.nativeReferenceEquivalence.functor.map (Assembly.numericalMap.{v} f) (ULift.up n) =
      ULift.up (f n) := rfl

example (n : ULift.{v} ℕ) : Assembly.referenceNaturalNumbers.realizes n.down n := rfl

example : PreservesFiniteLimits nativeReferenceEquivalence.{v}.functor := inferInstance

example : MonoidalClosedFunctor nativeReferenceEquivalence.{v}.functor := inferInstance

example : MonoidalClosedFunctor nativeReferenceEquivalence.{v}.inverse := inferInstance

example : HasNaturalNumbersObject ReferenceRealizabilityTopos.{v} := inferInstance

example : HasNaturalNumbersObject ReferenceAssembly.{v} := inferInstance

-- Successor still computes addition by one after moving a global point to the reference topos.
example (n : ℕ) :
    nativeReferenceEquivalence.functor.map (naturalPoint.{v} n ≫ naturalSucc) ≫
        nativeReferenceNumbersIso.hom =
      nativeReferenceEquivalence.functor.map (naturalPoint n) ≫
        nativeReferenceNumbersIso.hom ≫ referenceNaturalSucc := by
  rw [Functor.map_comp, Category.assoc, nativeReferenceNumbersIso_succ]

-- Full recursion and uniqueness hold even when the reference target is a quotient object.
example (X : ReferenceRealizabilityTopos.{v})
    (z : referenceNaturalOne ⟶ X) (s : X ⟶ X) :
    ∃! f : referenceNaturalNumbers ⟶ X,
      referenceNaturalZero ≫ f = z ∧ referenceNaturalSucc ≫ f = f ≫ s :=
  referenceNaturalNumbers_isNNO.recursion X z s

end

end EffectiveTopos.ComparisonExamples
