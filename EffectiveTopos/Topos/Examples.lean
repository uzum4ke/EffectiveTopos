module

public import EffectiveTopos.Topos

set_option linter.style.header false

/-!
# Integration checks for the effective topos
-/

@[expose] public section

universe v

namespace EffectiveTopos.ToposExamples

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

example : ElementaryTopos NativeEffectiveTopos.{v} := inferInstance

example : HasFiniteLimits NativeEffectiveTopos.{v} := inferInstance

example : HasSubobjectClassifier NativeEffectiveTopos.{v} := inferInstance

example : MonoidalClosed NativeEffectiveTopos.{v} := inferInstance

example (X : NativeEffectiveTopos.{v}) : Closed X := inferInstance

example : ElementaryTopos ReferenceRealizabilityTopos.{v} := inferInstance

example : HasNaturalNumbersObject NativeEffectiveTopos.{v} := inferInstance

-- The numerical object satisfies recursion for arbitrary quotient objects.
example (X : NativeEffectiveTopos.{v}) (z : RealizabilityObject.naturalOne ⟶ X) (s : X ⟶ X) :
    ∃! f : RealizabilityObject.naturalNumbers ⟶ X,
      RealizabilityObject.naturalZero ≫ f = z ∧
        RealizabilityObject.naturalSucc ≫ f = f ≫ s :=
  RealizabilityObject.naturalNumbers_isNNO.recursion X z s

-- Every subobject is classified, and the characteristic map is unique.
example (X : NativeEffectiveTopos.{v}) (S : Subobject X) :
    ∃! f : X ⟶ RealizabilityObject.truthValues.{0, v} TuringMachine.nativeAlgebra,
      RealizabilityObject.classifiedSubobject f = S := by
  obtain ⟨f, hf⟩ := RealizabilityObject.classifiedSubobject_surjective X S
  exact ⟨f, hf, fun g hg => RealizabilityObject.classifiedSubobject_injective X (hg.trans hf.symm)⟩

-- A supported, extensional function presentation has the exponential hom-set property.
example (P Q : NativeAssembly.{v}) [Assembly.IsPartitioned P]
    (R : Assembly.InternalEquivalence P) (S : Assembly.InternalEquivalence Q)
    (Z : NativeEffectiveTopos.{v}) :
    (RealizabilityObject.product Z R.quotient ⟶ S.quotient) ≃ (Z ⟶ R.functionObject S) :=
  R.exponentialHomEquiv S Z

-- A Boolean decision gives an admissible domain for a partial map with any value type.
example {X Y : NativeEffectiveTopos.{v}} (b : X ⟶ Partiality.bitObject)
    (f : ((RealizabilityObject.classifiedSubobject (b ≫ Partiality.bitTruth) : Subobject X) :
      NativeEffectiveTopos) ⟶ Y) :
    Partiality.PartialMap RealizabilityObject.truthRepresentation
      Partiality.semidecidableTruth X Y :=
  ⟨_, Partiality.semidecidable_of_bit b, f⟩

-- Pulling back the index presentation supplies a local program even over a quotient context.
example {X : NativeEffectiveTopos.{v}} (p : X ⟶ Partiality.sigmaObject) :
    IsRegularEpi (pullback.fst p Partiality.haltingAtZero) := inferInstance

-- Rejected program codes never produce a positive bit at any simulation budget.
example {e n : ℕ} (h : TuringMachine.Program.ofCode e = none) :
    ¬ ∃ fuel : ℕ, ((Partiality.haltingStreams.{v} (ULift.up e, ULift.up n))
      (ULift.up fuel)).down = true := by
  intro hit
  have hd := (Partiality.haltingStreams_positive.{v} e n).mp hit
  simpa [TuringMachine.universal, h] using hd

-- Dependent (not just binary) intersection: the second domain lives inside the first.
example {U V X : NativeEffectiveTopos.{v}} (i : U ⟶ V) (j : V ⟶ X) [Mono i] [Mono j]
    (hi : Partiality.Semidecidable (Subobject.mk i))
    (hj : Partiality.Semidecidable (Subobject.mk j)) :
    Partiality.Semidecidable (Subobject.mk (i ≫ j)) := Partiality.rosoliniDominance.comp i j hi hj

-- The classifier recovers both legs of the partial map, in any parameter context.
example {D X Y : NativeEffectiveTopos.{v}} (d : D ⟶ X) [Mono d]
    (hd : Partiality.Semidecidable (Subobject.mk d)) (f : D ⟶ Y) :
    ∃! g : X ⟶ Partiality.RosoliniLift Y,
      IsPullback f d (Partiality.liftUnit Partiality.rosoliniDominance Y) g :=
  Partiality.existsUnique_classifying _ d hd f

-- Definedness is not the same as a decidable option tag.
example : ¬ Partiality.Semidecidable Partiality.diagonalHalting.{v}ᶜ :=
  Partiality.cohalting_not_semidecidable

example : Partiality.TensorialStrength Partiality.rosoliniLiftingMonad.{v} :=
  Partiality.rosoliniStrength

example (f g : Partiality.NumericalPartial.{v}) (n : ℕ) :
    (Partiality.numericalPartialEquiv
      (f ≫ Partiality.liftBind Partiality.rosoliniDominance g)).val n =
      ((Partiality.numericalPartialEquiv f).val n).bind (Partiality.numericalPartialEquiv g).val :=
  Partiality.numericalPartialEquiv_bind f g n

-- Every numerical partial arrow is a specialization of the universal machine family.
example (f : Partiality.NumericalPartial.{v}) : ∃ e, Partiality.programPartial e = f :=
  Partiality.universalPartial_enumerates f

-- The reference truth values are covered by reference (not native) halting indices.
example : IsRegularEpi Partiality.referenceHaltingAtZero.{v} := inferInstance

end

end EffectiveTopos.ToposExamples
