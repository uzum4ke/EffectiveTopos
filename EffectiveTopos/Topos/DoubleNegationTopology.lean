module

public import EffectiveTopos.Topos.DoubleNegationDense
public import Mathlib.Order.Nucleus

/-! # The double-negation nucleus and its substitution law -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

def doubleNegationNucleus (X : RealizabilityObject.{u, max u v} p) : Nucleus (Subobject X) where
  toFun P := Pᶜᶜ
  map_inf' P Q := compl_compl_inf_distrib P Q
  idempotent' P := by
    change Pᶜᶜᶜᶜ ≤ Pᶜᶜ
    exact (congrArg Compl.compl (compl_compl_compl P)).le
  le_apply' _ := le_compl_compl

theorem doubleNegation_substitute {X Y : RealizabilityObject.{u, max u v} p}
    (f : X ⟶ Y) (S : Subobject Y) :
    substitute f (doubleNegationNucleus Y S) = doubleNegationNucleus X (substitute f S) := by
  change substitute f Sᶜᶜ = (substitute f S)ᶜᶜ
  exact (substitute_compl f Sᶜ).trans (congrArg Compl.compl (substitute_compl f S))

def doubleNegationTruth : truthValues.{u, v} p ⟶ truthValues.{u, v} p :=
  let S : Subobject (truthValues.{u, v} p) := (Subobject.mk truth)ᶜᶜ
  truthRepresentation.homEquiv.symm S

theorem classified_doubleNegationTruth :
    classifiedSubobject (doubleNegationTruth.{u, v} (p := p)) = (Subobject.mk truth)ᶜᶜ :=
  truthRepresentation.homEquiv.apply_symm_apply _

/-- The truth-value endomorphism classifies double-negation closure in every context. -/
theorem doubleNegation_classifier {X : RealizabilityObject.{u, max u v} p}
    (f : X ⟶ truthValues.{u, v} p) :
    classifiedSubobject (f ≫ doubleNegationTruth) = (classifiedSubobject f)ᶜᶜ := by
  rw [classifiedSubobject_comp, classified_doubleNegationTruth]
  exact doubleNegation_substitute f (Subobject.mk truth)

theorem doubleNegationTruth_idempotent :
    doubleNegationTruth.{u, v} (p := p) ≫ doubleNegationTruth = doubleNegationTruth := by
  apply classifiedSubobject_injective
  rw [doubleNegation_classifier, classified_doubleNegationTruth]
  exact congrArg Compl.compl (compl_compl_compl (Subobject.mk truth))

end

end EffectiveTopos.RealizabilityObject
