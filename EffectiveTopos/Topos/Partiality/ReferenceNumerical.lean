module

public import EffectiveTopos.Topos.Partiality.ReferenceHalting
public import Mathlib.CategoryTheory.HomCongr

/-!
# Numerical partial maps in the reference numbering

The hom-set comparison respects numerical observations. A reference program
computes exactly its Kleene partial value, not the native program with the same number.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "F" => nativeReferenceEquivalence.functor

abbrev ReferenceNumericalPartial :=
  referenceNaturalNumbers.{v} ⟶ Lift referenceSigma referenceNaturalNumbers

def numericalLiftIso : (F).obj (RosoliniLift naturalNumbers.{v}) ≅
    Lift referenceSigma referenceNaturalNumbers.{v} :=
  liftComparisonIso _ ≪≫ (liftingFunctor referenceDominance).mapIso nativeReferenceNumbersIso

def transferNumerical : NumericalPartial.{v} ≃ ReferenceNumericalPartial.{v} :=
  nativeReferenceEquivalence.fullyFaithfulFunctor.homEquiv.trans
    (nativeReferenceNumbersIso.homCongr numericalLiftIso)

def referenceNumericalPartialEquiv : ReferenceNumericalPartial.{v} ≃ PartialRecursiveFunction :=
  transferNumerical.symm.trans numericalPartialEquiv

def referencePoint (n : ℕ) : referenceNaturalOne.{v} ⟶ referenceNaturalNumbers.{v} :=
  nativeReferenceOneIso.homCongr nativeReferenceNumbersIso ((F).map (naturalPoint n))

theorem referencePoint_canonical (n : ℕ) :
    referencePoint.{v} n = assemblyPoint Assembly.referenceNaturalNumbers (ULift.up n) := by
  apply (cancel_epi nativeReferenceOneIso.hom).mp
  rw [referencePoint, Iso.homCongr_apply, Iso.hom_inv_id_assoc]
  let z : Assembly.partitionedUnit TuringMachine.nativeAlgebra ⟶ Assembly.naturalNumbers.{v} :=
    Assembly.const _ (ULift.up n)
  let z' : Assembly.partitionedUnit Kleene.algebra ⟶ Assembly.referenceNaturalNumbers.{v} :=
    Assembly.const _ (ULift.up n)
  change (F).map (Assembly.quotientMap z) ≫ nativeReferenceEmbeddingIso.hom.app
    Assembly.naturalNumbers = _
  rw [nativeReferenceEmbedding_naturality]
  change nativeReferenceEmbeddingIso.hom.app _ ≫ Assembly.embedding.map
    (Assembly.nativeReferenceEquivalence.functor.map z) = (nativeReferenceEmbeddingIso.hom.app _ ≫
      Assembly.embedding.map Assembly.referenceUnitIso.hom) ≫ Assembly.embedding.map z'
  rw [Category.assoc, ← Assembly.embedding.map_comp]
  exact congrArg (fun k => nativeReferenceEmbeddingIso.hom.app _ ≫ Assembly.embedding.map k)
    (Assembly.Hom.ext fun _ => rfl)

theorem transfer_numerical_unit :
    nativeReferenceNumbersIso.homCongr numericalLiftIso.{v}
        ((F).map (liftUnit rosoliniDominance naturalNumbers)) =
      liftUnit referenceDominance referenceNaturalNumbers := by
  change nativeReferenceNumbersIso.inv ≫ (F).map _ ≫ compareLift _ ≫
    (liftingFunctor referenceDominance).map nativeReferenceNumbersIso.hom = _
  rw [← Category.assoc ((F).map _), compareLift_unit]
  change nativeReferenceNumbersIso.inv ≫ liftUnit referenceDominance _ ≫
    liftBind referenceDominance (nativeReferenceNumbersIso.hom ≫ liftUnit referenceDominance _) = _
  rw [unit_bind, Iso.inv_hom_id_assoc]

theorem transferNumerical_value (f : NumericalPartial.{v}) (n b : ℕ) :
    referencePoint n ≫ transferNumerical f = referencePoint b ≫ liftUnit referenceDominance _ ↔
      naturalPoint n ≫ f = naturalPoint b ≫ liftUnit rosoliniDominance _ := by
  rw [← transfer_numerical_unit]
  change nativeReferenceOneIso.homCongr nativeReferenceNumbersIso _ ≫
    nativeReferenceNumbersIso.homCongr numericalLiftIso _ = _ ↔ _
  rw [referencePoint, ← Iso.homCongr_comp, ← Iso.homCongr_comp,
    Equiv.apply_eq_iff_eq]
  change (F).map (naturalPoint n) ≫ (F).map f = (F).map (naturalPoint b) ≫
    (F).map (liftUnit rosoliniDominance _) ↔ _
  rw [← (F).map_comp, ← (F).map_comp]
  exact (F).map_injective_iff _ _

theorem referenceNumericalPartialEquiv_value (g : ReferenceNumericalPartial.{v}) (n b : ℕ) :
    b ∈ (referenceNumericalPartialEquiv g).val n ↔
      referencePoint n ≫ g = referencePoint b ≫ liftUnit referenceDominance _ := by
  obtain ⟨f,rfl⟩ := transferNumerical.surjective g
  rw [transferNumerical_value, ← numericalPartialEquiv_value]
  simp only [referenceNumericalPartialEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem referenceProgram_value (e n b : ℕ) :
    referencePoint.{v} n ≫
        transferNumerical (programPartial (NumberingComparison.toNative.index e)) =
      referencePoint b ≫ liftUnit referenceDominance _ ↔ b ∈ Kleene.app e n := by
  rw [transferNumerical_value, programPartial_value, ← TuringMachine.nativeAlgebra_app,
    NumberingComparison.toNative.app_spec]
  rfl

end
end EffectiveTopos.Partiality
