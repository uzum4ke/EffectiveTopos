module

public import EffectiveTopos.Topos.Partiality.Comparison
public import EffectiveTopos.Topos.Partiality.NumericalPartiality

/-!
# Reference halting presents the transported dominance

Identify the transported subobject inside the reference Ω with the image of
Kleene application at zero. The translations act on indices, not on data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "F" => nativeReferenceEquivalence.functor
local notation "R" => Assembly.nativeReferenceEquivalence.functor

theorem transfer_condition {X : NativeAssembly.{v}} (P : X → Prop) :
    (F).map (truthFunction (fun x : X => ULift.up.{v} {_a | P x})) ≫
        nativeReferenceClassifierIso.hom =
      (nativeReferenceEmbeddingIso.app X).hom ≫
        truthFunction (fun x : (R).obj X => ULift.up.{v} {_a | P x}) := by
  let m := Assembly.inclusion X P
  have hn : truthFunction (fun x : X => ULift.up.{v} {_a | P x}) =
      subobjectClassifier.χ (Assembly.quotientMap m) := by
    apply truthRepresentation.homEquiv.eq_symm_apply.mpr
    exact restriction_classifies P
  rw [hn, nativeReferenceClassifierIso_characteristic]
  have sq : IsPullback (nativeReferenceEmbeddingIso.app _).hom ((F).map (Assembly.quotientMap m))
      (Assembly.quotientMap ((R).map m)) (nativeReferenceEmbeddingIso.app X).hom :=
    IsPullback.of_horiz_isIso ⟨(nativeReferenceEmbedding_naturality m).symm⟩
  apply classifiedSubobject_injective
  rw [classifiedSubobject_comp, restriction_classifies]
  exact (truthRepresentation.homEquiv.apply_symm_apply _).trans (Subobject.pullback_obj_mk sq).symm

def referenceAsNative : naturalNumbers.{v} ⟶ sigmaObject.{v} :=
  numericalMap ⟨NumberingComparison.toNative.index, NumberingComparison.toNative_computable⟩ ≫
    haltingAtZero

theorem referenceAsNative_spec : referenceAsNative.{v} ≫ semidecidableTruth.arrow =
    truthFunction (fun x : Assembly.naturalNumbers.{v} =>
      ULift.up {_r | (Kleene.app x.down 0).Dom}) := by
  rw [referenceAsNative, Category.assoc, haltingAtZero_classifies, numericalMap,
    truthFunction_precomp]
  apply congrArg truthFunction
  funext x
  apply ULift.ext
  apply Set.ext
  intro _
  change (TuringMachine.universal (NumberingComparison.toNative.index x.down) 0).Dom ↔ _
  rw [← TuringMachine.nativeAlgebra_app, NumberingComparison.toNative.app_spec]
  rfl

def referenceHaltingAtZero : referenceNaturalNumbers.{v} ⟶
    (referenceSigma.{v} : ReferenceExactCompletion) :=
  nativeReferenceNumbersIso.inv ≫ (F).map referenceAsNative ≫ sigmaComparison.hom

theorem referenceHalting_classifies : referenceHaltingAtZero.{v} ≫ referenceSigma.arrow =
    truthFunction (fun x : Assembly.referenceNaturalNumbers.{v} =>
      ULift.up {_r | (Kleene.app x.down 0).Dom}) := by
  apply (cancel_epi nativeReferenceNumbersIso.hom).mp
  simp only [referenceHaltingAtZero, Category.assoc, Iso.hom_inv_id_assoc, sigmaComparison_arrow,
    ← Functor.map_comp_assoc, referenceAsNative_spec]
  exact transfer_condition _

private theorem translate_halting_of_spec (t : TotalComputableFunction)
    (ht : ∀ n, Kleene.app (t n) 0 = TuringMachine.universal n 0) :
    numericalMap.{v} t ≫ referenceAsNative = haltingAtZero := by
  apply (cancel_mono semidecidableTruth.arrow).mp
  rw [Category.assoc, referenceAsNative_spec, haltingAtZero_classifies, numericalMap,
    truthFunction_precomp]
  apply congrArg truthFunction
  funext x
  apply ULift.ext
  apply Set.ext
  intro _
  change (Kleene.app (t x.down) 0).Dom ↔ (TuringMachine.universal x.down 0).Dom
  rw [ht]

/-- Translating an index back need not return the same number, but gives the very same Σ-value. -/
theorem translate_halting :
    numericalMap.{v} ⟨NumberingComparison.toReference.index,
        NumberingComparison.toReference_computable⟩ ≫ referenceAsNative = haltingAtZero :=
  translate_halting_of_spec _ (fun n => TuringMachine.referenceIndex_spec n 0)

@[instance] theorem referenceHalting_regularEpi : IsRegularEpi referenceHaltingAtZero.{v} := by
  let t := numericalMap.{v} ⟨NumberingComparison.toReference.index,
    NumberingComparison.toReference_computable⟩
  let a := (F).map t ≫ nativeReferenceNumbersIso.hom
  have fac : a ≫ referenceHaltingAtZero = (F).map haltingAtZero ≫ sigmaComparison.hom := by
    simp only [a, referenceHaltingAtZero, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp_assoc, t, translate_halting]
  have : StrongEpi (a ≫ referenceHaltingAtZero) := by rw [fac]; infer_instance
  have := strongEpi_of_strongEpi a referenceHaltingAtZero
  infer_instance

theorem referenceSigma_halting_image :
    imageSubobject (truthFunction (fun x : Assembly.referenceNaturalNumbers.{v} =>
      ULift.up.{v} {_r | (Kleene.app x.down 0).Dom})) = referenceSigma := by
  rw [← referenceHalting_classifies, imageSubobject_comp_of_strongEpi,
    imageSubobject_mono, Subobject.mk_arrow]

end
end EffectiveTopos.Partiality
