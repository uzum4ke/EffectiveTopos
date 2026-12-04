import EffectiveTopos
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean scripts/AxiomAudit.lean` after `lake build`.
Fail if a public construction depends transitively on an axiom beyond Lean's
standard propositional extensionality, classical choice, and quotient soundness.
In particular, `sorryAx` is not allowed.
-/

namespace EffectiveTopos.AxiomAudit

open CategoryTheory CategoryTheory.Limits

theorem nativeTopos : ElementaryTopos NativeEffectiveTopos.{0} := inferInstance

theorem referenceTopos : ElementaryTopos ReferenceRealizabilityTopos.{0} := inferInstance

theorem globalSectionsLeftExact : PreservesFiniteLimits
    (RealizabilityObject.globalSections : NativeEffectiveTopos.{0} ⥤ Type) := inferInstance

theorem sheafificationLeftExact : PreservesFiniteLimits
    (RealizabilityObject.sheafReflector : NativeEffectiveTopos.{0} ⥤ _) := inferInstance

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``nativeTopos,
    ``referenceTopos,
    ``effectiveNaturalNumbers,
    ``RealizabilityObject.subobjectClassifier,
    ``Partiality.admissibleEquiv_natural,
    ``Partiality.all_isDominance,
    ``Partiality.PartialMap.ofSpan_iso,
    ``Partiality.PartialMap.unrestrictedEquiv,
    ``Partiality.bitCoproduct,
    ``Partiality.streamObjectIso,
    ``Partiality.streamObservation_in_context,
    ``Partiality.semidecidable_iff_locally_stream,
    ``Partiality.semidecidable_of_decidable,
    ``Partiality.halting_classifies,
    ``Partiality.haltingAtZero_regularEpi,
    ``Partiality.haltingAtZero_image,
    ``Partiality.semidecidable_iff_locally_halting,
    ``Partiality.semidecidable_iff_recognizes,
    ``Partiality.rosoliniDominance,
    ``Partiality.semidecidable_inf,
    ``Partiality.semidecidable_sup,
    ``Partiality.semidecidable_exists_nat,
    ``Partiality.semidecidable_stable,
    ``Partiality.diagonalHalting_semidecidable,
    ``Partiality.cohalting_not_semidecidable,
    ``Partiality.halting_not_decidable,
    ``Partiality.bitInSigma_mono,
    ``Partiality.bitInSigma_not_iso,
    ``Partiality.sigmaInOmega_not_iso,
    ``Partiality.partialMapEquiv_natural,
    ``Partiality.existsUnique_classifying,
    ``Partiality.liftOneIso,
    ``Partiality.nowhere_empty_graph,
    ``Partiality.total_iff,
    ``Partiality.rosoliniLiftingMonad,
    ``Partiality.rosoliniStrength,
    ``Partiality.names_kleisli,
    ``Partiality.numericalPartialEquiv,
    ``Partiality.numericalPartialEquiv_total,
    ``Partiality.numericalPartialEquiv_bind,
    ``Partiality.universalPartial_value,
    ``Partiality.universalPartial_domain,
    ``Partiality.universalPartial_enumerates,
    ``Partiality.referenceDominance,
    ``Partiality.nativeReferenceLiftingIso,
    ``Partiality.compareLift_unit,
    ``Partiality.compareLift_multiplication,
    ``Partiality.translate_halting,
    ``Partiality.referenceSigma_halting_image,
    ``Partiality.referencePoint_canonical,
    ``Partiality.referenceNumericalPartialEquiv_value,
    ``Partiality.referenceProgram_value,
    ``Computability.TotalComputableFunction.computable_iff_native_index,
    ``Assembly.numericalHomEquiv,
    ``Assembly.embeddedExponentialIso,
    ``Assembly.embeddedExponentialIso_evaluation,
    ``RealizabilityObject.numericalHomEquiv,
    ``RealizabilityObject.numericalHomEquiv_comp,
    ``RealizabilityObject.naturalGlobalElementsEquiv,
    ``RealizabilityObject.naturalPoint_comp,
    ``RealizabilityObject.naturalExponentialPoint_evaluation,
    ``RealizabilityObject.computableFunctionObjectIso,
    ``RealizabilityObject.numericalExponentialHomEquiv,
    ``RealizabilityObject.naturalExponentialGlobalElementsEquiv,
    ``Computability.NumberingComparison.toReference,
    ``Computability.NumberingComparison.toNative_computable,
    ``Assembly.nativeReferenceEquivalence,
    ``RealizabilityObject.completionEquivalence,
    ``nativeReferenceEquivalence,
    ``nativeReferenceEmbeddingIso,
    ``referenceNativeEmbeddingIso,
    ``nativeReferenceExponentialIso,
    ``nativeReferenceExponentialIso_evaluation,
    ``nativeReferenceClassifierIso,
    ``nativeReferenceClassifierIso_characteristic,
    ``RealizabilityObject.nativeReferenceNumbersIso_zero,
    ``RealizabilityObject.nativeReferenceNumbersIso_succ,
    ``Assembly.referenceNaturalNumbersObject,
    ``referenceEffectiveNaturalNumbers,
    ``IsNaturalNumbersObject.ofEquivalence,
    ``Realizability.imp_adj,
    ``Realizability.forall_adj,
    ``Realizability.LogicalPredicates.subst_forall_adj,
    ``Realizability.LogicalPredicates.exists_beckChevalley,
    ``Realizability.LogicalPredicates.forall_beckChevalley,
    ``RealizabilityObject.powerRepresentation,
    ``RealizabilityObject.power_membership_unique,
    ``RealizabilityObject.universalAlong_adj,
    ``subobject_exists_beckChevalley,
    ``RealizabilityObject.forall_beckChevalley,
    ``RealizabilityObject.implication_adj,
    ``RealizabilityObject.falsity_le,
    ``RealizabilityObject.disjunction_le,
    ``RealizabilityObject.contextSubobjectOrderIso,
    ``RealizabilityObject.contextDenote_himp,
    ``RealizabilityObject.contextDenote_exists,
    ``RealizabilityObject.contextDenote_forall,
    ``RealizabilityObject.forall_realizability_on_covers,
    ``RealizabilityObject.exists_realizability_on_covers,
    ``InternalLogic.all_adj,
    ``RealizabilityObject.excluded_middle_fails,
    ``RealizabilityObject.churchBody_valid,
    ``RealizabilityObject.church_thesis_valid,
    ``RealizabilityObject.church_thesis_on_exponential,
    ``RealizabilityObject.churchApplication_trace,
    ``Realizability.decisionSearch_correct,
    ``Realizability.markovIndex_spec,
    ``Realizability.markov_principle,
    ``RealizabilityObject.markov_principle,
    ``RealizabilityObject.markov_principle_valid,
    ``RealizabilityObject.internal_church_thesis_valid,
    ``RealizabilityObject.internal_markov_principle_valid,
    ``RealizabilityObject.globalHomEquiv,
    ``RealizabilityObject.globalAdjunction,
    ``RealizabilityObject.globalUnit_points_bijective,
    ``RealizabilityObject.globalSections_surjective,
    ``RealizabilityObject.doubleNegationNucleus,
    ``RealizabilityObject.doubleNegation_classifier,
    ``RealizabilityObject.dense_iff_globalSections_surjective,
    ``RealizabilityObject.separated_iff_unit_mono,
    ``RealizabilityObject.separated_iff_assembly,
    ``RealizabilityObject.sheaf_iff_unit_iso,
    ``RealizabilityObject.sheaf_iff_constant,
    ``RealizabilityObject.assembliesSeparatedEquivalence,
    ``RealizabilityObject.setsSheavesEquivalence,
    ``RealizabilityObject.sheafification_unit_universal,
    ``RealizabilityObject.sheafReflectionAdjunction,
    ``RealizabilityObject.naturalNumbers_separated_not_sheaf,
    ``globalSectionsLeftExact,
    ``sheafificationLeftExact]
  for declaration in declarations do
    for axiomName in ← collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations."

end EffectiveTopos.AxiomAudit
