module

public import EffectiveTopos.Topos.Partiality.Domains
public import EffectiveTopos.Topos.Partiality.BinaryStreams
public import EffectiveTopos.Topos.Logic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Semidecidable truth values

Observe a stream by asking whether one of its bits is true. Its truth realizers
are the positions witnessing this. The image of observation is Σ: in an
arbitrary context a stream presentation need only exist on a regular cover.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

def bitTruth : bitObject.{v} ⟶ truthValues.{0, v} PCA :=
  truthFunction fun b => ULift.up { _r | b.down = true }

instance (b : Bool) : Mono (bitPoint.{v} b) := naturalOneIsTerminal.mono_from _

/-- The positive Boolean test classifies the inclusion of the true point. -/
theorem bitTruth_classifies : classifiedSubobject bitTruth.{v} = Subobject.mk (bitPoint true) := by
  let m : Assembly.partitionedUnit PCA ⟶ bits.{v} := Assembly.const _ (ULift.up true)
  have : Mono m := Assembly.partitionedUnitIsTerminal.mono_from _
  change _ = Subobject.mk (Assembly.quotientMap m)
  rw [← classified_fiberTruth m]
  apply congrArg classifiedSubobject
  apply (truthFunction_eq_iff _ _).mpr
  let k := (PCA).kApply (PCA).k
  refine ⟨(PCA).kApply ((PCA).pair k (PCA).identity), fun _ b _ =>
    ⟨_, by simp, k, (PCA).identity, rfl, ?_, ?_⟩⟩
  · intro _ hb
    exact ⟨(PCA).k, by simp [k], PUnit.unit, rfl, ULift.ext hb.symm⟩
  · rintro a ⟨x, _, rfl⟩
    exact ⟨a, by simp, rfl⟩

def streamObservation : streamObject.{v} ⟶ truthValues.{0, v} PCA :=
  truthFunction fun s => ULift.up {n | (s (ULift.up n)).down = true}

/-- A condition on an assembly, retaining its context realizer. -/
private def conditionPredicate {X : NativeAssembly.{v}} (P : X → Prop) : AssemblyPredicates X :=
  ⟨LogicalPredicates.mk (fun a x => X.realizes a x ∧ P x), Entails.of_imp fun _ _ h => h.1⟩

private theorem conditionDenote {X : NativeAssembly.{v}} (P : X → Prop) :
    contextDenote (conditionPredicate P) =
      classifiedSubobject (truthFunction (fun x : X => ULift.up { _r | P x })) := by
  change denoteRaw (fun a x => X.realizes a x ∧ P x) = denoteRaw (fun _ x => P x)
  apply le_antisymm
  · apply (denoteRaw_le_iff _ _).mpr
    exact Entails.of_imp fun _ _ ⟨_, _, _, _, _, h⟩ => h
  · apply (denoteRaw_le_iff _ _).mpr
    refine ⟨(PCA).first, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, h⟩
    exact ⟨a, by simp, ha, h⟩

/-- Observation is the *internal* existential along the numerical projection,
applied to the pullback of true along evaluation, not just a test on points. -/
theorem streamObservation_exists :
    classifiedSubobject streamObservation.{v} =
      (Subobject.«exists» (Assembly.quotientMap (Assembly.fst streams Assembly.naturalNumbers))).obj
        ((Subobject.pullback (Assembly.quotientMap (Assembly.evaluation Assembly.naturalNumbers
          bits))).obj (Subobject.mk (bitPoint true))) := by
  rw [← bitTruth_classifies, ← classifiedSubobject_comp, bitTruth, truthFunction_precomp]
  let P (z : Assembly.product streams.{v} Assembly.naturalNumbers) := (z.1 z.2).down = true
  change _ = (Subobject.«exists» _).obj
    (classifiedSubobject (truthFunction (fun x => ULift.up {_r | P x})))
  rw [← conditionDenote P, ← contextDenote_exists]
  let W : Realizability.Predicate (A := ℕ) streams.{v} := fun n s => (s (ULift.up n)).down = true
  let E : Realizability.Predicate (A := ℕ) streams.{v} := fun r s =>
    ∃ z : Assembly.product streams Assembly.naturalNumbers, z.1 = s ∧
      (Assembly.product streams Assembly.naturalNumbers).realizes r z ∧ P z
  change denoteRaw W = denoteRaw E
  apply le_antisymm
  · apply (denoteRaw_le_iff _ _).mpr
    apply Entails.of_imp
    rintro _ s ⟨a, n, rfl, ha, hn⟩
    exact ⟨(s, ULift.up n), rfl, ⟨a, n, rfl, ha, rfl⟩, hn⟩
  · apply (denoteRaw_le_iff _ _).mpr
    refine ⟨(PCA).compose (PCA).second (PCA).second, ?_⟩
    rintro _ _ ⟨a, _, rfl, _, ⟨s, n⟩, rfl, ⟨b, k, rfl, _, hk⟩, h⟩
    change k = n.down at hk
    exact ⟨k, by simp only [(PCA).app_compose, (PCA).second_pair, Part.bind_some,
      Part.mem_some_iff], hk.symm ▸ h⟩

/-- For a stream varying over *any* parameter object, observation is ∃ n, s(n) = true. -/
theorem streamObservation_in_context {X : NativeExactCompletion.{v}} (s : X ⟶ streamObject) :
    classifiedSubobject (s ≫ streamObservation) =
      (Subobject.«exists» (productFst X naturalNumbers)).obj
        ((Subobject.pullback (Assembly.embeddedUncurry s)).obj (Subobject.mk (bitPoint true))) := by
  let e := Assembly.productComparisonIso streams.{v} Assembly.naturalNumbers
  let a := pairLift (productFst X naturalNumbers ≫ s) (productSnd X naturalNumbers) ≫ e.inv
  have fst : a ≫ Assembly.quotientMap (Assembly.fst _ _) = productFst X naturalNumbers ≫ s := by
    rw [← show e.hom ≫ productFst _ _ = _ from pairLift_fst _ _]
    simp only [a, Category.assoc, Iso.inv_hom_id_assoc, pairLift_fst]
  have snd : a ≫ Assembly.quotientMap (Assembly.snd _ _) = productSnd X naturalNumbers := by
    rw [← show e.hom ≫ productSnd _ _ = _ from pairLift_snd _ _]
    simp only [a, Category.assoc, Iso.inv_hom_id_assoc, pairLift_snd]
  have base := IsPullback.of_is_product' (Assembly.embeddedProductIsLimit streams.{v}
    Assembly.naturalNumbers) naturalOneIsTerminal
  have outer : IsPullback (productFst X naturalNumbers)
      (a ≫ Assembly.quotientMap (Assembly.snd _ _))
      (s ≫ naturalOneIsTerminal.from _) (naturalOneIsTerminal.from naturalNumbers) := by
    rw [snd, naturalOneIsTerminal.comp_from]
    exact IsPullback.of_is_product' (productIsLimit _ _) naturalOneIsTerminal
  have square := (IsPullback.of_bot outer fst.symm base).flip
  rw [classifiedSubobject_comp, streamObservation_exists, subobject_exists_beckChevalley square,
    ← Subobject.pullback_comp]
  simp only [a, Assembly.embeddedUncurry, Assembly.embeddedEvaluation, e, Category.assoc]

/-- The Rosolini truth values Σ ↪ Ω: the image of α ↦ (∃ n, α(n) = true).
This defines the subobject without assuming the Rosolini dominance law. -/
def semidecidableTruth : Subobject (truthValues.{0, v} PCA) := imageSubobject streamObservation

abbrev sigmaObject : NativeExactCompletion.{v} := semidecidableTruth

def presentStream : streamObject.{v} ⟶ sigmaObject.{v} :=
  factorThruImageSubobject streamObservation

instance : IsRegularEpi presentStream.{v} := by
  unfold presentStream factorThruImageSubobject
  infer_instance

@[reassoc (attr := simp)]
theorem presentStream_arrow : presentStream.{v} ≫ semidecidableTruth.arrow = streamObservation :=
  imageSubobject_arrow_comp _

abbrev Semidecidable {X : NativeExactCompletion.{v}} (P : Subobject X) : Prop :=
  Admissible truthRepresentation semidecidableTruth P

def semidecidableEquiv (X : NativeExactCompletion.{v}) :
    (X ⟶ sigmaObject) ≃ {P : Subobject X // Semidecidable P} :=
  admissibleEquiv truthRepresentation semidecidableTruth X

theorem semidecidable_substitute {X Y : NativeExactCompletion.{v}} (f : X ⟶ Y)
    {P : Subobject Y} (h : Semidecidable P) : Semidecidable (substitute f P) :=
  admissible_pullback _ _ f h

/-- A regular-epimorphic presentation of Σ supplies witnesses locally on the parameter object. -/
theorem semidecidable_iff_locally_presented {K X : NativeExactCompletion.{v}} (e : K ⟶ sigmaObject)
    [IsRegularEpi e] (P : Subobject X) :
    Semidecidable P ↔ ∃ (U : NativeExactCompletion.{v}) (q : U ⟶ X), IsRegularEpi q ∧
      ∃ k : U ⟶ K, classifiedSubobject (k ≫ e ≫ semidecidableTruth.arrow) = substitute q P := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨pullback f e, pullback.fst _ _, inferInstance, pullback.snd _ _, ?_⟩
    change _ = (Subobject.pullback _).obj (classifiedSubobject (f ≫ semidecidableTruth.arrow))
    rw [← classifiedSubobject_comp, ← Category.assoc (pullback.fst f e), pullback.condition,
      Category.assoc]
  · rintro ⟨U, q, hq, s, hs⟩
    apply (admissible_iff_factor ..).mpr
    apply exists_desc_of_mono q semidecidableTruth.arrow (s ≫ e)
    apply truthRepresentation.homEquiv.injective
    change classifiedSubobject _ = classifiedSubobject _
    rw [Category.assoc, classifiedSubobject_comp q]
    exact hs.trans (congrArg (Subobject.pullback q).obj
      (truthRepresentation.homEquiv.apply_symm_apply P).symm)

/-- Internal existence of a presenting stream. No global choice of a stream on X is required. -/
theorem semidecidable_iff_locally_stream {X : NativeExactCompletion.{v}} (P : Subobject X) :
    Semidecidable P ↔ ∃ (U : NativeExactCompletion.{v}) (q : U ⟶ X), IsRegularEpi q ∧
      ∃ s : U ⟶ streamObject, classifiedSubobject (s ≫ streamObservation) = substitute q P := by
  simpa only [presentStream_arrow] using semidecidable_iff_locally_presented presentStream P

def constantStream : bitObject.{v} ⟶ streamObject.{v} :=
  Assembly.quotientMap (Assembly.curry (Assembly.fst bits Assembly.naturalNumbers))

theorem constantStream_observation : constantStream.{v} ≫ streamObservation = bitTruth := by
  rw [constantStream, streamObservation, truthFunction_precomp]
  rfl

/-- Every Boolean decision, in any context, gives a semidecision. -/
theorem semidecidable_of_bit {X : NativeExactCompletion.{v}} (b : X ⟶ bitObject) :
    Semidecidable (classifiedSubobject (b ≫ bitTruth)) :=
  ⟨b ≫ constantStream ≫ presentStream, by
    change classifiedSubobject _ = _
    simp only [Category.assoc, presentStream_arrow, constantStream_observation]⟩

theorem bitPoint_true_classified :
    classifiedSubobject (bitPoint.{v} true ≫ bitTruth) = ⊤ := by
  rw [classifiedSubobject_comp, bitTruth_classifies, Subobject.pullback_self]

theorem bitPoint_false_classified :
    classifiedSubobject (bitPoint.{v} false ≫ bitTruth) = ⊥ := by
  rw [bitPoint, assemblyPoint, bitTruth, truthFunction_precomp]
  change denoteRaw (X := Assembly.partitionedUnit.{0, v} PCA)
    (fun _ _ => false = true) = ⊥
  simp only [Bool.false_eq_true]
  exact contextDenote_bot (X := Assembly.partitionedUnit PCA)

theorem semidecidable_top (X : NativeExactCompletion.{v}) : Semidecidable (⊤ : Subobject X) := by
  have h := semidecidable_substitute (naturalOneIsTerminal.from X)
    (semidecidable_of_bit (bitPoint true))
  rwa [bitPoint_true_classified, substitute_top] at h

theorem semidecidable_bot (X : NativeExactCompletion.{v}) : Semidecidable (⊥ : Subobject X) := by
  have h := semidecidable_substitute (naturalOneIsTerminal.from X)
    (semidecidable_of_bit (bitPoint false))
  rwa [bitPoint_false_classified, substitute_bot] at h

/-- Decidability in the *internal Heyting algebra* of the context suffices. -/
theorem semidecidable_of_decidable {X : NativeExactCompletion.{v}} (P : Subobject X)
    (h : ⊤ ≤ P ⊔ Pᶜ) : Semidecidable P := by
  let χ := truthRepresentation.homEquiv.symm P
  let S := semidecidableTruth.{v}
  have local_le (D : Subobject X) (hD : Semidecidable (substitute D.arrow P)) :
      D ≤ (Subobject.pullback χ).obj S := by
    obtain ⟨g, hg⟩ := hD
    have hχ : g ≫ S.arrow = D.arrow ≫ χ := by
      apply truthRepresentation.homEquiv.injective
      change classifiedSubobject _ = classifiedSubobject _
      rw [classifiedSubobject_comp D.arrow]
      exact hg.trans (congrArg (Subobject.pullback D.arrow).obj
        (truthRepresentation.homEquiv.apply_symm_apply P).symm)
    simpa only [Subobject.mk_arrow] using
      (subobject_mk_le_pullback_iff D.arrow χ S).mpr ⟨g, hχ⟩
  have self (D : Subobject X) : substitute D.arrow D = ⊤ := by
    change (Subobject.pullback D.arrow).obj D = ⊤
    simpa only [Subobject.mk_arrow] using Subobject.pullback_self D.arrow
  have neg : substitute Pᶜ.arrow P = ⊥ := by
    calc
      _ = substitute Pᶜ.arrow P ⊓ substitute Pᶜ.arrow Pᶜ := by rw [self, inf_top_eq]
      _ = ⊥ := by rw [← substitute_inf, inf_compl_eq_bot, substitute_bot]
  have pos_le := local_le P ((self P).symm ▸ semidecidable_top _)
  have neg_le := local_le Pᶜ (neg.symm ▸ semidecidable_bot _)
  have htop := h.trans (sup_le pos_le neg_le)
  apply (admissible_iff_factor ..).mpr
  simpa using (subobject_mk_le_pullback_iff (𝟙 X) χ S).mp
    (by rwa [← Subobject.top_eq_id])

end
end EffectiveTopos.Partiality
