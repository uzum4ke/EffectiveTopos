module

public import EffectiveTopos.Topos.Partiality.Lifting
public import EffectiveTopos.Topos.ComparisonNumbers

/-!
# Change of numbering for admissible domains and lifting

Transport the mono into the actual reference classifier. The comparison of
lifts is uniquely specified by the generic partial map, and respects bind.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "F" => nativeReferenceEquivalence.functor
local notation "G" => nativeReferenceEquivalence.inverse

def referenceSigma : Subobject (truthValues.{0, v} Kleene.algebra) :=
  Subobject.mk ((F).map semidecidableTruth.arrow ≫ nativeReferenceClassifierIso.hom)

def sigmaComparison : (F).obj sigmaObject.{v} ≅ (referenceSigma.{v} : ReferenceExactCompletion) :=
  (Subobject.underlyingIso _).symm

@[reassoc] theorem sigmaComparison_arrow :
    sigmaComparison.{v}.hom ≫ referenceSigma.arrow =
    (F).map semidecidableTruth.arrow ≫ nativeReferenceClassifierIso.hom :=
  Subobject.underlyingIso_arrow _

abbrev ReferenceAdmissible {X : ReferenceExactCompletion.{v}} (D : Subobject X) :=
  Admissible truthRepresentation referenceSigma D

theorem map_admissible_iff {U X : NativeExactCompletion.{v}} (m : U ⟶ X) [Mono m] :
    ReferenceAdmissible (Subobject.mk ((F).map m)) ↔ Semidecidable (Subobject.mk m) := by
  unfold ReferenceAdmissible Semidecidable
  rw [admissible_iff_factor, admissible_iff_factor]
  change (∃ k, k ≫ referenceSigma.arrow = subobjectClassifier.χ ((F).map m)) ↔
    ∃ k, k ≫ semidecidableTruth.arrow = subobjectClassifier.χ m
  rw [← nativeReferenceClassifierIso_characteristic]
  constructor
  · rintro ⟨k,hk⟩
    let t := (F).preimage (k ≫ sigmaComparison.inv)
    refine ⟨t, (F).map_injective ((cancel_mono nativeReferenceClassifierIso.hom).mp ?_)⟩
    rw [(F).map_comp, (F).map_preimage, Category.assoc, Category.assoc, ← sigmaComparison_arrow,
      Iso.inv_hom_id_assoc, hk]
  · rintro ⟨k, hk⟩
    exact ⟨(F).map k ≫ sigmaComparison.hom, by
      rw [Category.assoc, sigmaComparison_arrow, ← Category.assoc, ← (F).map_comp, hk]⟩

theorem inverse_admissible_iff {U X : ReferenceExactCompletion.{v}} (m : U ⟶ X) [Mono m] :
    Semidecidable (Subobject.mk ((G).map m)) ↔ ReferenceAdmissible (Subobject.mk m) := by
  rw [← map_admissible_iff]
  let e := nativeReferenceEquivalence.{v}
  have sq : IsPullback (e.counit.app U) ((F).map ((G).map m)) m (e.counit.app X) :=
    IsPullback.of_horiz_isIso ⟨(e.counit_naturality m).symm⟩
  have sq' : IsPullback (e.counitInv.app U) m ((F).map ((G).map m)) (e.counitInv.app X) :=
    IsPullback.of_horiz_isIso ⟨e.counitInv_naturality m⟩
  exact ⟨fun h => (Subobject.pullback_obj_mk sq') ▸ admissible_pullback _ _ _ h,
    fun h => (Subobject.pullback_obj_mk sq) ▸ admissible_pullback _ _ _ h⟩

theorem referenceDominance : IsDominance truthRepresentation referenceSigma.{v} where
  total X := by
    rw [Subobject.top_eq_id]
    apply (inverse_admissible_iff (𝟙 X)).mp
    simpa only [(G).map_id, ← Subobject.top_eq_id] using semidecidable_top ((G).obj X)
  comp m n := by
    intro _ _ hm hn
    apply (inverse_admissible_iff (m ≫ n)).mp
    simpa only [(G).map_comp] using semidecidable_comp ((G).map m) ((G).map n)
      ((inverse_admissible_iff _).mpr hm) ((inverse_admissible_iff _).mpr hn)

local notation "ηn" => liftUnit rosoliniDominance
local notation "ηr" => liftUnit referenceDominance

def compareLift (Y : NativeExactCompletion.{v}) :
    (F).obj (RosoliniLift Y) ⟶ Lift referenceSigma ((F).obj Y) :=
  classifySpan ((F).map (ηn Y)) (𝟙 _) ((map_admissible_iff _).mpr (unit_domain rosoliniDominance Y))

theorem compareLift_square (Y : NativeExactCompletion.{v}) :
    IsPullback (𝟙 ((F).obj Y)) ((F).map (ηn Y)) (ηr ((F).obj Y)) (compareLift Y) :=
  (classifySpan_names _ _ ((map_admissible_iff _).mpr (unit_domain rosoliniDominance Y))).isPullback
    referenceDominance

@[reassoc (attr := simp)] theorem compareLift_unit (Y : NativeExactCompletion.{v}) :
    (F).map (ηn Y) ≫ compareLift Y = ηr ((F).obj Y) := by
  simpa only [Category.id_comp] using (compareLift_square Y).w.symm

theorem Names.compare {U X Y : NativeExactCompletion.{v}} {m : U ⟶ X} [Mono m] {v : U ⟶ Y}
    {g : X ⟶ RosoliniLift Y} (h : Names g m v) :
    Names ((F).map g ≫ compareLift Y) ((F).map m) ((F).map v) := by
  apply (names_iff_isPullback referenceDominance _ _).mpr
  simpa only [Category.comp_id] using
    ((h.isPullback rosoliniDominance).map F).paste_horiz (compareLift_square Y)

def liftComparisonIso (Y : NativeExactCompletion.{v}) :
    (F).obj (RosoliniLift Y) ≅ Lift referenceSigma ((F).obj Y) := by
  let e := nativeReferenceEquivalence.{v}
  let m := ηr ((F).obj Y)
  have adm := (inverse_admissible_iff m).mpr (unit_domain referenceDominance ((F).obj Y))
  let t := classifySpan ((G).map m) (e.unitInv.app Y) adm
  let invMap := e.counitInv.app _ ≫ (F).map t
  have hn := classifySpan_names ((G).map m) (e.unitInv.app Y) adm
  have sq := (hn.isPullback rosoliniDominance).map F
  have inverseSquare : IsPullback (𝟙 _) m ((F).map (ηn Y)) invMap := by
    apply sq.of_iso (e.counitIso.app _) (Iso.refl _) (e.counitIso.app _) (Iso.refl _)
    · change e.functor.map (e.unitInv.app Y) ≫ 𝟙 _ = e.counit.app (e.functor.obj Y) ≫ 𝟙 _
      exact (Category.comp_id _).trans
        ((e.counit_app_functor Y).symm.trans (Category.comp_id _).symm)
    · exact e.counit_naturality _
    · simp
    · simp [invMap, t, e]
  have refId : IsPullback (𝟙 _) m m (𝟙 _) := IsPullback.of_id_fst
  have natId : IsPullback (𝟙 _) (ηn Y) (ηn Y) (𝟙 _) := IsPullback.of_id_fst
  refine ⟨compareLift Y, invMap, ?_, ?_⟩
  · let j := (F).preimage (compareLift Y ≫ invMap)
    have J : IsPullback ((F).map (𝟙 Y)) ((F).map (ηn Y)) ((F).map (ηn Y)) ((F).map j) := by
      simpa only [j, (F).map_preimage, (F).map_id, Category.id_comp] using
        (compareLift_square Y).paste_horiz inverseSquare
    have eq : j = 𝟙 _ := ((names_iff_isPullback rosoliniDominance _ _).mpr
      (J.of_map_of_faithful F)).unique ((names_iff_isPullback rosoliniDominance _ _).mpr natId)
    exact ((F).map_preimage _).symm.trans ((congrArg (F).map eq).trans ((F).map_id _))
  · apply ((names_iff_isPullback referenceDominance _ _).mpr
      (show IsPullback (𝟙 _) m m (invMap ≫ compareLift Y) by
        simpa only [Category.id_comp] using
          inverseSquare.paste_horiz (compareLift_square Y))).unique
    exact (names_iff_isPullback referenceDominance _ _).mpr refId

@[simp] theorem liftComparisonIso_hom (Y : NativeExactCompletion.{v}) :
    (liftComparisonIso Y).hom = compareLift Y := rfl

/-- The comparison preserves sequential execution, not just the underlying lift objects. -/
theorem compareLift_bind {X Y : NativeExactCompletion.{v}} (g : X ⟶ RosoliniLift Y) :
    (F).map (liftBind rosoliniDominance g) ≫ compareLift Y =
      compareLift X ≫ liftBind referenceDominance ((F).map g ≫ compareLift Y) := by
  obtain ⟨D, m, hm, v, _, h⟩ := exists_named_span g
  have left := (h.bind rosoliniDominance).compare
  have right := h.compare.bind referenceDominance
  have trivialSq : IsPullback (𝟙 _) ((F).map m) ((F).map m) (𝟙 _) := IsPullback.of_id_fst
  have square := trivialSq.paste_vert (compareLift_square X)
  have base := right.baseChange square
  apply left.unique
  simpa only [Functor.map_comp, Category.id_comp] using base

def nativeReferenceLiftingIso :
    liftingFunctor rosoliniDominance.{v} ⋙ F ≅ F ⋙ liftingFunctor referenceDominance :=
  NatIso.ofComponents liftComparisonIso fun {X Y} f => by
    change (F).map (liftBind rosoliniDominance (f ≫ ηn Y)) ≫ compareLift Y =
      compareLift X ≫ liftBind referenceDominance ((F).map f ≫ ηr ((F).obj Y))
    rw [compareLift_bind, Functor.map_comp, Category.assoc, compareLift_unit]

theorem compareLift_multiplication (Y : NativeExactCompletion.{v}) :
    (F).map (rosoliniLiftingMonad.μ.app Y) ≫ compareLift Y =
      compareLift (RosoliniLift Y) ≫ (liftingFunctor referenceDominance).map (compareLift Y) ≫
        (liftingMonad referenceDominance).μ.app ((F).obj Y) := by
  change (F).map (liftBind rosoliniDominance (𝟙 _)) ≫ compareLift Y =
    compareLift _ ≫ liftBind referenceDominance (compareLift Y ≫ ηr _) ≫
      liftBind referenceDominance (𝟙 _)
  rw [compareLift_bind, (F).map_id, Category.id_comp, bind_assoc, Category.assoc,
    unit_bind, Category.comp_id]

end
end EffectiveTopos.Partiality
