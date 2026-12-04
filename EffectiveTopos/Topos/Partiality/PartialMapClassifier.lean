module

public import EffectiveTopos.Topos.Partiality.PartialSingletons

/-!
# The partial-map classifier

An arrow to the lift names a unique graph. Pulling the singleton inclusion
back along it recovers the domain and value of the partial map.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Partiality

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

noncomputable section

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {S : Subobject (truthValues.{u, v} p)} {U V W X Y Z : RealizabilityObject.{u, max u v} p}

abbrev Lift (S : Subobject (truthValues.{u, v} p)) (Y : RealizabilityObject.{u, max u v} p) :
    RealizabilityObject.{u, max u v} p := liftLocus S Y

abbrev Lift.family (g : X ⟶ Lift S Y) := powerFamily (g ≫ (liftLocus S Y).arrow)

def Names (g : X ⟶ Lift S Y) (m : U ⟶ X) [Mono m] (f : U ⟶ Y) : Prop :=
  Lift.family g = Subobject.mk (lift f m)

theorem Names.unique {g h : X ⟶ Lift S Y} {m : U ⟶ X} [Mono m] {f : U ⟶ Y}
    (hg : Names g m f) (hh : Names h m f) : g = h :=
  (cancel_mono (liftLocus S Y).arrow).mp ((powerHomEquiv Y X).injective (hg.trans hh.symm))

theorem Names.spanIso {g : X ⟶ Lift S Y} {m : U ⟶ X} {n : V ⟶ X} [Mono m] [Mono n]
    {f : U ⟶ Y} {k : V ⟶ Y} (h : Names g m f) (h' : Names g n k) :
    ∃ i : U ≅ V, i.hom ≫ n = m ∧ i.hom ≫ k = f := by
  let i := Subobject.isoOfMkEqMk _ _ (h.symm.trans h')
  have hi : i.hom ≫ lift k n = lift f m := Subobject.ofMkLEMk_comp _
  exact ⟨i, by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hi,
    by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hi⟩

theorem graph_factors (m : U ⟶ X) [Mono m] (f : U ⟶ Y)
    (hm : Admissible truthRepresentation S (Subobject.mk m)) :
    (liftLocus S Y).Factors (powerClassify (Subobject.mk (lift f m))) := by
  rw [liftLocus_factors]
  let good (R : Subobject (Y ⊗ X)) := Mono (R.arrow ≫ snd _ _) ∧
    Admissible truthRepresentation S (imageSubobject (R.arrow ≫ snd _ _))
  change good (powerFamily (powerClassify (Subobject.mk (lift f m))))
  rw [powerFamily_classify]
  unfold good
  have he : (Subobject.mk (lift f m)).arrow ≫ snd _ _ =
      (Subobject.underlyingIso (lift f m)).hom ≫ m := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, lift_snd]
  rw [he, imageSubobject_iso_comp, imageSubobject_mono]
  exact ⟨inferInstance, hm⟩

def classifySpan (m : U ⟶ X) [Mono m] (f : U ⟶ Y)
    (hm : Admissible truthRepresentation S (Subobject.mk m)) : X ⟶ Lift S Y :=
  (liftLocus S Y).factorThru _ (graph_factors m f hm)

theorem classifySpan_names (m : U ⟶ X) [Mono m] (f : U ⟶ Y)
    (hm : Admissible truthRepresentation S (Subobject.mk m)) : Names (classifySpan m f hm) m f := by
  simp only [Names, Lift.family, classifySpan, Subobject.factorThru_arrow, powerFamily_classify]

theorem exists_named_span (g : X ⟶ Lift S Y) :
    ∃ (U : RealizabilityObject.{u, max u v} p) (m : U ⟶ X) (_ : Mono m) (f : U ⟶ Y),
      Admissible truthRepresentation S (Subobject.mk m) ∧ Names g m f := by
  let R := Lift.family g
  obtain ⟨hm, ha⟩ := (liftLocus_factors S _).mp (Subobject.factors_comp_arrow g)
  let m := R.arrow ≫ snd _ _
  have : Mono m := hm
  change Admissible _ _ (imageSubobject m) at ha
  rw [imageSubobject_mono] at ha
  refine ⟨_, m, this, R.arrow ≫ fst _ _, ha, ?_⟩
  change R = Subobject.mk _
  have he : lift (R.arrow ≫ fst _ _) m = R.arrow := by ext <;> simp [m]
  simp only [he, Subobject.mk_arrow]

/-- The classifier bijection, before choosing any composition of admissible domains. -/
def partialMapEquiv (S : Subobject (truthValues.{u, v} p))
    (X Y : RealizabilityObject.{u, max u v} p) :
    (X ⟶ Lift S Y) ≃ PartialMap truthRepresentation S X Y := by
  let name (f : PartialMap truthRepresentation S X Y) : X ⟶ Lift S Y :=
    classifySpan f.domain.arrow f.value (by simpa only [Subobject.mk_arrow] using f.admissible)
  have spec (f : PartialMap truthRepresentation S X Y) : Names (name f) f.domain.arrow f.value :=
    classifySpan_names ..
  apply Equiv.symm
  apply Equiv.ofBijective name
  constructor
  · intro f g he
    obtain ⟨i, hi, hv⟩ := (spec f).spanIso (he.symm ▸ spec g)
    exact PartialMap.ext_of_iso f g i hi hv
  · intro g
    obtain ⟨U, m, hm, f, h, hg⟩ := exists_named_span g
    let a := PartialMap.ofSpan m h f
    refine ⟨a, (spec a).unique ?_⟩
    change Lift.family g =
      Subobject.mk (lift ((Subobject.underlyingIso m).hom ≫ f) (Subobject.mk m).arrow)
    rw [hg]
    apply Subobject.mk_eq_mk_of_comm _ _ (Subobject.underlyingIso m).symm
    ext <;> simp

theorem Names.baseChange {g : X ⟶ Lift S Y} {m : U ⟶ X} [Mono m] {f : U ⟶ Y}
    (hg : Names g m f) {k : V ⟶ U} {d : V ⟶ W} [Mono d] {h : W ⟶ X}
    (sq : IsPullback k d m h) : Names (h ≫ g) d (k ≫ f) := by
  change powerFamily ((h ≫ g) ≫ _) = _
  rw [Category.assoc, powerFamily_substitute, show powerFamily (g ≫ _) = _ from hg]
  apply Subobject.pullback_obj_mk (f' := k)
  apply IsPullback.mk'
  · ext <;> simp [sq.w]
  · intro T a b hk hd
    apply sq.hom_ext hk
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hd
  · intro T a b hab
    have hd : a ≫ m = (b ≫ snd _ _) ≫ h := by
      simpa only [Category.assoc, lift_snd, whiskerLeft_snd] using congrArg (· ≫ snd _ _) hab
    have hv : a ≫ f = b ≫ fst _ _ := by
      simpa only [Category.assoc, lift_fst, whiskerLeft_fst] using congrArg (· ≫ fst _ _) hab
    let z := sq.lift a (b ≫ snd _ _) hd
    refine ⟨z, sq.lift_fst .., CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, lift_fst, ← Category.assoc, sq.lift_fst]
      exact hv
    · simpa only [Category.assoc, lift_snd] using sq.lift_snd a (b ≫ snd _ _) hd

def PartialMap.reindex (a : PartialMap truthRepresentation S X Y) (h : W ⟶ X) :
    PartialMap truthRepresentation S W Y :=
  ⟨(Subobject.pullback h).obj a.domain, admissible_pullback _ _ h a.admissible,
    Subobject.pullbackπ h a.domain ≫ a.value⟩

theorem partialMapEquiv_symm_names (a : PartialMap truthRepresentation S X Y) :
    Names ((partialMapEquiv S X Y).symm a) a.domain.arrow a.value := by
  exact classifySpan_names _ _ (by simpa only [Subobject.mk_arrow] using a.admissible)

theorem partialMapEquiv_names (g : X ⟶ Lift S Y) :
    Names g ((partialMapEquiv S X Y g).domain.arrow) (partialMapEquiv S X Y g).value := by
  simpa only [Equiv.symm_apply_apply] using partialMapEquiv_symm_names (partialMapEquiv S X Y g)

/-- Changing parameters pulls back the domain and restricts the value. -/
theorem partialMapEquiv_natural (g : X ⟶ Lift S Y) (h : W ⟶ X) :
    partialMapEquiv S W Y (h ≫ g) = (partialMapEquiv S X Y g).reindex h := by
  apply (partialMapEquiv S W Y).symm.injective
  rw [Equiv.symm_apply_apply]
  let a := partialMapEquiv S X Y g
  exact ((partialMapEquiv_names g).baseChange (Subobject.isPullback h a.domain)).unique
    (partialMapEquiv_symm_names (a.reindex h))

variable (dom : IsDominance truthRepresentation S)

def liftUnit (Y : RealizabilityObject.{u, max u v} p) : Y ⟶ Lift S Y :=
  classifySpan (𝟙 Y) (𝟙 Y) (by rw [← Subobject.top_eq_id]; exact dom.total Y)

theorem liftUnit_names (f : X ⟶ Y) : Names (f ≫ liftUnit dom Y) (𝟙 X) f := by
  have sq : IsPullback f (𝟙 X) (𝟙 Y) f := IsPullback.of_id_snd
  have h : Names (liftUnit dom Y) (𝟙 Y) (𝟙 Y) := classifySpan_names ..
  simpa only [Category.comp_id] using h.baseChange sq

@[instance] theorem liftUnit_mono (Y : RealizabilityObject.{u, max u v} p)
    : Mono (liftUnit dom Y) := by
  refine ⟨fun a b h => ?_⟩
  obtain ⟨i, hi, hv⟩ := (liftUnit_names dom a).spanIso (h.symm ▸ liftUnit_names dom b)
  rw [Category.comp_id] at hi
  simpa only [hi, Category.id_comp] using hv.symm

theorem Names.isPullback {g : X ⟶ Lift S Y} {m : U ⟶ X} [Mono m] {f : U ⟶ Y}
    (hg : Names g m f) : IsPullback f m (liftUnit dom Y) g := by
  have self : IsPullback (𝟙 U) (𝟙 U) m m := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have h := hg.baseChange self
  rw [Category.id_comp] at h
  apply IsPullback.mk' ((liftUnit_names dom f).unique h)
  · intro W a b _ he
    exact (cancel_mono m).mp he
  · intro T y x he
    have hh : Names (x ≫ g) (𝟙 T) y := he ▸ liftUnit_names dom y
    have hmem : (Lift.family (x ≫ g)).Factors (lift y (𝟙 T)) :=
      hh.symm ▸ Subobject.mk_factors_self _
    change (powerFamily ((x ≫ g) ≫ _)).Factors _ at hmem
    rw [Category.assoc, powerFamily_substitute, pullback_factors_iff,
      show powerFamily (g ≫ _) = _ from hg, lift_whiskerLeft, Category.id_comp] at hmem
    obtain ⟨w, hw⟩ := hmem
    change w ≫ lift f m = lift y x at hw
    exact ⟨w, by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hw,
      by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hw⟩

theorem names_iff_isPullback {g : X ⟶ Lift S Y} (m : U ⟶ X) [Mono m] (f : U ⟶ Y) :
    Names g m f ↔ IsPullback f m (liftUnit dom Y) g := by
  refine ⟨fun h => h.isPullback dom, fun sq => ?_⟩
  obtain ⟨V, n, hn, k, _, h⟩ := exists_named_span g
  have sq' := h.isPullback dom
  rw [Names, h]
  apply Subobject.mk_eq_mk_of_comm _ _ (sq'.isoIsPullback _ _ sq)
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem existsUnique_classifying (m : U ⟶ X) [Mono m] (h : Admissible truthRepresentation S
    (Subobject.mk m)) (f : U ⟶ Y) : ∃! g : X ⟶ Lift S Y, IsPullback f m (liftUnit dom Y) g :=
  ⟨classifySpan m f h, (classifySpan_names m f h).isPullback dom, fun _ hg =>
    ((names_iff_isPullback dom m f).mpr hg).unique (classifySpan_names m f h)⟩

end
end EffectiveTopos.Partiality
