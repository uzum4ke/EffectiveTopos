module

public import EffectiveTopos.Topos.Partiality.Domains
public import EffectiveTopos.Topos.Logic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Families of partial singletons

Inside the power object we cut out the locus where the membership projection
has at most one element in each fiber. Its support is the existential image
of membership. Both conditions commute with arbitrary change of parameter.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Partiality

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {B D X Y Z : RealizabilityObject.{u, max u v} p}

noncomputable section

theorem factors_iff_top (S : Subobject B) (f : X ⟶ B) :
    S.Factors f ↔ ⊤ ≤ (Subobject.pullback f).obj S := by
  rw [Subobject.top_eq_id, subobject_mk_le_pullback_iff]
  rw [Category.id_comp]
  exact Subobject.factors_iff S f

theorem factors_forall (r : D ⟶ B) (S : Subobject D) (f : X ⟶ B) :
    (forallSubobject r S).Factors f ↔ S.Factors (pullback.fst r f) := by
  rw [factors_iff_top, forall_beckChevalley (IsPullback.of_hasPullback r f),
    ← pullback_forall_adj, Subobject.pullback_top, factors_iff_top]

/-- The universal membership relation, projected onto its parameter. -/
def memberBase (Y : RealizabilityObject.{u, max u v} p) :
    (powerMembership Y : RealizabilityObject.{u, max u v} p) ⟶ powerObject Y :=
  (powerMembership Y).arrow ≫ snd _ _

def familyBase (g : X ⟶ powerObject Y) : (powerFamily g : RealizabilityObject.{u, max u v} p) ⟶ X :=
  (powerFamily g).arrow ≫ snd _ _

theorem productProjection_square (Y : RealizabilityObject.{u, max u v} p) (g : X ⟶ B) :
    IsPullback (Y ◁ g) (snd Y X) (snd Y B) g := by
  apply IsPullback.mk' (whiskerLeft_snd _ _)
  · intro W a b he hs
    refine CartesianMonoidalCategory.hom_ext a b ?_ hs
    simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst _ _) he
  · intro W a b h
    refine ⟨lift (a ≫ fst _ _) b, ?_, lift_snd _ _⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [h]

theorem familyBase_square (g : X ⟶ powerObject Y) :
    ∃ k, IsPullback k (familyBase g) (memberBase Y) g := by
  let R := powerMembership Y
  have he := powerFamily_membership g
  let e := Subobject.isoOfEq _ _ he
  let k := e.hom ≫ Subobject.pullbackπ (Y ◁ g) R
  have hmem : IsPullback k (powerFamily g).arrow R.arrow (Y ◁ g) := by
    have fac : e.hom ≫ ((Subobject.pullback (Y ◁ g)).obj R).arrow = (powerFamily g).arrow :=
      Subobject.ofLE_arrow _
    exact (Subobject.isPullback (Y ◁ g) R).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [k]) (by simp [← fac]) (by simp) (by simp)
  exact ⟨k, hmem.paste_vert (productProjection_square Y g)⟩

def singletonLocus (r : D ⟶ B) : Subobject B :=
  forallSubobject (pullback.fst r r ≫ r)
    (equalizerSubobject (pullback.fst r r) (pullback.snd r r))

/-- Single-valuedness can be tested by cancellation after any base change. -/
theorem singletonLocus_factors {r : D ⟶ B} {f : X ⟶ B} {t : Z ⟶ D} {m : Z ⟶ X}
    (sq : IsPullback t m r f) : (singletonLocus r).Factors f ↔ Mono m := by
  rw [singletonLocus, factors_forall, equalizerSubobject_factors_iff]
  let k := pullback.fst r r ≫ r
  constructor
  · intro h
    refine ⟨fun {W} a b he => sq.hom_ext ?_ he⟩
    have hw : (a ≫ t) ≫ r = (b ≫ t) ≫ r := by
      rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc a, he, Category.assoc]
    let l := pullback.lift (a ≫ t) (b ≫ t) hw
    have hl : l ≫ k = (a ≫ m) ≫ f := by
      change l ≫ pullback.fst r r ≫ r = _
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, sq.w, Category.assoc]
    change pullback.fst k f ≫ pullback.fst r r = pullback.fst k f ≫ pullback.snd r r at h
    have H := congrArg (pullback.lift l (a ≫ m) hl ≫ ·) h
    simpa only [← Category.assoc, pullback.lift_fst, l, pullback.lift_snd] using H
  · intro hm
    let a := pullback.fst k f ≫ pullback.fst r r
    let b := pullback.fst k f ≫ pullback.snd r r
    let x := pullback.snd k f
    have ha : a ≫ r = x ≫ f := by
      simpa only [a, Category.assoc] using pullback.condition (f := k) (g := f)
    have hb : b ≫ r = x ≫ f := by
      rw [← ha]
      simp only [a, b, Category.assoc, pullback.condition]
    have he : sq.lift a x ha = sq.lift b x hb :=
      (cancel_mono m).mp ((sq.lift_snd ..).trans (sq.lift_snd ..).symm)
    exact (sq.lift_fst a x ha).symm.trans ((congrArg (· ≫ t) he).trans (sq.lift_fst b x hb))

def extent (Y : RealizabilityObject.{u, max u v} p) :
    Subobject (powerObject Y) :=
  (Subobject.«exists» (memberBase Y)).obj ⊤

theorem extent_substitute (g : X ⟶ powerObject Y) :
    (Subobject.pullback g).obj (extent Y) = imageSubobject (familyBase g) := by
  obtain ⟨k, sq⟩ := familyBase_square g
  rw [extent, subobject_exists_beckChevalley sq, Subobject.pullback_top,
    Subobject.exists_eq_imageSubobject, imageSubobject_iso_comp]

/-- Partial singletons with admissible support. With S = ⊤ this selects all partial singletons. -/
def liftLocus (S : Subobject (truthValues.{u, v} p)) (Y : RealizabilityObject.{u, max u v} p) :
    Subobject (powerObject Y) :=
  singletonLocus (memberBase Y) ⊓ (Subobject.pullback
    (truthRepresentation.homEquiv.symm (extent Y))).obj S

theorem liftLocus_factors (S : Subobject (truthValues.{u, v} p)) (g : X ⟶ powerObject Y) :
    (liftLocus S Y).Factors g ↔ Mono (familyBase g) ∧
      Admissible truthRepresentation S (imageSubobject (familyBase g)) := by
  obtain ⟨k, sq⟩ := familyBase_square g
  rw [liftLocus, factors_iff_top, Subobject.inf_pullback, le_inf_iff, ← factors_iff_top,
    singletonLocus_factors sq, ← factors_iff_top, pullback_factors_iff, admissible_iff_factor]
  apply and_congr_right
  intro _
  have he : g ≫ truthRepresentation.homEquiv.symm (extent Y) =
      truthRepresentation.homEquiv.symm (imageSubobject (familyBase g)) := by
    apply truthRepresentation.homEquiv.eq_symm_apply.mpr
    change classifiedSubobject _ = _
    rw [classifiedSubobject_comp, ← extent_substitute]
    exact congrArg (Subobject.pullback g).obj (truthRepresentation.homEquiv.apply_symm_apply _)
  rw [he]
  exact Subobject.factors_iff _ _

end
end EffectiveTopos.Partiality
