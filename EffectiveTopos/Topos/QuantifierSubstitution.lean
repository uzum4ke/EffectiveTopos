module

public import EffectiveTopos.Topos.UniversalQuantification
public import EffectiveTopos.Topos.Descent

/-!
# Quantifiers and substitution

Existential quantification satisfies Beck--Chevalley in a regular category.
Together with the universal adjunction this gives Beck--Chevalley for universal
quantification, for every pullback square of quotient objects.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Regular C]

theorem subobject_exists_beckChevalley {W X Y Z : C}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (S : Subobject X) :
    (Subobject.pullback g).obj ((Subobject.«exists» f).obj S) =
      (Subobject.«exists» b).obj ((Subobject.pullback a).obj S) := by
  let I := (Subobject.«exists» f).obj S
  let P := (Subobject.pullback a).obj S
  let R := (Subobject.pullback g).obj I
  let q := (Subobject.imageFactorisation f S).F.e
  have hq : q ≫ I.arrow = S.arrow ≫ f := (Subobject.imageFactorisation f S).F.fac
  have : StrongEpi q := strongEpi_of_strongEpiMonoFactorisation
    (Regular.strongEpiMonoFactorisation (S.arrow ≫ f)) (Subobject.imageFactorisation f S).isImage
  have : IsRegularEpi q := inferInstance
  let r : (P : C) ⟶ R := (Subobject.isPullback g I).lift
    (Subobject.pullbackπ a S ≫ q) (P.arrow ≫ b) (by
      rw [Category.assoc, hq, ← Category.assoc, (Subobject.isPullback a S).w,
        Category.assoc, h.w, ← Category.assoc])
  have hr₁ : r ≫ Subobject.pullbackπ g I = Subobject.pullbackπ a S ≫ q :=
    (Subobject.isPullback g I).lift_fst _ _ _
  have hr₂ : r ≫ R.arrow = P.arrow ≫ b := (Subobject.isPullback g I).lift_snd _ _ _
  have hp : IsPullback (Subobject.pullbackπ a S) r q (Subobject.pullbackπ g I) := by
    apply IsPullback.of_bot (t := Subobject.isPullback g I) (p := hr₁.symm)
    rw [hr₂, hq]
    exact (Subobject.isPullback a S).paste_vert h
  have : IsRegularEpi r :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hp
      (show IsRegularEpi q from inferInstance)
  let F : StrongEpiMonoFactorisation (P.arrow ≫ b) := {
    I := R
    m := R.arrow
    e := r
    fac := hr₂ }
  exact (Subobject.eq_of_comm
    (IsImage.isoExt (Subobject.imageFactorisation b P).isImage F.toMonoIsImage)
    (IsImage.isoExt_hom_m (Subobject.imageFactorisation b P).isImage F.toMonoIsImage)).symm

end EffectiveTopos

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem forall_beckChevalley {W X Y Z : RealizabilityObject.{u, max u v} p}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (S : Subobject X) :
    (Subobject.pullback g).obj (forallSubobject f S) =
      forallSubobject b ((Subobject.pullback a).obj S) := by
  apply eq_of_forall_le_iff
  intro T
  rw [← (exists_pullback_adj g T _)]
  change (Subobject.«exists» g).obj T ≤ universalAlong f S ↔
    T ≤ universalAlong b ((Subobject.pullback a).obj S)
  rw [universalAlong_adj, subobject_exists_beckChevalley h.flip,
    (exists_pullback_adj a), universalAlong_adj]

end EffectiveTopos.RealizabilityObject
