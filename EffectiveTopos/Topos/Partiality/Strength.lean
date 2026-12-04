module

public import EffectiveTopos.Topos.Partiality.Lifting

/-!
# Tensorial strength of lifting

Pair a total parameter with the result on precisely its original domain.
The coherence laws are given in generalized-element (parameterized Kleisli)
form, so they apply also to maps out of arbitrary quotient contexts.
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
variable {S : Subobject (truthValues.{u, v} p)} (dom : IsDominance truthRepresentation S)
variable {B D T U V W X Y Z : RealizabilityObject.{u, max u v} p}

theorem liftMap_square (f : X ⟶ Y) : IsPullback f (liftUnit dom X) (liftUnit dom Y)
    ((liftingFunctor dom).map f) := by
  apply IsPullback.mk' (unit_bind dom (f ≫ liftUnit dom Y)).symm
  · intro W a b _ he
    exact (cancel_mono _).mp he
  · intro W y x h
    obtain ⟨a, ha, hy⟩ := (bind_value dom (f ≫ liftUnit dom Y) x y).mp h.symm
    exact ⟨a, (cancel_mono (liftUnit dom Y)).mp (by simpa only [Category.assoc] using hy), ha.symm⟩

theorem Names.map {g : X ⟶ Lift S Y} {m : D ⟶ X} [Mono m] {v : D ⟶ Y}
    (h : Names g m v) (f : Y ⟶ Z) : Names (g ≫ (liftingFunctor dom).map f) m (v ≫ f) :=
  (names_iff_isPullback dom _ _).mpr ((h.isPullback dom).paste_horiz (liftMap_square dom f))

instance whiskerUnit_mono (X Y : RealizabilityObject.{u, max u v} p) : Mono (X ◁ liftUnit dom Y) :=
  (productProjection_square X (liftUnit dom Y)).mono_fst_of_mono (by infer_instance)

def liftStrength (X Y : RealizabilityObject.{u, max u v} p) : X ⊗ Lift S Y ⟶ Lift S (X ⊗ Y) :=
  classifySpan (X ◁ liftUnit dom Y) (𝟙 _) (by
    rw [← Subobject.pullback_obj_mk (productProjection_square X (liftUnit dom Y)).flip]
    exact admissible_pullback _ _ _ (unit_domain dom Y))

theorem strength_names (X Y : RealizabilityObject.{u, max u v} p) :
    Names (liftStrength dom X Y) (X ◁ liftUnit dom Y) (𝟙 _) := by
  unfold liftStrength
  apply classifySpan_names

def pairWith (a : W ⟶ X) (g : W ⟶ Lift S Y) : W ⟶ Lift S (X ⊗ Y) :=
  lift a g ≫ liftStrength dom X Y

theorem Names.pairWith {g : W ⟶ Lift S Y} {m : D ⟶ W} [Mono m] {v : D ⟶ Y}
    (h : Names g m v) (a : W ⟶ X) : Names (pairWith dom a g) m (lift (m ≫ a) v) := by
  have sq := h.isPullback dom
  let b := lift (m ≫ a) v
  have outer : IsPullback (b ≫ snd _ _) m (liftUnit dom Y) (lift a g ≫ snd _ _) := by
    simpa only [b, lift_snd] using sq
  have step : IsPullback b m (X ◁ liftUnit dom Y) (lift a g) :=
    IsPullback.of_right outer (by ext <;> simp [b, sq.w]) (productProjection_square X _).flip
  simpa only [Partiality.pairWith, b, Category.comp_id] using
    (strength_names dom X Y).baseChange step

theorem strength_unit (X Y : RealizabilityObject.{u, max u v} p) :
    X ◁ liftUnit dom Y ≫ liftStrength dom X Y = liftUnit dom (X ⊗ Y) := by
  simpa only [Category.id_comp] using ((strength_names dom X Y).isPullback dom).w.symm

theorem pairWith_natural (a : W ⟶ X) (g : W ⟶ Lift S Y) (u : X ⟶ T) (v : Y ⟶ Z) :
    pairWith dom a g ≫ (liftingFunctor dom).map (u ⊗ₘ v) =
      pairWith dom (a ≫ u) (g ≫ (liftingFunctor dom).map v) := by
  obtain ⟨D,m,hm,b,_,h⟩ := exists_named_span g
  apply ((h.pairWith dom a).map dom (u ⊗ₘ v)).unique
  rw [lift_map, Category.assoc]
  exact (h.map dom v).pairWith dom _

theorem strength_natural (u : X ⟶ T) (v : Y ⟶ Z) :
    liftStrength dom X Y ≫ (liftingFunctor dom).map (u ⊗ₘ v) =
      (u ⊗ₘ (liftingFunctor dom).map v) ≫ liftStrength dom T Z := by
  simpa only [pairWith, lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using
    pairWith_natural dom (fst X (Lift S Y)) (snd X (Lift S Y)) u v

theorem strength_unitor (Y : RealizabilityObject.{u, max u v} p) :
    liftStrength dom (𝟙_ _) Y ≫ (liftingFunctor dom).map (λ_ Y).hom = (λ_ (Lift S Y)).hom := by
  have h := (strength_names dom (𝟙_ _) Y).map dom (λ_ Y).hom
  rw [Category.id_comp, leftUnitor_hom] at h
  apply h.unique
  rw [leftUnitor_hom]
  exact (names_iff_isPullback dom _ _).mpr (productProjection_square _ (liftUnit dom Y)).flip

theorem pairWith_assoc (a : W ⟶ X) (b : W ⟶ Y) (g : W ⟶ Lift S Z) :
    pairWith dom (lift a b) g ≫ (liftingFunctor dom).map (α_ X Y Z).hom =
      pairWith dom a (pairWith dom b g) := by
  obtain ⟨D,m,hm,c,_,h⟩ := exists_named_span g
  have left := (h.pairWith dom (lift a b)).map dom (α_ X Y Z).hom
  have right := (h.pairWith dom b).pairWith dom a
  apply left.unique
  convert right using 2
  ext <;> simp

theorem precomp_pairWith (w : V ⟶ W) (a : W ⟶ X) (g : W ⟶ Lift S Y) :
    w ≫ pairWith dom a g = pairWith dom (w ≫ a) (w ≫ g) := by
  simp only [pairWith, ← Category.assoc, comp_lift]

theorem pairWith_value (a : W ⟶ X) (g : W ⟶ Lift S Y) (w : V ⟶ W) (z : V ⟶ X ⊗ Y) :
    w ≫ pairWith dom a g = z ≫ liftUnit dom _ ↔
      w ≫ a = z ≫ fst _ _ ∧ w ≫ g = (z ≫ snd _ _) ≫ liftUnit dom Y := by
  unfold pairWith
  rw [← Category.assoc, classifying_value dom (strength_names dom X Y)]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by simpa only [Category.comp_id, Category.assoc, whiskerLeft_fst, lift_fst] using
      (congrArg (· ≫ fst _ _) hk).symm,
      by simpa only [Category.comp_id, Category.assoc, whiskerLeft_snd, lift_snd] using
        (congrArg (· ≫ snd _ _) hk).symm⟩
  · rintro ⟨hx, hy⟩
    refine ⟨z, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, Category.comp_id _⟩
    · simpa only [Category.assoc, whiskerLeft_fst, lift_fst] using hx.symm
    · simpa only [Category.assoc, whiskerLeft_snd, lift_snd] using hy.symm

/-- Compatibility with Kleisli extension; taking the identity continuation gives the
multiplication law for tensorial strength. -/
theorem strength_bind (a : W ⟶ X) (g : W ⟶ Lift S Y) (h : Y ⟶ Lift S Z) :
    pairWith dom a (g ≫ liftBind dom h) =
      pairWith dom a g ≫ liftBind dom (pairWith dom (fst X Y) (snd X Y ≫ h)) := by
  apply lifting_ext dom
  intro V w z
  rw [pairWith_value, ← Category.assoc w g, bind_value, ← Category.assoc w, bind_value]
  constructor
  · rintro ⟨hx, y, hy, hz⟩
    refine ⟨lift (w ≫ a) y, (pairWith_value dom a g w _).mpr ?_,
      (pairWith_value dom _ _ _ _).mpr ?_⟩
    · simp only [lift_fst, lift_snd]
      exact ⟨trivial, hy⟩
    · simpa only [lift_fst, ← Category.assoc, lift_snd] using And.intro hx hz
  · rintro ⟨xy, hxy, hz⟩
    obtain ⟨hx, hy⟩ := (pairWith_value dom _ _ _ _).mp hxy
    obtain ⟨hx', hy'⟩ := (pairWith_value dom _ _ _ _).mp hz
    exact ⟨hx.trans hx', xy ≫ snd _ _, hy, by simpa only [Category.assoc] using hy'⟩

end
end EffectiveTopos.Partiality
