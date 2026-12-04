module

public import EffectiveTopos.Topos.Partiality.PartialMapClassifier
public import EffectiveTopos.Topos.Partiality.RosoliniDominance
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# The lifting monad of a dominance

Binding composes the domain of a partial arrow with the generic domain of
defined values. All equations are tested on generalized elements, not points.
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
variable {T U V W X Y Z : RealizabilityObject.{u, max u v} p}

theorem unit_domain (X : RealizabilityObject.{u, max u v} p) :
    Admissible truthRepresentation S (Subobject.mk (liftUnit dom X)) := by
  obtain ⟨D, m, hm, f, h, hg⟩ := exists_named_span (𝟙 (Lift S X))
  have e := Subobject.pullback_obj_mk (hg.isPullback dom)
  rw [Subobject.pullback_id] at e
  rwa [e]

/-- Generalized-value extensionality. The test object may itself be a domain of definition. -/
theorem lifting_ext (f g : X ⟶ Lift S Y)
    (h : ∀ {W : RealizabilityObject.{u, max u v} p} (x : W ⟶ X) (y : W ⟶ Y),
      x ≫ f = y ≫ liftUnit dom Y ↔ x ≫ g = y ≫ liftUnit dom Y) : f = g := by
  obtain ⟨D, m, hm, v, _, hf⟩ := exists_named_span f
  obtain ⟨E, n, hn, u, _, hg⟩ := exists_named_span g
  have a := hf.isPullback dom
  have b := hg.isPullback dom
  have hw := ((h m v).mp a.w.symm).symm
  have hw' := ((h n u).mpr b.w.symm).symm
  have eq : Subobject.mk (lift v m) = Subobject.mk (lift u n) := by
    apply le_antisymm
    · apply Subobject.mk_le_mk_of_comm (b.lift v m hw)
      ext <;> simp
    · apply Subobject.mk_le_mk_of_comm (a.lift u n hw')
      ext <;> simp
  exact hf.unique (hg.trans eq.symm)

theorem classifying_value {m : U ⟶ X} [Mono m] {v : U ⟶ Y} {f : X ⟶ Lift S Y}
    (hn : Names f m v) (x : W ⟶ X) (y : W ⟶ Y) :
    x ≫ f = y ≫ liftUnit dom Y ↔ ∃ a : W ⟶ U, a ≫ m = x ∧ a ≫ v = y := by
  let sq := hn.isPullback dom
  constructor
  · exact fun h => ⟨sq.lift y x h.symm, sq.lift_snd .., sq.lift_fst ..⟩
  · rintro ⟨a, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, sq.w]

theorem bindDomain_admissible (f : X ⟶ Lift S Y) : Admissible truthRepresentation S
    (Subobject.mk (pullback.snd (liftUnit dom Y) f ≫ liftUnit dom X)) := by
  let m := pullback.snd (liftUnit dom Y) f
  have hm : Admissible truthRepresentation S (Subobject.mk m) := by
    rw [← Subobject.pullback_obj_mk (IsPullback.of_hasPullback (liftUnit dom Y) f)]
    exact admissible_pullback _ _ f (unit_domain dom Y)
  exact dom.comp _ _ hm (unit_domain dom X)

def liftBind (f : X ⟶ Lift S Y) : Lift S X ⟶ Lift S Y :=
  classifySpan _ (pullback.fst _ _) (bindDomain_admissible dom f)

theorem Names.bind {f : X ⟶ Lift S Y} {m : U ⟶ X} [Mono m] {v : U ⟶ Y} (h : Names f m v) :
    Names (liftBind dom f) (m ≫ liftUnit dom X) v := by
  have sq := h.isPullback dom
  have hc := classifySpan_names _ (pullback.fst (liftUnit dom Y) f) (bindDomain_admissible dom f)
  change Lift.family (classifySpan _ _ _) = _
  rw [hc]
  apply Subobject.mk_eq_mk_of_comm _ _ sq.isoPullback.symm
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem bind_value (f : X ⟶ Lift S Y) (w : W ⟶ Lift S X) (y : W ⟶ Y) :
    w ≫ liftBind dom f = y ≫ liftUnit dom Y ↔
      ∃ x : W ⟶ X, w = x ≫ liftUnit dom X ∧ x ≫ f = y ≫ liftUnit dom Y := by
  have h : Names (liftBind dom f) (pullback.snd (liftUnit dom Y) f ≫ liftUnit dom X)
      (pullback.fst (liftUnit dom Y) f) := classifySpan_names _ _ (bindDomain_admissible dom f)
  rw [classifying_value dom h]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a ≫ pullback.snd _ _, (Category.assoc ..).symm,
      by rw [Category.assoc, Category.assoc, pullback.condition]⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨pullback.lift y x hx.symm, by simp, by simp⟩

@[simp] theorem unit_bind (f : X ⟶ Lift S Y) : liftUnit dom X ≫ liftBind dom f = f := by
  apply lifting_ext dom
  intro W w y
  rw [← Category.assoc, bind_value]
  constructor
  · rintro ⟨x, h, hx⟩
    exact (cancel_mono _).mp h ▸ hx
  · exact fun h => ⟨w, rfl, h⟩

@[simp] theorem bind_unit (X : RealizabilityObject.{u, max u v} p) :
    liftBind dom (liftUnit dom X) = 𝟙 _ := by
  apply lifting_ext dom
  intro W w x
  rw [bind_value, Category.comp_id]
  exact ⟨fun ⟨_, h, h'⟩ => h.trans h', fun h => ⟨x, h, rfl⟩⟩

theorem bind_assoc (f : X ⟶ Lift S Y) (g : Y ⟶ Lift S Z) :
    liftBind dom f ≫ liftBind dom g = liftBind dom (f ≫ liftBind dom g) := by
  apply lifting_ext dom
  intro W w z
  rw [← Category.assoc, bind_value, bind_value]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨x, hx, he⟩ := (bind_value dom f w y).mp hy
    exact ⟨x, hx, by rw [← Category.assoc, bind_value]; exact ⟨y, he, hz⟩⟩
  · rintro ⟨x, hx, he⟩
    rw [← Category.assoc, bind_value] at he
    obtain ⟨y, hy, hz⟩ := he
    exact ⟨y, (bind_value dom f w y).mpr ⟨x,hx,hy⟩, hz⟩

/-- The span of a Kleisli composite is the pullback composite of the two spans. -/
theorem names_kleisli {f : X ⟶ Lift S Y} {g : Y ⟶ Lift S Z} {m : U ⟶ X} {n : V ⟶ Y}
    [Mono m] [Mono n] {v : U ⟶ Y} {u : V ⟶ Z} (hf : Names f m v) (hg : Names g n u) :
    Names (f ≫ liftBind dom g) (pullback.snd n v ≫ m) (pullback.fst n v ≫ u) := by
  let i := pullback.snd n v ≫ m
  let k := pullback.fst n v ≫ u
  have hadm {U X Y : RealizabilityObject.{u, max u v} p} {j : U ⟶ X} [Mono j]
      {a : U ⟶ Y} {l : X ⟶ Lift S Y}
      (hl : Names l j a) : Admissible truthRepresentation S (Subobject.mk j) := by
    rw [← Subobject.pullback_obj_mk (hl.isPullback dom)]
    exact admissible_pullback _ _ _ (unit_domain dom Y)
  have hc := dom.comp (pullback.snd n v) m
    (by rw [← Subobject.pullback_obj_mk (IsPullback.of_hasPullback n v)]
        exact admissible_pullback _ _ _ (hadm hg)) (hadm hf)
  have h := classifySpan_names i k hc
  suffices f ≫ liftBind dom g = classifySpan i k hc by rw [this]; exact h
  apply lifting_ext dom
  intro D x z
  rw [← Category.assoc, bind_value, classifying_value dom h]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨a, rfl, rfl⟩ := (classifying_value dom hf _ _).mp hy
    obtain ⟨b, hb, rfl⟩ := (classifying_value dom hg _ _).mp hz
    exact ⟨pullback.lift b a hb, by simp [i], by simp [k]⟩
  · rintro ⟨a, rfl, rfl⟩
    let b := a ≫ pullback.snd n v
    refine ⟨b ≫ v, (classifying_value dom hf _ _).mpr ⟨b, Category.assoc .., rfl⟩,
      (classifying_value dom hg _ _).mpr ⟨a ≫ pullback.fst _ _, ?_, Category.assoc ..⟩⟩
    simp only [b, Category.assoc, pullback.condition]

def liftingFunctor : RealizabilityObject.{u, max u v} p ⥤ RealizabilityObject.{u, max u v} p where
  obj := Lift S
  map f := liftBind dom (f ≫ liftUnit dom _)
  map_id _ := by simp
  map_comp f g := by rw [bind_assoc]; simp

def liftingMonad : Monad (RealizabilityObject.{u, max u v} p) where
  toFunctor := liftingFunctor dom
  η := { app := liftUnit dom, naturality := fun X Y f => by
           change f ≫ liftUnit dom Y = liftUnit dom X ≫ liftBind dom _
           rw [unit_bind] }
  μ := { app := fun X => liftBind dom (𝟙 (Lift S X)), naturality := fun X Y f => by
           change liftBind dom (_ ≫ _) ≫ liftBind dom (𝟙 _) =
             liftBind dom (𝟙 _) ≫ liftBind dom (f ≫ liftUnit dom Y)
           rw [bind_assoc, bind_assoc, Category.assoc, unit_bind, Category.id_comp]
           exact congrArg (liftBind dom) (Category.comp_id _) }
  assoc X := by
    change liftBind dom (_ ≫ _) ≫ liftBind dom (𝟙 _) = liftBind dom (𝟙 _) ≫ liftBind dom (𝟙 _)
    rw [bind_assoc, bind_assoc, Category.assoc, unit_bind, Category.id_comp]
    exact congrArg (liftBind dom) (Category.comp_id _)
  left_unit X := unit_bind dom _
  right_unit X := by
    change liftBind dom (liftUnit dom X ≫ liftUnit dom (Lift S X)) ≫ liftBind dom (𝟙 _) =
      𝟙 (Lift S X)
    rw [bind_assoc, Category.assoc, unit_bind, Category.comp_id, bind_unit]

abbrev RosoliniLift := Lift semidecidableTruth.{v}
def rosoliniLiftingMonad := liftingMonad rosoliniDominance.{v}

end
end EffectiveTopos.Partiality
