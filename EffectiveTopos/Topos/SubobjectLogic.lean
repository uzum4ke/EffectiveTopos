module

public import EffectiveTopos.Topos.PowerObjects
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Subobject logic and the internal order on a power object
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

omit [HasFiniteLimits C] in
theorem subobject_mk_le_iff {U X : C} (m : U ⟶ X) [Mono m] (S : Subobject X) :
    Subobject.mk m ≤ S ↔ ∃ k : U ⟶ S, k ≫ S.arrow = m :=
  ⟨fun h => ⟨Subobject.ofMkLE m S h, Subobject.ofMkLE_arrow h⟩,
    fun ⟨k, hk⟩ => Subobject.mk_le_of_comm k hk⟩

theorem subobject_mk_le_pullback_iff {U X Y : C} (m : U ⟶ X) [Mono m]
    (f : X ⟶ Y) (S : Subobject Y) :
    Subobject.mk m ≤ (Subobject.pullback f).obj S ↔
      ∃ k : U ⟶ S, k ≫ S.arrow = m ≫ f := by
  constructor
  · intro h
    refine ⟨Subobject.ofMkLE m _ h ≫ Subobject.pullbackπ f S, ?_⟩
    rw [Category.assoc, (Subobject.isPullback f S).w, ← Category.assoc,
      Subobject.ofMkLE_arrow]
  · rintro ⟨k, hk⟩
    exact Subobject.mk_le_of_comm ((Subobject.isPullback f S).lift k m hk)
      ((Subobject.isPullback f S).lift_snd k m hk)

theorem subobject_le_equalizer_iff {X Y : C} (S : Subobject X) (a b : X ⟶ Y) :
    S ≤ Subobject.mk (equalizer.ι a b) ↔ S.arrow ≫ a = S.arrow ≫ b := by
  constructor
  · intro h
    have he := Subobject.ofLEMk_comp h
    rw [← he, Category.assoc, equalizer.condition, ← Category.assoc, he]
  · intro h
    exact Subobject.le_mk_of_comm (equalizer.lift S.arrow h) (equalizer.lift_ι _ _)

end EffectiveTopos

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : RealizabilityObject.{u, max u v} p}

noncomputable section

/-- The locus on which one family of subobjects is included in another. -/
def internalLe (a b : Y ⟶ powerObject X) : Subobject Y :=
  Subobject.mk (equalizer.ι (powerClassify (powerFamily a ⊓ powerFamily b)) a)

theorem le_internalLe_iff (S : Subobject Y) (a b : Y ⟶ powerObject X) :
    S ≤ internalLe a b ↔ powerFamily (S.arrow ≫ a) ≤ powerFamily (S.arrow ≫ b) := by
  rw [internalLe, subobject_le_equalizer_iff]
  constructor
  · intro h
    have he := congrArg (powerFamily (X := X)) h
    rw [powerFamily_substitute, powerFamily_substitute, powerFamily_classify,
      Subobject.inf_pullback] at he
    rw [powerFamily_substitute, powerFamily_substitute]
    exact inf_eq_left.mp he
  · intro h
    apply (powerHomEquiv X (S : RealizabilityObject p)).injective
    change powerFamily _ = powerFamily _
    rw [powerFamily_substitute, powerFamily_substitute, powerFamily_classify,
      Subobject.inf_pullback]
    rw [powerFamily_substitute, powerFamily_substitute] at h
    exact inf_eq_left.mpr h

end

end EffectiveTopos.RealizabilityObject
