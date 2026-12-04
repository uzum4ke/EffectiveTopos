module

public import EffectiveTopos.ExactCompletion.Regular
public import EffectiveTopos.Realizability.RelationSpanImages
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# Comparison of jointly monic spans
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {U V X Y : RealizabilityObject.{u, v} p}

theorem pairLift_mono (a : U ⟶ X) (b : U ⟶ Y) (h : JointlyMono₂ a b) :
    Mono (pairLift a b) where
  right_cancellation c d he := h.right_cancellation c d
    (by simpa only [Category.assoc, pairLift_fst] using
      congrArg (fun k => k ≫ productFst X Y) he)
    (by simpa only [Category.assoc, pairLift_snd] using
      congrArg (fun k => k ≫ productSnd X Y) he)

theorem spanComparison_isIso (a : U ⟶ X) (b : U ⟶ Y)
    (c : V ⟶ X) (d : V ⟶ Y) (l : U ⟶ V)
    (hu : JointlyMono₂ a b) (hv : JointlyMono₂ c d)
    (ha : l ≫ c = a) (hb : l ≫ d = b)
    (he : a.relation.dagger.comp b.relation = c.relation.dagger.comp d.relation) :
    IsIso l := by
  have : Mono l := {
    right_cancellation f g h := hu.right_cancellation f g
      (by rw [← ha, ← Category.assoc, h, Category.assoc])
      (by rw [← hb, ← Category.assoc, h, Category.assoc]) }
  have : Mono (pairLift c d) := pairLift_mono c d hv
  let j := pairLift a b
  let k := pairLift c d
  have hj : l ≫ k = j := by
    apply BinaryFan.IsLimit.hom_ext (productIsLimit X Y)
    · change (l ≫ pairLift c d) ≫ productFst X Y = pairLift a b ≫ productFst X Y
      rw [Category.assoc, pairLift_fst, pairLift_fst, ha]
    · change (l ≫ pairLift c d) ≫ productSnd X Y = pairLift a b ≫ productSnd X Y
      rw [Category.assoc, pairLift_snd, pairLift_snd, hb]
  have hker : k.relation.comp k.relation.dagger = V.equality := kernel_of_mono k
  have himage : j.relation.dagger.comp j.relation = k.relation.dagger.comp k.relation := by
    apply le_antisymm
    · exact Realizability.Relation.fork_image_mono _ _ _ _ _ _ a.single b.single
        (le_of_eq c.right) (le_of_eq d.right) (le_of_eq he)
    · exact Realizability.Relation.fork_image_mono _ _ _ _ _ _ c.single d.single
        (le_of_eq a.right) (le_of_eq b.right) (le_of_eq he.symm)
  have hl : l.relation.dagger.comp l.relation = V.equality := by
    have hcancel : (k.relation.comp (j.relation.dagger.comp j.relation)).comp
        k.relation.dagger = l.relation.dagger.comp l.relation := by
      rw [← congrArg Hom.relation hj]
      change (k.relation.comp
        ((l.relation.comp k.relation).dagger.comp (l.relation.comp k.relation))).comp
          k.relation.dagger = _
      calc
        _ = (V.equality.comp l.relation.dagger).comp (l.relation.comp V.equality) := by
          rw [← hker]
          simp only [Realizability.Relation.dagger_comp, Realizability.Relation.comp_assoc]
        _ = _ := by rw [l.dagger_right, l.right]
    calc
      _ = (k.relation.comp (j.relation.dagger.comp j.relation)).comp k.relation.dagger :=
        hcancel.symm
      _ = (k.relation.comp (k.relation.dagger.comp k.relation)).comp k.relation.dagger := by
        rw [himage]
      _ = V.equality := by
        rw [← Realizability.Relation.comp_assoc, hker, k.left, hker]
  have : IsRegularEpi l := regularEpi_of_full_image l hl
  exact isIso_of_regularEpi_of_mono l (IsRegularEpi.getStruct l)

end EffectiveTopos.RealizabilityObject
