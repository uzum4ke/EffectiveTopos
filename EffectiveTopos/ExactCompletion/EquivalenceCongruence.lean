module

public import EffectiveTopos.ExactCompletion.Regular
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# Internal equivalence relations as computational congruences
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X W : RealizabilityObject.{u, v} p} {a b : W ⟶ X}

theorem equivalence_symmetric (e : CategoryTheory.EquivalenceRelation a b) :
    (a.relation.dagger.comp b.relation).dagger = a.relation.dagger.comp b.relation := by
  have hs : e.s ≫ e.s = 𝟙 W := e.right_cancellation _ _
    (by rw [Category.assoc, e.symmetry₁, e.symmetry₂, Category.id_comp])
    (by rw [Category.assoc, e.symmetry₂, e.symmetry₁, Category.id_comp])
  let i : W ≅ W := ⟨e.s, e.s, hs, hs⟩
  have : IsIso e.s := i.isIso_hom
  have ha : e.s.relation.comp a.relation = b.relation := congrArg Hom.relation e.symmetry₁
  have hb : e.s.relation.comp b.relation = a.relation := congrArg Hom.relation e.symmetry₂
  calc
    _ = b.relation.dagger.comp a.relation := by
      rw [Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger]
    _ = (e.s.relation.comp a.relation).dagger.comp (e.s.relation.comp b.relation) := by
      rw [ha, hb]
    _ = a.relation.dagger.comp
        ((e.s.relation.dagger.comp e.s.relation).comp b.relation) := by
      simp only [Realizability.Relation.dagger_comp, Realizability.Relation.comp_assoc]
    _ = _ := by rw [isIso_image e.s, b.left]

theorem equivalence_transitive (e : CategoryTheory.EquivalenceRelation a b) :
    (a.relation.dagger.comp b.relation).comp (a.relation.dagger.comp b.relation) ≤
      a.relation.dagger.comp b.relation := by
  have hp : IsPullback e.c.fst e.c.snd b a := IsPullback.of_isLimit e.isLimit
  have ht₁ : e.t.relation.comp a.relation = e.c.fst.relation.comp a.relation :=
    congrArg Hom.relation e.transitivity₁
  have ht₂ : e.t.relation.comp b.relation = e.c.snd.relation.comp b.relation :=
    congrArg Hom.relation e.transitivity₂
  calc
    _ = a.relation.dagger.comp ((b.relation.comp a.relation.dagger).comp b.relation) := by
      simp only [Realizability.Relation.comp_assoc]
    _ = (e.c.fst.relation.comp a.relation).dagger.comp
        (e.c.snd.relation.comp b.relation) := by
      rw [← isPullback_relation hp, Realizability.Relation.dagger_comp]
      simp only [Realizability.Relation.comp_assoc]
    _ = a.relation.dagger.comp
        ((e.t.relation.dagger.comp e.t.relation).comp b.relation) := by
      rw [← ht₁, ← ht₂, Realizability.Relation.dagger_comp]
      simp only [Realizability.Relation.comp_assoc]
    _ ≤ a.relation.dagger.comp (W.equality.comp b.relation) :=
      Realizability.Relation.comp_mono le_rfl
        (Realizability.Relation.comp_mono e.t.single le_rfl)
    _ = _ := by rw [b.left]

theorem equivalence_reflexive (e : CategoryTheory.EquivalenceRelation a b) :
    X.equality ≤ a.relation.dagger.comp b.relation := by
  have ha : e.r.relation.comp a.relation = X.equality := congrArg Hom.relation e.reflexivity₁
  have hb : e.r.relation.comp b.relation = X.equality := congrArg Hom.relation e.reflexivity₂
  calc
    X.equality = (e.r.relation.comp a.relation).dagger.comp
        (e.r.relation.comp b.relation) := by rw [ha, hb, X.symmetric, X.idempotent]
    _ = a.relation.dagger.comp
        ((e.r.relation.dagger.comp e.r.relation).comp b.relation) := by
      simp only [Realizability.Relation.dagger_comp, Realizability.Relation.comp_assoc]
    _ ≤ a.relation.dagger.comp (W.equality.comp b.relation) :=
      Realizability.Relation.comp_mono le_rfl
        (Realizability.Relation.comp_mono e.r.single le_rfl)
    _ = _ := by rw [b.left]

/-- The uniformly realized congruence presented by an internal equivalence relation. -/
def equivalenceCongruence (e : CategoryTheory.EquivalenceRelation a b) : Congruence X where
  relation := a.relation.dagger.comp b.relation
  symmetric := equivalence_symmetric e
  idempotent := Realizability.Relation.idempotent_of_symmetric_transitive _
    (equivalence_symmetric e) (equivalence_transitive e)
  left := by rw [← Realizability.Relation.comp_assoc, a.dagger_right]
  right := by rw [Realizability.Relation.comp_assoc, b.right]
  reflexive := equivalence_reflexive e

end EffectiveTopos.RealizabilityObject
