module

public import EffectiveTopos.ExactCompletion.Exact
public import EffectiveTopos.ExactCompletion.EmbeddingLimits

/-!
# Assembly covers of quotient presentations

Every object is a regular quotient of an embedded assembly. The proof uses
a span presenting its equality relation and preserves uniform realizers.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem exists_assembly_cover (X : RealizabilityObject.{u, v} p) :
    ∃ (W : Assembly.{u, v} p) (q : Assembly.quotientObject W ⟶ X), IsRegularEpi q := by
  obtain ⟨W, a, b, hab⟩ := exists_assembly_span X.equality X.idempotent X.idempotent
  have hba : b.relation.dagger.comp a.relation = X.equality := by
    simpa only [Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger,
      X.symmetric] using congrArg Realizability.Relation.dagger hab
  have he : a = b := by
    apply Hom.eq_of_le
    calc
      a.relation = W.quotientObject.equality.comp a.relation := a.left.symm
      _ ≤ (b.relation.comp b.relation.dagger).comp a.relation :=
        Realizability.Relation.comp_mono b.total le_rfl
      _ = b.relation := by rw [Realizability.Relation.comp_assoc, hba, b.right]
  exact ⟨W, a, regularEpi_of_full_image a (by simpa only [← he] using hab)⟩

/-- An assembly presentation with a regular quotient map. -/
structure AssemblyCover (X : RealizabilityObject.{u, v} p) where
  source : Assembly.{u, v} p
  map : Assembly.quotientObject source ⟶ X
  isRegularEpi : IsRegularEpi map

attribute [instance] AssemblyCover.isRegularEpi

noncomputable def assemblyCover (X : RealizabilityObject.{u, v} p) : AssemblyCover X :=
  let W := Classical.choose (exists_assembly_cover X)
  let q := Classical.choose (Classical.choose_spec (exists_assembly_cover X))
  ⟨W, q, Classical.choose_spec (Classical.choose_spec (exists_assembly_cover X))⟩

theorem span_fac {W X Y : RealizabilityObject.{u, v} p}
    (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Y)
    (h : a.relation.dagger.comp b.relation = f.relation) : a ≫ f = b := by
  symm
  apply Hom.eq_of_le
  calc
    b.relation = W.equality.comp b.relation := b.left.symm
    _ ≤ (a.relation.comp a.relation.dagger).comp b.relation :=
      Realizability.Relation.comp_mono a.total le_rfl
    _ = a.relation.comp f.relation := by rw [Realizability.Relation.comp_assoc, h]

theorem span_cover {W X Y : RealizabilityObject.{u, v} p}
    (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Y)
    (h : a.relation.dagger.comp b.relation = f.relation) : IsRegularEpi a := by
  apply regularEpi_of_full_image
  apply le_antisymm a.single
  have ht : X.equality ≤ a.relation.dagger.comp
      ((b.relation.comp b.relation.dagger).comp a.relation) := by
    calc
    X.equality ≤ f.relation.comp f.relation.dagger := f.total
    _ = a.relation.dagger.comp
        ((b.relation.comp b.relation.dagger).comp a.relation) := by
      rw [← h, Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger]
      simp only [Realizability.Relation.comp_assoc]
  calc
    X.equality = a.relation.dagger.comp
        ((b.relation.comp b.relation.dagger).comp a.relation) ⊓ X.equality :=
      (inf_eq_right.mpr ht).symm
    _ ≤ a.relation.dagger.comp
        (((b.relation.comp b.relation.dagger).comp a.relation) ⊓
          a.relation.comp X.equality) := by
      simpa only [Realizability.Relation.dagger_dagger] using
        Realizability.Relation.modular a.relation.dagger
          ((b.relation.comp b.relation.dagger).comp a.relation) X.equality
    _ ≤ a.relation.dagger.comp a.relation := by
      rw [a.right]
      exact Realizability.Relation.comp_mono le_rfl inf_le_right

end EffectiveTopos.RealizabilityObject
