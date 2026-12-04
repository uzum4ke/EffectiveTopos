module

public import EffectiveTopos.ExactCompletion.Quotients

/-!
# Kernel congruences

The kernel congruence of a functional relation `F` is `F ; F†`. Its quotient
maps canonically to the codomain. This comparison is an isomorphism when
`F† ; F` is the full equality relation of the codomain.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, v} p}

theorem Hom.dagger_left (f : X ⟶ Y) : f.relation.dagger.comp X.equality = f.relation.dagger := by
  have h := congrArg Realizability.Relation.dagger f.left
  simpa only [Realizability.Relation.dagger_comp, X.symmetric] using h

theorem Hom.dagger_right (f : X ⟶ Y) : Y.equality.comp f.relation.dagger = f.relation.dagger := by
  have h := congrArg Realizability.Relation.dagger f.right
  simpa only [Realizability.Relation.dagger_comp, Y.symmetric] using h

/-- The equivalence relation identifying precisely the outputs of the same map. -/
def kernelCongruence (f : X ⟶ Y) : Congruence X where
  relation := f.relation.comp f.relation.dagger
  symmetric := by simp only [Realizability.Relation.dagger_comp,
    Realizability.Relation.dagger_dagger]
  left := by rw [← Realizability.Relation.comp_assoc, f.left]
  right := by rw [Realizability.Relation.comp_assoc, f.dagger_left]
  reflexive := f.total
  idempotent := by
    apply le_antisymm
    · calc
        (f.relation.comp f.relation.dagger).comp (f.relation.comp f.relation.dagger) =
            f.relation.comp ((f.relation.dagger.comp f.relation).comp f.relation.dagger) := by
          simp only [Realizability.Relation.comp_assoc]
        _ ≤ f.relation.comp (Y.equality.comp f.relation.dagger) :=
          Realizability.Relation.comp_mono le_rfl
            (Realizability.Relation.comp_mono f.single le_rfl)
        _ = f.relation.comp f.relation.dagger := by rw [f.dagger_right]
    · calc
        f.relation.comp f.relation.dagger =
            X.equality.comp (f.relation.comp f.relation.dagger) := by
          rw [← Realizability.Relation.comp_assoc, f.left]
        _ ≤ (f.relation.comp f.relation.dagger).comp (f.relation.comp f.relation.dagger) :=
          Realizability.Relation.comp_mono f.total le_rfl

theorem kernel_saturated (f : X ⟶ Y) :
    (kernelCongruence f).relation.comp f.relation = f.relation := by
  apply le_antisymm
  · calc
      (f.relation.comp f.relation.dagger).comp f.relation =
          f.relation.comp (f.relation.dagger.comp f.relation) :=
        Realizability.Relation.comp_assoc _ _ _
      _ ≤ f.relation.comp Y.equality := Realizability.Relation.comp_mono le_rfl f.single
      _ = f.relation := f.right
  · calc
      f.relation = X.equality.comp f.relation := f.left.symm
      _ ≤ (f.relation.comp f.relation.dagger).comp f.relation :=
        Realizability.Relation.comp_mono f.total le_rfl

def kernelComparison (f : X ⟶ Y) : (kernelCongruence f).quotient ⟶ Y :=
  (kernelCongruence f).desc f (kernel_saturated f)

@[simp] theorem kernel_factorization (f : X ⟶ Y) :
    (kernelCongruence f).projection ≫ kernelComparison f = f :=
  (kernelCongruence f).projection_desc _ _

/-- A map whose relational image is all of its target is its kernel quotient. -/
def kernelComparisonIso (f : X ⟶ Y)
    (hf : f.relation.dagger.comp f.relation = Y.equality) :
    (kernelCongruence f).quotient ≅ Y where
  hom := kernelComparison f
  inv := {
    relation := f.relation.dagger
    left := f.dagger_right
    right := by
      change f.relation.dagger.comp (f.relation.comp f.relation.dagger) = f.relation.dagger
      rw [← Realizability.Relation.comp_assoc, hf, f.dagger_right]
    total := by rw [Realizability.Relation.dagger_dagger, hf]
    single := by rw [Realizability.Relation.dagger_dagger]; exact le_rfl }
  hom_inv_id := Hom.ext rfl
  inv_hom_id := Hom.ext hf

end EffectiveTopos.RealizabilityObject
