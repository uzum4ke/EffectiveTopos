module

public import EffectiveTopos.ExactCompletion.PullbackRelations
public import Mathlib.CategoryTheory.RegularCategory.Basic

/-!
# Regularity of quotient presentations

Kernel congruences give coequalizers of all kernel pairs. The modular law
proves stability of regular epimorphisms under arbitrary pullback squares.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z W : RealizabilityObject.{u, v} p}

theorem hasCoequalizer_of_isKernelPair {f : X ⟶ Y} {a b : W ⟶ X}
    (h : IsKernelPair f a b) : HasCoequalizer a b :=
  HasColimit.mk ⟨Cofork.ofπ (kernelCongruence f).projection
    ((kernelCongruence f).conditionOfSpan a b (isPullback_relation h)),
    (kernelCongruence f).quotientIsColimitOfSpan a b (isPullback_relation h)⟩

theorem regularEpi_of_isPullback {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) [IsRegularEpi f] :
    IsRegularEpi b := by
  apply regularEpi_of_full_image
  apply le_antisymm b.single
  have hf := full_image_of_regularEpi f
  have hab := isPullback_relation h
  have hba : b.relation.dagger.comp a.relation = g.relation.comp f.relation.dagger := by
    simpa only [Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger]
      using congrArg Realizability.Relation.dagger hab
  let K := a.relation.comp a.relation.dagger
  have h₀ : Y.equality ≤ b.relation.dagger.comp (K.comp b.relation) := by
    calc
      Y.equality ≤ g.relation.comp g.relation.dagger := g.total
      _ = (g.relation.comp f.relation.dagger).comp
          (f.relation.comp g.relation.dagger) := by
        rw [Realizability.Relation.comp_assoc,
          ← Realizability.Relation.comp_assoc f.relation.dagger, hf, g.dagger_right]
      _ = b.relation.dagger.comp (K.comp b.relation) := by
        rw [← hba, ← hab]
        simp only [K, Realizability.Relation.comp_assoc]
  have h₁ : K.comp b.relation ⊓ b.relation ≤ b.relation := by
    calc
      _ ≤ (K ⊓ b.relation.comp b.relation.dagger).comp b.relation :=
        Realizability.Relation.modular_right _ _ _
      _ = W.equality.comp b.relation := by rw [isPullback_joint_kernel h]
      _ = b.relation := b.left
  calc
    Y.equality = b.relation.dagger.comp (K.comp b.relation) ⊓ Y.equality :=
      (inf_eq_right.mpr h₀).symm
    _ ≤ b.relation.dagger.comp
        (K.comp b.relation ⊓ b.relation.comp Y.equality) := by
      simpa only [Realizability.Relation.dagger_dagger] using
        Realizability.Relation.modular b.relation.dagger (K.comp b.relation) Y.equality
    _ ≤ b.relation.dagger.comp b.relation := by
      rw [b.right]
      exact Realizability.Relation.comp_mono le_rfl h₁

theorem regularEpiIsStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (.regularEpi (RealizabilityObject.{u, v} p)) := by
  apply MorphismProperty.IsStableUnderBaseChange.of_forall_exists_isPullback
  intro X Y Z f g _ hg
  have : IsRegularEpi g := hg
  exact ⟨pullback g f, pullback.snd g f, pullback.fst g f,
    (IsPullback.of_hasPullback g f).flip,
    regularEpi_of_isPullback (IsPullback.of_hasPullback g f)⟩

/-- The category of realizability-valued partial equivalence relations is regular. -/
instance : Regular (RealizabilityObject.{u, v} p) where
  hasCoequalizer_of_isKernelPair := hasCoequalizer_of_isKernelPair
  regularEpiIsStableUnderBaseChange := regularEpiIsStableUnderBaseChange

end EffectiveTopos.RealizabilityObject
