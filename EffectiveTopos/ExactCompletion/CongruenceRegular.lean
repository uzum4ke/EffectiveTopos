module

public import EffectiveTopos.ExactCompletion.RelationSpans
public import EffectiveTopos.ExactCompletion.Kernel

/-!
# Congruence quotients are regular epimorphisms

Assembly spans supply a parallel pair for every supported congruence. The
existing descent property therefore supplies a categorical coequalizer.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

namespace Congruence

variable {X W : RealizabilityObject.{u, v} p} (R : Congruence X)

theorem conditionOfSpan (a b : W ⟶ X)
    (hab : a.relation.dagger.comp b.relation = R.relation) :
    a ≫ R.projection = b ≫ R.projection := by
  have hba : b.relation.dagger.comp a.relation = R.relation := by
    simpa only [Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger,
      R.symmetric] using congrArg Realizability.Relation.dagger hab
  apply Hom.eq_of_le
  change a.relation.comp R.relation ≤ b.relation.comp R.relation
  calc
    _ = (W.equality.comp a.relation).comp R.relation := by rw [a.left]
    _ ≤ ((b.relation.comp b.relation.dagger).comp a.relation).comp R.relation :=
      Realizability.Relation.comp_mono
        (Realizability.Relation.comp_mono b.total le_rfl) le_rfl
    _ = b.relation.comp ((b.relation.dagger.comp a.relation).comp R.relation) := by
      simp only [Realizability.Relation.comp_assoc]
    _ = b.relation.comp R.relation := by rw [hba, R.idempotent]

theorem saturatedOfSpan {Y : RealizabilityObject.{u, v} p} (a b : W ⟶ X)
    (hab : a.relation.dagger.comp b.relation = R.relation) (f : X ⟶ Y)
    (hf : a ≫ f = b ≫ f) : R.relation.comp f.relation = f.relation := by
  have he : a.relation.comp f.relation = b.relation.comp f.relation := congrArg Hom.relation hf
  apply le_antisymm
  · calc
      _ = a.relation.dagger.comp (b.relation.comp f.relation) := by
        rw [← hab, Realizability.Relation.comp_assoc]
      _ = (a.relation.dagger.comp a.relation).comp f.relation := by
        rw [← he, ← Realizability.Relation.comp_assoc]
      _ ≤ X.equality.comp f.relation := Realizability.Relation.comp_mono a.single le_rfl
      _ = f.relation := f.left
  · calc
      f.relation = X.equality.comp f.relation := f.left.symm
      _ ≤ _ := Realizability.Relation.comp_mono R.reflexive le_rfl

def quotientIsColimitOfSpan (a b : W ⟶ X)
    (hab : a.relation.dagger.comp b.relation = R.relation) :
    IsColimit (Cofork.ofπ R.projection (R.conditionOfSpan a b hab)) :=
  Cofork.IsColimit.mk _
    (fun s => R.desc s.π (R.saturatedOfSpan a b hab s.π s.condition))
    (fun _ => R.projection_desc _ _)
    (fun _ _ h => (cancel_epi R.projection).mp (h.trans (R.projection_desc _ _).symm))

instance : IsRegularEpi R.projection where
  regularEpi := by
    obtain ⟨W, a, b, hab⟩ := exists_assembly_span R.relation R.left R.right
    exact ⟨{
      W := Assembly.quotientObject W
      left := a
      right := b
      w := R.conditionOfSpan a b hab
      isColimit := R.quotientIsColimitOfSpan a b hab }⟩

end Congruence

variable {X Y : RealizabilityObject.{u, v} p}

instance kernelComparison_mono (f : X ⟶ Y) : Mono (kernelComparison f) :=
  mono_of_relational_kernel _ rfl

theorem inverse_relation (f : X ⟶ Y) [IsIso f] : (inv f).relation = f.relation.dagger := by
  have hfb : f.relation.comp (inv f).relation = X.equality :=
    congrArg Hom.relation (IsIso.hom_inv_id f)
  have hbf : (inv f).relation.comp f.relation = Y.equality :=
    congrArg Hom.relation (IsIso.inv_hom_id f)
  apply le_antisymm
  · calc
      (inv f).relation = (inv f).relation.comp X.equality := (inv f).right.symm
      _ ≤ (inv f).relation.comp (f.relation.comp f.relation.dagger) :=
        Realizability.Relation.comp_mono le_rfl f.total
      _ = Y.equality.comp f.relation.dagger := by
        rw [← Realizability.Relation.comp_assoc, hbf]
      _ = _ := f.dagger_right
  · calc
      f.relation.dagger = f.relation.dagger.comp X.equality := f.dagger_left.symm
      _ = (f.relation.dagger.comp f.relation).comp (inv f).relation := by
        rw [← hfb, Realizability.Relation.comp_assoc]
      _ ≤ Y.equality.comp (inv f).relation :=
        Realizability.Relation.comp_mono f.single le_rfl
      _ = _ := (inv f).left

theorem isIso_kernel (f : X ⟶ Y) [IsIso f] :
    f.relation.comp f.relation.dagger = X.equality := by
  rw [← inverse_relation f]
  exact congrArg Hom.relation (IsIso.hom_inv_id f)

theorem isIso_image (f : X ⟶ Y) [IsIso f] :
    f.relation.dagger.comp f.relation = Y.equality := by
  rw [← inverse_relation f]
  exact congrArg Hom.relation (IsIso.inv_hom_id f)

theorem regularEpi_of_full_image (f : X ⟶ Y)
    (hf : f.relation.dagger.comp f.relation = Y.equality) : IsRegularEpi f := by
  let e := kernelComparisonIso f hf
  exact isRegularEpi_of_regularEpi (RegularEpi.ofArrowIso
    (Arrow.isoMk (f := Arrow.mk (kernelCongruence f).projection) (g := Arrow.mk f)
      (Iso.refl _) e (by
        change 𝟙 X ≫ f = (kernelCongruence f).projection ≫ kernelComparison f
        rw [Category.id_comp, kernel_factorization]))
    (IsRegularEpi.getStruct (kernelCongruence f).projection))

theorem full_image_of_regularEpi (f : X ⟶ Y) [IsRegularEpi f] :
    f.relation.dagger.comp f.relation = Y.equality := by
  have : IsIso (kernelComparison f) := ExtremalEpi.isIso f (kernelCongruence f).projection
    (kernelComparison f) (kernel_factorization f)
  exact isIso_image (kernelComparison f)

theorem regularEpi_iff_full_image (f : X ⟶ Y) :
    IsRegularEpi f ↔ f.relation.dagger.comp f.relation = Y.equality :=
  ⟨fun _ => full_image_of_regularEpi f, regularEpi_of_full_image f⟩

theorem kernel_of_mono (f : X ⟶ Y) [Mono f] :
    f.relation.comp f.relation.dagger = X.equality := by
  let q := (kernelCongruence f).projection
  have : Mono q := {
    right_cancellation a b he := by
      apply (cancel_mono f).mp
      rw [← kernel_factorization f, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun h => h ≫ kernelComparison f) he }
  have : IsIso q := isIso_of_regularEpi_of_mono q (IsRegularEpi.getStruct q)
  have hk := isIso_kernel q
  change (kernelCongruence f).relation.comp (kernelCongruence f).relation.dagger =
    X.equality at hk
  rw [(kernelCongruence f).symmetric, (kernelCongruence f).idempotent] at hk
  exact hk

end EffectiveTopos.RealizabilityObject
