module

public import EffectiveTopos.ExactCompletion.Restriction
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Equalizers of quotient presentations

The agreement guard records equality of the two outputs and support in the
source. Restricting the source equality to this guard gives the equalizer.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, v} p}

def agreementGuard (f g : X ⟶ Y) : Realizability.Relation p X X :=
  (((Realizability.Relation.identity X ⊓ X.equality) ⊓
    f.relation.comp g.relation.dagger) ⊓ g.relation.comp f.relation.dagger)

def equalizerDomain (f g : X ⟶ Y) : Subdomain X where
  guard := agreementGuard f g
  symmetric := by
    simp only [agreementGuard, Realizability.Relation.dagger_inf,
      Realizability.Relation.dagger_identity, X.symmetric, Realizability.Relation.dagger_comp,
      Realizability.Relation.dagger_dagger]
    simp only [inf_comm, inf_left_comm]
  subidentity := inf_le_left.trans (inf_le_left.trans inf_le_left)
  bounded := inf_le_left.trans (inf_le_left.trans inf_le_right)

theorem agreement_guard_comp (f g : X ⟶ Y) :
    (agreementGuard f g).comp f.relation ≤ g.relation := by
  calc
    _ ≤ (g.relation.comp f.relation.dagger).comp f.relation :=
      Realizability.Relation.comp_mono inf_le_right le_rfl
    _ = g.relation.comp (f.relation.dagger.comp f.relation) :=
      Realizability.Relation.comp_assoc _ _ _
    _ ≤ g.relation.comp Y.equality := Realizability.Relation.comp_mono le_rfl f.single
    _ = g.relation := g.right

theorem equalizer_condition (f g : X ⟶ Y) :
    (equalizerDomain f g).inclusion ≫ f = (equalizerDomain f g).inclusion ≫ g := by
  apply Hom.eq_of_le
  change ((equalizerDomain f g).obj.equality.comp X.equality).comp f.relation ≤
    ((equalizerDomain f g).obj.equality.comp X.equality).comp g.relation
  calc
    _ = (equalizerDomain f g).obj.equality.comp f.relation := by
      rw [Realizability.Relation.comp_assoc, f.left]
    _ = ((agreementGuard f g).comp X.equality).comp
        ((agreementGuard f g).comp f.relation) := by
      simp only [Realizability.Relation.comp_assoc]; rfl
    _ ≤ ((agreementGuard f g).comp X.equality).comp g.relation :=
      Realizability.Relation.comp_mono le_rfl (agreement_guard_comp f g)
    _ = (agreementGuard f g).comp g.relation := by
      rw [Realizability.Relation.comp_assoc, g.left]
    _ ≤ (equalizerDomain f g).obj.equality.comp g.relation :=
      Realizability.Relation.comp_mono (Subdomain.guard_le_equality _) le_rfl
    _ = ((equalizerDomain f g).obj.equality.comp X.equality).comp g.relation := by
      exact ((Realizability.Relation.comp_assoc _ _ _).trans
        (congrArg (fun r => (equalizerDomain f g).obj.equality.comp r) g.left)).symm

theorem agreement_saturation {Z : RealizabilityObject.{u, v} p} (f g : X ⟶ Y)
    (h : Z ⟶ X) (he : h ≫ f = h ≫ g) :
    h.relation.comp (agreementGuard f g) = h.relation := by
  have he' : h.relation.comp f.relation = h.relation.comp g.relation :=
    congrArg Hom.relation he
  have hfac : h.relation ≤ (h.relation.comp f.relation).comp f.relation.dagger := by
    calc
      h.relation = h.relation.comp X.equality := h.right.symm
      _ ≤ h.relation.comp (f.relation.comp f.relation.dagger) :=
        Realizability.Relation.comp_mono le_rfl f.total
      _ = _ := (Realizability.Relation.comp_assoc _ _ _).symm
  have hb : h.relation.dagger.comp h.relation ≤ g.relation.comp f.relation.dagger := by
    calc
      _ ≤ h.relation.dagger.comp ((h.relation.comp f.relation).comp f.relation.dagger) :=
        Realizability.Relation.comp_mono le_rfl hfac
      _ = ((h.relation.dagger.comp h.relation).comp g.relation).comp f.relation.dagger := by
        rw [he']; simp only [Realizability.Relation.comp_assoc]
      _ ≤ (X.equality.comp g.relation).comp f.relation.dagger :=
        Realizability.Relation.comp_mono
          (Realizability.Relation.comp_mono h.single le_rfl) le_rfl
      _ = _ := by rw [g.left]
  have hb' : h.relation.dagger.comp h.relation ≤ f.relation.comp g.relation.dagger := by
    simpa only [Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger] using
      Realizability.Relation.dagger_mono hb
  have hd : Realizability.Relation.range h.relation ≤ agreementGuard f g :=
    le_inf (le_inf (le_inf inf_le_left (inf_le_right.trans h.single))
      (inf_le_right.trans hb')) (inf_le_right.trans hb)
  apply le_antisymm
  · change h.relation.comp (equalizerDomain f g).guard ≤ h.relation
    exact le_of_le_of_eq
      (Realizability.Relation.comp_mono (le_refl h.relation) (equalizerDomain f g).subidentity)
      (Realizability.Relation.comp_identity h.relation)
  · calc
      h.relation = h.relation.comp (Realizability.Relation.range h.relation) :=
        (Realizability.Relation.comp_range h.relation).symm
      _ ≤ _ := Realizability.Relation.comp_mono le_rfl hd

def equalizerLift {Z : RealizabilityObject.{u, v} p} (f g : X ⟶ Y) (h : Z ⟶ X)
    (he : h ≫ f = h ≫ g) : Z ⟶ (equalizerDomain f g).obj :=
  (equalizerDomain f g).lift h (agreement_saturation f g h he)

def equalizerIsLimit (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (equalizerDomain f g).inclusion (equalizer_condition f g)) :=
  Fork.IsLimit.mk _ (fun s => equalizerLift f g s.ι s.condition)
    (fun s => (equalizerDomain f g).lift_inclusion s.ι _)
    (fun s _ hm => (cancel_mono (equalizerDomain f g).inclusion).mp
      (hm.trans ((equalizerDomain f g).lift_inclusion s.ι _).symm))

instance (f g : X ⟶ Y) : HasEqualizer f g := HasLimit.mk ⟨_, equalizerIsLimit f g⟩

end EffectiveTopos.RealizabilityObject
