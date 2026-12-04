module

public import EffectiveTopos.ExactCompletion.Functions

/-!
# Supported subobjects of quotient presentations
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

/-- A computationally supported subdomain of a quotient presentation. -/
structure Subdomain (X : RealizabilityObject.{u, v} p) where
  guard : Realizability.Relation p X X
  symmetric : guard.dagger = guard
  subidentity : guard ≤ Realizability.Relation.identity X
  bounded : guard ≤ X.equality

namespace Subdomain

variable {X : RealizabilityObject.{u, v} p} (d : Subdomain X)

theorem guard_idempotent : d.guard.comp d.guard = d.guard :=
  Realizability.Relation.subidentity_idempotent d.guard d.symmetric d.subidentity

abbrev obj : RealizabilityObject.{u, v} p where
  Carrier := X
  equality := (d.guard.comp X.equality).comp d.guard
  symmetric := by simp only [Realizability.Relation.dagger_comp, X.symmetric, d.symmetric,
    Realizability.Relation.comp_assoc]
  idempotent := Realizability.Relation.idempotent_of_symmetric_transitive _
    (by simp only [Realizability.Relation.dagger_comp, X.symmetric, d.symmetric,
      Realizability.Relation.comp_assoc])
    (Realizability.Relation.sandwich_transitive d.subidentity X.idempotent)

theorem equality_le : d.obj.equality ≤ X.equality :=
  Realizability.Relation.sandwich_le d.subidentity

theorem guard_le_equality : d.guard ≤ d.obj.equality := by
  calc
    d.guard = (d.guard.comp d.guard).comp d.guard := by rw [d.guard_idempotent, d.guard_idempotent]
    _ ≤ (d.guard.comp X.equality).comp d.guard :=
      Realizability.Relation.comp_mono
        (Realizability.Relation.comp_mono le_rfl d.bounded) le_rfl

theorem equality_absorb : (d.obj.equality.comp X.equality).comp d.obj.equality =
    d.obj.equality := by
  apply le_antisymm (Realizability.Relation.sandwich_absorb_le d.subidentity X.idempotent)
  calc
    d.obj.equality = (d.obj.equality.comp d.obj.equality).comp d.obj.equality := by
      rw [d.obj.idempotent, d.obj.idempotent]
    _ ≤ (d.obj.equality.comp X.equality).comp d.obj.equality :=
      Realizability.Relation.comp_mono
        (Realizability.Relation.comp_mono le_rfl d.equality_le) le_rfl

theorem inclusion_kernel :
    (d.obj.equality.comp X.equality).comp (d.obj.equality.comp X.equality).dagger =
      d.obj.equality := by
  rw [Realizability.Relation.dagger_comp, X.symmetric, d.obj.symmetric]
  calc
    _ = d.obj.equality.comp ((X.equality.comp X.equality).comp d.obj.equality) := by
      simp only [Realizability.Relation.comp_assoc]
    _ = (d.obj.equality.comp X.equality).comp d.obj.equality := by
      rw [X.idempotent]
      exact (Realizability.Relation.comp_assoc _ _ _).symm
    _ = d.obj.equality := d.equality_absorb

def inclusion : d.obj ⟶ X where
  relation := d.obj.equality.comp X.equality
  left := by
    simpa only [Realizability.Relation.comp_assoc] using
      congrArg (fun r => r.comp X.equality) d.obj.idempotent
  right := by rw [Realizability.Relation.comp_assoc, X.idempotent]
  total := d.inclusion_kernel.symm.le
  single := by
    have hm : d.obj.equality.comp X.equality ≤ X.equality := by
      simpa only [X.idempotent] using
        Realizability.Relation.comp_mono d.equality_le (le_refl X.equality)
    have hm' : (d.obj.equality.comp X.equality).dagger ≤ X.equality := by
      simpa only [X.symmetric] using Realizability.Relation.dagger_mono hm
    simpa only [X.idempotent] using Realizability.Relation.comp_mono hm' hm

instance : Mono d.inclusion := mono_of_relational_kernel _ d.inclusion_kernel

def lift {Z : RealizabilityObject.{u, v} p} (h : Z ⟶ X)
    (hd : h.relation.comp d.guard = h.relation) : Z ⟶ d.obj where
  relation := h.relation
  left := h.left
  right := by
    change h.relation.comp ((d.guard.comp X.equality).comp d.guard) = h.relation
    rw [← Realizability.Relation.comp_assoc, ← Realizability.Relation.comp_assoc,
      hd, h.right, hd]
  total := h.total
  single := by
    have hh : d.guard.comp h.relation.dagger = h.relation.dagger := by
      simpa only [Realizability.Relation.dagger_comp, d.symmetric] using
        congrArg Realizability.Relation.dagger hd
    calc
      h.relation.dagger.comp h.relation =
          (d.guard.comp h.relation.dagger).comp (h.relation.comp d.guard) := by rw [hh, hd]
      _ = (d.guard.comp (h.relation.dagger.comp h.relation)).comp d.guard := by
        simp only [Realizability.Relation.comp_assoc]
      _ ≤ (d.guard.comp X.equality).comp d.guard :=
        Realizability.Relation.comp_mono
          (Realizability.Relation.comp_mono le_rfl h.single) le_rfl

@[simp] theorem lift_inclusion {Z : RealizabilityObject.{u, v} p} (h : Z ⟶ X)
    (hd : h.relation.comp d.guard = h.relation) : d.lift h hd ≫ d.inclusion = h := by
  apply Hom.ext
  change (d.lift h hd).relation.comp (d.obj.equality.comp X.equality) = h.relation
  rw [← Realizability.Relation.comp_assoc, (d.lift h hd).right]
  exact h.right

end Subdomain

end EffectiveTopos.RealizabilityObject
