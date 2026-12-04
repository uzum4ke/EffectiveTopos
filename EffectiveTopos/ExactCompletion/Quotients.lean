module

public import EffectiveTopos.ExactCompletion.Embedding
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Quotients and their descent property

A congruence enlarges a presentation's equality while retaining its support.
The quotient keeps the carrier and changes its realizability-valued equality.
Its universal property is descent of saturated functional relations.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

/-- A supported equivalence relation extending the equality of a presentation. -/
structure Congruence (X : RealizabilityObject.{u, v} p) where
  relation : Realizability.Relation p X X
  symmetric : relation.dagger = relation
  idempotent : relation.comp relation = relation
  left : X.equality.comp relation = relation
  right : relation.comp X.equality = relation
  reflexive : X.equality ≤ relation

namespace Congruence

variable {X : RealizabilityObject.{u, v} p} (R : Congruence X)

abbrev quotient : RealizabilityObject.{u, v} p where
  Carrier := X
  equality := R.relation
  symmetric := R.symmetric
  idempotent := R.idempotent

/-- The canonical quotient arrow. -/
def projection : X ⟶ R.quotient where
  relation := R.relation
  left := R.left
  right := R.idempotent
  total := by rw [R.symmetric, R.idempotent]; exact R.reflexive
  single := by rw [R.symmetric, R.idempotent]

/-- A functional relation descends exactly when it respects the enlarged equality. -/
def desc {Y : RealizabilityObject.{u, v} p} (f : X ⟶ Y)
    (hf : R.relation.comp f.relation = f.relation) : R.quotient ⟶ Y where
  relation := f.relation
  left := hf
  right := f.right
  total := calc
    R.relation = R.relation.comp X.equality := R.right.symm
    _ ≤ R.relation.comp (f.relation.comp f.relation.dagger) :=
      Realizability.Relation.comp_mono le_rfl f.total
    _ = f.relation.comp f.relation.dagger := by
      rw [← Realizability.Relation.comp_assoc, hf]
  single := f.single

@[simp] theorem projection_desc {Y : RealizabilityObject.{u, v} p} (f : X ⟶ Y)
    (hf : R.relation.comp f.relation = f.relation) : R.projection ≫ R.desc f hf = f :=
  Hom.ext hf

instance : Epi R.projection where
  left_cancellation f g h := by
    apply Hom.ext
    have he := congrArg Hom.relation h
    change R.relation.comp f.relation = R.relation.comp g.relation at he
    rwa [f.left, g.left] at he

/-- The hom-set form of the quotient universal property, including uniqueness. -/
def descEquiv (Y : RealizabilityObject.{u, v} p) :
    (R.quotient ⟶ Y) ≃ {f : X ⟶ Y // R.relation.comp f.relation = f.relation} where
  toFun f := ⟨R.projection ≫ f, by
    change R.relation.comp (R.relation.comp f.relation) = R.relation.comp f.relation
    rw [← Realizability.Relation.comp_assoc, R.idempotent]⟩
  invFun f := R.desc f.val f.property
  left_inv f := Hom.ext f.left
  right_inv f := Subtype.ext (R.projection_desc f.val f.property)

/-- Uniformly equivalent congruences present isomorphic quotients. -/
def isoOfRelationEq (S : Congruence X) (h : R.relation = S.relation) :
    R.quotient ≅ S.quotient where
  hom := {
    relation := R.relation
    left := R.idempotent
    right := by change R.relation.comp S.relation = R.relation; rw [← h]; exact R.idempotent
    total := by rw [R.symmetric, R.idempotent]
    single := by rw [R.symmetric, R.idempotent]; exact h.le }
  inv := {
    relation := R.relation
    left := by change S.relation.comp R.relation = R.relation; rw [← h]; exact R.idempotent
    right := R.idempotent
    total := by rw [R.symmetric, R.idempotent]; exact h.symm.le
    single := by rw [R.symmetric, R.idempotent] }
  hom_inv_id := Hom.ext R.idempotent
  inv_hom_id := Hom.ext (R.idempotent.trans h)

end Congruence

end EffectiveTopos.RealizabilityObject
