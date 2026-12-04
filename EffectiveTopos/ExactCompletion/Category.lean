module

public import EffectiveTopos.Realizability.Relations
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Quotient presentations and functional realizability relations

Objects are symmetric idempotent realizability relations (partial equivalence
relations). A morphism is a saturated, total, single-valued relation, where all
inequalities are uniform computational entailments. This is the relational
presentation of the completion, with no choice of representatives in its arrows.
-/

@[expose] public section

universe u v

namespace EffectiveTopos

open Computability Realizability

/-- A set with a realizability-valued partial equivalence relation. -/
structure RealizabilityObject {A : Type u} (p : PartialCombinatoryAlgebra A) where
  Carrier : Type v
  equality : Relation p Carrier Carrier
  symmetric : equality.dagger = equality
  idempotent : equality.comp equality = equality

namespace RealizabilityObject

open CategoryTheory Relation

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

instance : CoeSort (RealizabilityObject.{u, v} p) (Type v) := ⟨Carrier⟩

/-- Functional relations between quotient presentations. -/
@[ext]
structure Hom (X Y : RealizabilityObject.{u, v} p) where
  relation : Relation p X Y
  left : X.equality.comp relation = relation
  right : relation.comp Y.equality = relation
  total : X.equality ≤ relation.comp relation.dagger
  single : relation.dagger.comp relation ≤ Y.equality

def Hom.id (X : RealizabilityObject.{u, v} p) : Hom X X where
  relation := X.equality
  left := X.idempotent
  right := X.idempotent
  total := by rw [X.symmetric, X.idempotent]
  single := by rw [X.symmetric, X.idempotent]

def Hom.comp {X Y Z : RealizabilityObject.{u, v} p} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  relation := f.relation.comp g.relation
  left := by rw [← Realizability.Relation.comp_assoc, f.left]
  right := by rw [Realizability.Relation.comp_assoc, g.right]
  total := calc
    X.equality ≤ f.relation.comp f.relation.dagger := f.total
    _ = (f.relation.comp Y.equality).comp f.relation.dagger := by rw [f.right]
    _ ≤ (f.relation.comp (g.relation.comp g.relation.dagger)).comp f.relation.dagger :=
      comp_mono (comp_mono le_rfl g.total) le_rfl
    _ = (f.relation.comp g.relation).comp (f.relation.comp g.relation).dagger := by
      simp only [dagger_comp, Realizability.Relation.comp_assoc]
  single := calc
    (f.relation.comp g.relation).dagger.comp (f.relation.comp g.relation) =
        g.relation.dagger.comp ((f.relation.dagger.comp f.relation).comp g.relation) := by
      simp only [dagger_comp, Realizability.Relation.comp_assoc]
    _ ≤ g.relation.dagger.comp (Y.equality.comp g.relation) :=
      comp_mono le_rfl (comp_mono f.single le_rfl)
    _ = g.relation.dagger.comp g.relation := by rw [g.left]
    _ ≤ Z.equality := g.single

instance : Category (RealizabilityObject.{u, v} p) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext f.left
  comp_id f := Hom.ext f.right
  assoc f g h := Hom.ext (Realizability.Relation.comp_assoc f.relation g.relation h.relation)

@[simp] theorem id_relation (X : RealizabilityObject.{u, v} p) :
    Hom.relation (𝟙 X) = X.equality := rfl

@[simp] theorem comp_relation {X Y Z : RealizabilityObject.{u, v} p}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).relation = f.relation.comp g.relation := rfl

/-- Uniform inclusion between two functional relations implies equality. -/
theorem Hom.eq_of_le {X Y : RealizabilityObject.{u, v} p} {f g : X ⟶ Y}
    (h : f.relation ≤ g.relation) : f = g := by
  apply Hom.ext
  apply le_antisymm h
  calc
    g.relation = X.equality.comp g.relation := g.left.symm
    _ ≤ (f.relation.comp f.relation.dagger).comp g.relation := comp_mono f.total le_rfl
    _ = f.relation.comp (f.relation.dagger.comp g.relation) :=
      Realizability.Relation.comp_assoc _ _ _
    _ ≤ f.relation.comp (g.relation.dagger.comp g.relation) :=
      comp_mono le_rfl (comp_mono (dagger_mono h) le_rfl)
    _ ≤ f.relation.comp Y.equality := comp_mono le_rfl g.single
    _ = f.relation := f.right

/-- A functional relation with trivial kernel is categorically monic. -/
theorem mono_of_relational_kernel {X Y : RealizabilityObject.{u, v} p} (f : X ⟶ Y)
    (hf : f.relation.comp f.relation.dagger = X.equality) : Mono f where
  right_cancellation a b h := by
    have he := congrArg (fun r => r.comp f.relation.dagger) (congrArg Hom.relation h)
    change (a.relation.comp f.relation).comp f.relation.dagger =
      (b.relation.comp f.relation).comp f.relation.dagger at he
    simp only [Realizability.Relation.comp_assoc, hf, a.right, b.right] at he
    exact Hom.ext he

end RealizabilityObject

end EffectiveTopos
