module

public import EffectiveTopos.ExactCompletion.Category
public import EffectiveTopos.Realizability.RelationFunctions

/-!
# Maps induced by equality-respecting functions

The underlying function need not be computable on a separate encoding of its
carrier. Its hypothesis is a uniform transformation of equality realizers.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory Realizability.Relation

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : RealizabilityObject.{u, v} p}

theorem function_lower (f : X → Y)
    (hf : X.equality ≤ Y.equality.reindex f f) :
    X.equality.comp (graph f) ≤
      (X.equality.comp (graph f)).comp Y.equality := by
  calc
    X.equality.comp (graph f) =
        (X.equality.comp ((identity X).comp X.equality)).comp (graph f) := by
      rw [identity_comp, X.idempotent]
    _ ≤ (X.equality.comp (((graph f).comp (graph f).dagger).comp
        X.equality)).comp (graph f) :=
      comp_mono (comp_mono le_rfl
        (comp_mono (graph_total f) le_rfl)) le_rfl
    _ = (X.equality.comp (graph f)).comp
        (((graph f).dagger.comp X.equality).comp (graph f)) := by
      simp only [Realizability.Relation.comp_assoc]
    _ ≤ (X.equality.comp (graph f)).comp Y.equality :=
      comp_mono le_rfl (graph_respects f hf)

def Hom.ofFunction (f : X → Y) (hf : X.equality ≤ Y.equality.reindex f f) : X ⟶ Y where
  relation := (X.equality.comp (graph f)).comp Y.equality
  left := by
    simpa only [Realizability.Relation.comp_assoc] using
      congrArg (fun r => (r.comp (graph f)).comp Y.equality) X.idempotent
  right := by
    simpa only [Realizability.Relation.comp_assoc] using
      congrArg (fun r => (X.equality.comp (graph f)).comp r) Y.idempotent
  total := calc
    X.equality = X.equality.comp ((identity X).comp X.equality) := by
      rw [identity_comp, X.idempotent]
    _ ≤ X.equality.comp (((graph f).comp (graph f).dagger).comp
        X.equality) := comp_mono le_rfl
          (comp_mono (graph_total f) le_rfl)
    _ = (X.equality.comp (graph f)).comp
        (X.equality.comp (graph f)).dagger := by
      simp only [dagger_comp, X.symmetric, Realizability.Relation.comp_assoc]
    _ ≤ ((X.equality.comp (graph f)).comp Y.equality).comp
        ((X.equality.comp (graph f)).comp Y.equality).dagger :=
      comp_mono (function_lower f hf) (dagger_mono (function_lower f hf))
  single := calc
    ((X.equality.comp (graph f)).comp Y.equality).dagger.comp
        ((X.equality.comp (graph f)).comp Y.equality) =
      Y.equality.comp (((graph f).dagger.comp (X.equality.comp X.equality)).comp
        ((graph f).comp Y.equality)) := by
      simp only [dagger_comp, X.symmetric, Y.symmetric, Realizability.Relation.comp_assoc]
    _ = Y.equality.comp ((((graph f).dagger.comp X.equality).comp
        (graph f)).comp Y.equality) := by
      rw [X.idempotent]; simp only [Realizability.Relation.comp_assoc]
    _ ≤ Y.equality.comp (Y.equality.comp Y.equality) :=
      comp_mono le_rfl (comp_mono (graph_respects f hf) le_rfl)
    _ = Y.equality := by rw [Y.idempotent, Y.idempotent]

/-- Postcomposition by the ordinary graph is included in postcomposition by the induced map. -/
theorem Hom.comp_graph_le (h : Z ⟶ X) (f : X → Y)
    (hf : X.equality ≤ Y.equality.reindex f f) :
    h.relation.comp (graph f) ≤ (h ≫ Hom.ofFunction f hf).relation := by
  change h.relation.comp (graph f) ≤
    h.relation.comp ((X.equality.comp (graph f)).comp Y.equality)
  calc
    h.relation.comp (graph f) =
        h.relation.comp (X.equality.comp (graph f)) := by
      rw [← Realizability.Relation.comp_assoc, h.right]
    _ ≤ h.relation.comp ((X.equality.comp (graph f)).comp Y.equality) :=
      comp_mono le_rfl (function_lower f hf)

end EffectiveTopos.RealizabilityObject
