module

public import EffectiveTopos.ExactCompletion.Functions
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

/-!
# Binary products of quotient presentations
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

abbrev product (X Y : RealizabilityObject.{u, v} p) : RealizabilityObject.{u, v} p where
  Carrier := X × Y
  equality := Realizability.Relation.tensor X.equality Y.equality
  symmetric := by rw [Realizability.Relation.dagger_tensor, X.symmetric, Y.symmetric]
  idempotent := by rw [Realizability.Relation.tensor_comp, X.idempotent, Y.idempotent]

def productFst (X Y : RealizabilityObject.{u, v} p) : product X Y ⟶ X :=
  Hom.ofFunction Prod.fst (Realizability.Relation.tensor_fst X.equality Y.equality)

def productSnd (X Y : RealizabilityObject.{u, v} p) : product X Y ⟶ Y :=
  Hom.ofFunction Prod.snd (Realizability.Relation.tensor_snd X.equality Y.equality)

def pairLift {X Y Z : RealizabilityObject.{u, v} p} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ product X Y where
  relation := Realizability.Relation.fork f.relation g.relation
  left := Realizability.Relation.comp_fork Z.symmetric f.left g.left
  right := by rw [Realizability.Relation.fork_comp_tensor, f.right, g.right]
  total := Realizability.Relation.fork_total f.total g.total
  single := Realizability.Relation.fork_single f.single g.single

@[simp] theorem pairLift_fst {X Y Z : RealizabilityObject.{u, v} p}
    (f : Z ⟶ X) (g : Z ⟶ Y) : pairLift f g ≫ productFst X Y = f := by
  apply Hom.eq_of_le
  change (Realizability.Relation.fork f.relation g.relation).comp
    (((product X Y).equality.comp (Realizability.Relation.graph Prod.fst)).comp X.equality) ≤
      f.relation
  calc
    _ = (((pairLift f g).relation.comp (product X Y).equality).comp
        (Realizability.Relation.graph Prod.fst)).comp X.equality := by
      simp only [Realizability.Relation.comp_assoc]; rfl
    _ = ((pairLift f g).relation.comp (Realizability.Relation.graph Prod.fst)).comp
        X.equality := by rw [(pairLift f g).right]
    _ ≤ f.relation.comp X.equality :=
      Realizability.Relation.comp_mono (Realizability.Relation.fork_fst_le _ _) le_rfl
    _ = f.relation := f.right

@[simp] theorem pairLift_snd {X Y Z : RealizabilityObject.{u, v} p}
    (f : Z ⟶ X) (g : Z ⟶ Y) : pairLift f g ≫ productSnd X Y = g := by
  apply Hom.eq_of_le
  change (Realizability.Relation.fork f.relation g.relation).comp
    (((product X Y).equality.comp (Realizability.Relation.graph Prod.snd)).comp Y.equality) ≤
      g.relation
  calc
    _ = (((pairLift f g).relation.comp (product X Y).equality).comp
        (Realizability.Relation.graph Prod.snd)).comp Y.equality := by
      simp only [Realizability.Relation.comp_assoc]; rfl
    _ = ((pairLift f g).relation.comp (Realizability.Relation.graph Prod.snd)).comp
        Y.equality := by rw [(pairLift f g).right]
    _ ≤ g.relation.comp Y.equality :=
      Realizability.Relation.comp_mono (Realizability.Relation.fork_snd_le _ _) le_rfl
    _ = g.relation := g.right

def productIsLimit (X Y : RealizabilityObject.{u, v} p) :
    IsLimit (BinaryFan.mk (productFst X Y) (productSnd X Y)) :=
  BinaryFan.IsLimit.mk _ pairLift pairLift_fst pairLift_snd (fun f g h h₁ h₂ => by
    apply Hom.eq_of_le
    apply le_trans (Realizability.Relation.fork_eta h.relation)
    apply Realizability.Relation.fork_mono
    · exact le_of_le_of_eq (h.comp_graph_le Prod.fst
        (Realizability.Relation.tensor_fst X.equality Y.equality))
        (congrArg Hom.relation h₁)
    · exact le_of_le_of_eq (h.comp_graph_le Prod.snd
        (Realizability.Relation.tensor_snd X.equality Y.equality))
        (congrArg Hom.relation h₂))

instance (X Y : RealizabilityObject.{u, v} p) : HasBinaryProduct X Y :=
  HasLimit.mk ⟨_, productIsLimit X Y⟩

end EffectiveTopos.RealizabilityObject
