module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Natural numbers objects

The definition is the usual initiality property for an object with a zero
map from a terminal object and a successor endomorphism.
-/

@[expose] public section

universe u v

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

structure IsNaturalNumbersObject {C : Type u} [Category.{v} C] {one N : C}
    (terminal : IsTerminal one) (zero : one ⟶ N) (succ : N ⟶ N) : Prop where
  recursion (X : C) (z : one ⟶ X) (s : X ⟶ X) :
    ∃! f : N ⟶ X, zero ≫ f = z ∧ succ ≫ f = f ≫ s

namespace IsNaturalNumbersObject

variable {C : Type u} [Category.{v} C] {one N : C}
variable {terminal : IsTerminal one} {zero : one ⟶ N} {succ : N ⟶ N}

noncomputable def lift (h : IsNaturalNumbersObject terminal zero succ)
    (X : C) (z : one ⟶ X) (s : X ⟶ X) : N ⟶ X := Classical.choose (h.recursion X z s)

@[simp] theorem zero_rec (h : IsNaturalNumbersObject terminal zero succ)
    (X : C) (z : one ⟶ X) (s : X ⟶ X) : zero ≫ h.lift X z s = z :=
  (Classical.choose_spec (h.recursion X z s)).1.1

@[simp] theorem succ_rec (h : IsNaturalNumbersObject terminal zero succ)
    (X : C) (z : one ⟶ X) (s : X ⟶ X) : succ ≫ h.lift X z s = h.lift X z s ≫ s :=
  (Classical.choose_spec (h.recursion X z s)).1.2

theorem unique (h : IsNaturalNumbersObject terminal zero succ)
    (X : C) (z : one ⟶ X) (s : X ⟶ X) (f : N ⟶ X)
    (hz : zero ≫ f = z) (hs : succ ≫ f = f ≫ s) : f = h.lift X z s :=
  (Classical.choose_spec (h.recursion X z s)).2 f ⟨hz, hs⟩

end IsNaturalNumbersObject

structure NaturalNumbersObject (C : Type u) [Category.{v} C] where
  one : C
  isTerminal : IsTerminal one
  N : C
  zero : one ⟶ N
  succ : N ⟶ N
  isNaturalNumbersObject : IsNaturalNumbersObject isTerminal zero succ

class HasNaturalNumbersObject (C : Type u) [Category.{v} C] : Prop where
  exists_naturalNumbersObject : Nonempty (NaturalNumbersObject C)

end EffectiveTopos
