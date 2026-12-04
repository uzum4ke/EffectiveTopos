module

public import EffectiveTopos.Realizability.PredicateLogic
public import EffectiveTopos.Assemblies.Basic
public import Mathlib.Order.LatticeIntervals

/-!
# Predicates in realized assembly contexts

A predicate in context `X` entails the realization predicate of `X`. Thus it
retains enough information to supply an input realizer. Substitution and both
quantifiers are the relative operations in these principal ideals, rather
than the operations for an unrealized constant set of indices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Realizability

open Computability CategoryTheory
open LogicalPredicates

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : Assembly.{u, v} p}

def contextSupport (X : Assembly.{u, v} p) : LogicalPredicates p X := mk X.realizes

abbrev AssemblyPredicates (X : Assembly.{u, v} p) : Type (max u v) :=
  {P : LogicalPredicates p X // P ≤ contextSupport X}

instance (X : Assembly.{u, v} p) : HeytingAlgebra (AssemblyPredicates X) :=
  letI : DistribLattice (AssemblyPredicates X) :=
    inferInstanceAs (DistribLattice (Set.Iic (contextSupport X)))
  letI : BoundedOrder (AssemblyPredicates X) :=
    inferInstanceAs (BoundedOrder (Set.Iic (contextSupport X)))
  HeytingAlgebra.ofHImp (α := AssemblyPredicates X)
    (fun P Q => ⟨contextSupport X ⊓ (P.val ⇨ Q.val), inf_le_left⟩)
    (fun P Q R => by
      change P.val ≤ contextSupport X ⊓ (Q.val ⇨ R.val) ↔ P.val ⊓ Q.val ≤ R.val
      rw [le_inf_iff, le_himp_iff]
      exact and_iff_right P.property)

theorem support_substitute (f : X ⟶ Y) :
    contextSupport X ≤ subst f (contextSupport Y) := f.tracked

def contextSubst (f : X ⟶ Y) : AssemblyPredicates Y →o AssemblyPredicates X where
  toFun P := ⟨contextSupport X ⊓ subst f P.val, by exact inf_le_left⟩
  monotone' _ _ h := inf_le_inf_left _ ((subst f).monotone h)

def contextExists (f : X ⟶ Y) : AssemblyPredicates X →o AssemblyPredicates Y where
  toFun P := ⟨existsQ f P.val,
    (exists_subst_adj f P.val (contextSupport Y)).mpr
      (P.property.trans (support_substitute f))⟩
  monotone' _ _ h := (existsQ f).monotone h

def contextForall (f : X ⟶ Y) : AssemblyPredicates X →o AssemblyPredicates Y where
  toFun P := ⟨contextSupport Y ⊓ forallQ f (contextSupport X ⇨ P.val), by exact inf_le_left⟩
  monotone' _ _ h := inf_le_inf_left _
    ((forallQ f).monotone (himp_le_himp_left h))

theorem context_exists_adj (f : X ⟶ Y) :
    GaloisConnection (contextExists f) (contextSubst f) := by
  intro P Q
  change existsQ f P.val ≤ Q.val ↔ P.val ≤ contextSupport X ⊓ subst f Q.val
  rw [exists_subst_adj f, le_inf_iff]
  exact ⟨fun h => ⟨P.property, h⟩, fun h => h.2⟩

theorem context_forall_adj (f : X ⟶ Y) :
    GaloisConnection (contextSubst f) (contextForall f) := by
  intro Q P
  change contextSupport X ⊓ subst f Q.val ≤ P.val ↔
    Q.val ≤ contextSupport Y ⊓ forallQ f (contextSupport X ⇨ P.val)
  rw [le_inf_iff, ← subst_forall_adj f, le_himp_iff, inf_comm]
  exact ⟨fun h => ⟨Q.property, h⟩, fun h => h.2⟩

@[simp] theorem contextSubst_id (P : AssemblyPredicates X) : contextSubst (𝟙 X) P = P := by
  apply Subtype.ext
  change contextSupport X ⊓ subst id P.val = P.val
  rw [subst_id, inf_eq_right.mpr P.property]

theorem contextSubst_comp (f : X ⟶ Y) (g : Y ⟶ Z) (P : AssemblyPredicates Z) :
    contextSubst f (contextSubst g P) = contextSubst (f ≫ g) P := by
  apply Subtype.ext
  change contextSupport X ⊓ subst f (contextSupport Y ⊓ subst g P.val) = _
  rw [subst_inf, ← inf_assoc, inf_eq_left.mpr (support_substitute f), subst_comp]
  rfl

end EffectiveTopos.Realizability
