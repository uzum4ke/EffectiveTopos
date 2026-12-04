module

public import EffectiveTopos.ExactCompletion.Terminal
public import EffectiveTopos.ExactCompletion.Products
public import EffectiveTopos.ExactCompletion.Equalizers
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Finite limits of quotient presentations
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

instance : HasBinaryProducts (RealizabilityObject.{u, v} p) :=
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts (RealizabilityObject.{u, v} p) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance : HasEqualizers (RealizabilityObject.{u, v} p) := hasEqualizers_of_hasLimit_parallelPair _

/-- All finite limits, with their categorical universal properties. -/
instance : HasFiniteLimits (RealizabilityObject.{u, v} p) :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

end EffectiveTopos.RealizabilityObject
