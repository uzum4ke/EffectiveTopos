module

public import EffectiveTopos.ExactCompletion.Universal
public import EffectiveTopos.Assemblies

/-!
# The exact/regular completion of assemblies

This module exports the exact category of realizability-valued partial
equivalence relations, its fully faithful regular assembly embedding, and
the exact/regular completion universal property. Every regular functor from
assemblies into an arbitrary exact category extends regularly, uniquely up
to a unique compatible natural isomorphism. Restriction is a bijection on
natural transformations.
-/

@[expose] public section

universe v

namespace EffectiveTopos

/-- Quotient presentations with realizers from the original finite-table machines. -/
abbrev NativeExactCompletion :=
  RealizabilityObject.{0, v} Computability.TuringMachine.nativeAlgebra

/-- Quotient presentations with realizers from the reference partial-recursive numbering. -/
abbrev ReferenceExactCompletion :=
  RealizabilityObject.{0, v} Computability.Kleene.algebra

/-- Backwards-compatible name for native quotient presentations. -/
abbrev NativeQuotientPresentation := NativeExactCompletion.{v}

/-- Backwards-compatible name for reference quotient presentations. -/
abbrev ReferenceQuotientPresentation := ReferenceExactCompletion.{v}

end EffectiveTopos
