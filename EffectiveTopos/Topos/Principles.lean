module

public import EffectiveTopos.Topos.ChurchThesisOperational
public import EffectiveTopos.Topos.MarkovPrinciple
public import EffectiveTopos.Topos.NonBoolean

/-!
# Characteristic logical principles of the effective topos

Church's Thesis is universally closed over the genuine exponential `N^N`.
Markov's Principle is universally closed over the genuine power object `P(N)`,
so its predicate variable ranges over all internal numerical predicates.
Excluded middle fails by the explicit counterexample imported here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

def internalChurchThesis : Subobject (⊤_ NativeExactCompletion.{v}) :=
  forallSubobject (terminal.from ((ihom naturalNumbers.{v}).obj naturalNumbers))
    operationalChurchThesisOnExponential

theorem internal_church_thesis_valid : InternalLogic.Valid internalChurchThesis.{v} := by
  apply (pullback_forall_adj _ _ _).mp
  simpa only [InternalLogic.Valid, Subobject.pullback_top] using
    operational_church_thesis_valid.{v}

/-- Membership with context ordered as `(P,n)` instead of `(n,P)`. -/
def numericalMembership : Subobject (product (powerObject naturalNumbers.{v}) naturalNumbers) :=
  substitute (pairLift (productSnd _ _) (productFst _ _)) (powerMembership naturalNumbers)

def internalMarkovPrinciple : Subobject (⊤_ NativeExactCompletion.{v}) :=
  forallSubobject (terminal.from (powerObject naturalNumbers.{v}))
    (markovFormula numericalMembership)

theorem internal_markov_principle_valid : InternalLogic.Valid internalMarkovPrinciple.{v} := by
  apply (pullback_forall_adj _ _ _).mp
  simpa only [InternalLogic.Valid, Subobject.pullback_top] using
    markov_principle_valid numericalMembership.{v}

end

end EffectiveTopos.RealizabilityObject
