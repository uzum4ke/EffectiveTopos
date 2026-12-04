module

public import EffectiveTopos.Topos

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Characteristic-principle integration checks

These examples check the closed formulas, the schema with arbitrary quotient
parameters, its decidable specialization, and the excluded-middle counterexample.
-/

@[expose] public section

universe v

namespace EffectiveTopos.PrinciplesExamples

open CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

example : InternalLogic.Valid internalChurchThesis.{v} := internal_church_thesis_valid

example : InternalLogic.Valid internalMarkovPrinciple.{v} := internal_markov_principle_valid

example : ¬ InternalLogic.Valid
    (excludedMiddleCounterexample.{v} ⊔ excludedMiddleCounterexampleᶜ) := excluded_middle_fails

example : contextDenote churchApplication.{v} =
    (Subobject.«exists» (Assembly.quotientMap
      (Assembly.fst churchApplicationContext Assembly.naturalNumbers))).obj
        (contextDenote churchTrace) := by
  rw [churchApplication_trace]
  exact contextDenote_exists _ churchTrace

example {X : NativeEffectiveTopos.{v}} (P : Subobject (product X naturalNumbers.{v})) :
    InternalLogic.Valid (markovFormula P) := markov_principle_valid P

example {X : NativeEffectiveTopos.{v}} (P : Subobject (product X naturalNumbers.{v}))
    (h : ⊤ ≤ forallSubobject (productFst X naturalNumbers) (P ⊔ Pᶜ)) :
    ((Subobject.«exists» (productFst X naturalNumbers)).obj P)ᶜᶜ ≤
      (Subobject.«exists» (productFst X naturalNumbers)).obj P := by
  have ht := top_le_iff.mp h
  simpa only [ht, top_inf_eq] using markov_principle P

end

end EffectiveTopos.PrinciplesExamples
