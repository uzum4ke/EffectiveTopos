module

public import EffectiveTopos.Computability.Execution

/-!
# Finishing a transition system with an explicit return

A source machine whose halting convention is absence of a next step can be
connected to a continuation with one explicit return transition. This operation
preserves the complete partial computation, including divergence.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Execution

variable {A B : Type*}

def finishStep (f : A → Option A) (out : A → B) : A ⊕ B → Option (A ⊕ B)
  | .inl a => some (match f a with | none => .inr (out a) | some b => .inl b)
  | .inr _ => none

theorem finish_reaches (f : A → Option A) (out : A → B) {a b : A}
    (h : StateTransition.Reaches f a b) :
    StateTransition.Reaches (finishStep f out) (.inl a) (.inl b) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.tail ?_
    simp only [finishStep, show f _ = some _ from hs]
    rfl

theorem finish_invariant (f : A → Option A) (out : A → B) (a : A) {s : A ⊕ B}
    (h : StateTransition.Reaches (finishStep f out) (.inl a) s) :
    match s with
    | .inl b => StateTransition.Reaches f a b
    | .inr y => ∃ b, StateTransition.Reaches f a b ∧ f b = none ∧ out b = y := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hs ih =>
    cases b with
    | inr y => simp [finishStep] at hs
    | inl b =>
      cases hf : f b with
      | none =>
        have hc : c = .inr (out b) := by simpa [finishStep, hf] using hs.symm
        subst c
        exact ⟨b, ih, hf, rfl⟩
      | some d =>
        have hc : c = .inl d := by simpa [finishStep, hf] using hs.symm
        subst c
        exact ih.tail hf

theorem finish_eval (f : A → Option A) (out : A → B) (a : A) :
    StateTransition.eval (finishStep f out) (.inl a) =
      (StateTransition.eval f a).map (Sum.inr ∘ out) := by
  apply Part.ext
  intro s
  constructor
  · intro h
    obtain ⟨hr, ht⟩ := StateTransition.mem_eval.mp h
    cases s with
    | inl b => simp [finishStep] at ht
    | inr y =>
      obtain ⟨b, hb, hhalt, hout⟩ := finish_invariant f out a hr
      exact (Part.mem_map_iff _).mpr ⟨b, StateTransition.mem_eval.mpr ⟨hb, hhalt⟩,
        by simp [Function.comp_def, hout]⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨hr, ht⟩ := StateTransition.mem_eval.mp hb
    apply StateTransition.mem_eval.mpr
    refine ⟨(finish_reaches f out hr).tail ?_, rfl⟩
    simp [finishStep, ht, Function.comp_def]

end EffectiveTopos.Computability.Execution
