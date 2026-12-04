module

public import EffectiveTopos.Realizability.AssemblyPredicates

/-!
# Double negation in realized contexts

Double-negated validity means that each fiber is inhabited. This is proved
with uniform programs: no pointwise choice of a realizer is promoted to a
tracker. Classical reasoning is used only for the ambient nonemptiness test.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Realizability

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem doubleNegation_nonempty {I : Type v} (E P : Predicate (A := A) I)
    {r : A} {x : I}
    (h : meet p E (impPred p (meet p E (impPred p P botPred)) botPred) r x) :
    ∃ b, P b x := by
  classical
  obtain ⟨a, d, _, ha, hd⟩ := h
  by_contra hn
  have hneg : impPred p P botPred p.k x := fun b hb => False.elim (hn ⟨b, hb⟩)
  obtain ⟨_, _, hbot⟩ := hd (p.pair a p.k) ⟨a, p.k, rfl, ha, hneg⟩
  exact hbot

theorem context_doubleNegation_valid_iff (X : Assembly.{u, v} p)
    (P : Predicate (A := A) X)
    (hP : (LogicalPredicates.mk P : LogicalPredicates p X) ≤ contextSupport X) :
    (⊤ : AssemblyPredicates X) ≤ (⟨LogicalPredicates.mk P, hP⟩ : AssemblyPredicates X)ᶜᶜ ↔
      ∀ x, ∃ b, P b x := by
  change Entails p X.realizes
    (meet p X.realizes
      (impPred p (meet p X.realizes (impPred p P botPred)) botPred)) ↔ _
  constructor
  · rintro ⟨r, hr⟩ x
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨b, _, hb⟩ := hr a x ha
    exact doubleNegation_nonempty X.realizes P hb
  · intro h
    refine ⟨p.fanout p.identity (p.kApply p.k), fun a x ha => ?_⟩
    refine ⟨p.pair a p.k, by simp [p.app_fanout], a, p.k, rfl, ha, ?_⟩
    rintro _ ⟨b, d, _, _, hd⟩
    obtain ⟨c, hc⟩ := h x
    obtain ⟨_, _, hbot⟩ := hd c hc
    exact hbot.elim

end EffectiveTopos.Realizability
