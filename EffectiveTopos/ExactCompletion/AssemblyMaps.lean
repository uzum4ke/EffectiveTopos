module

public import EffectiveTopos.ExactCompletion.EqualityPrograms
public import EffectiveTopos.ExactCompletion.Functions

/-!
# Uniformly supported maps from assemblies
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {W : Assembly.{u, v} p} {X : RealizabilityObject.{u, v} p}

theorem support_respects (E : EqualityPrograms X) (f : W → X) (c : A)
    (hc : ∀ a w, W.realizes a w →
      ∃ b, b ∈ p.app c a ∧ E.predicate b (f w, f w)) :
    (Assembly.diagonal W) ≤ X.equality.reindex f f := by
  rw [← E.represents]
  refine ⟨c, ?_⟩
  rintro a ⟨w, w'⟩ ⟨hww, ha⟩
  change w = w' at hww
  obtain ⟨b, hb, hbb⟩ := hc a w ha
  refine ⟨b, hb, ?_⟩
  change E.predicate b (f w, f w')
  exact congrArg (fun x => E.predicate b (f w, x)) (congrArg f hww) ▸ hbb

def mapOfSupport (E : EqualityPrograms X) (f : W → X) (c : A)
    (hc : ∀ a w, W.realizes a w →
      ∃ b, b ∈ p.app c a ∧ E.predicate b (f w, f w)) : Assembly.quotientObject W ⟶ X :=
  Hom.ofFunction f (support_respects E f c hc)

def supportedGraph (E : EqualityPrograms X) (f : W → X) : Predicate (A := A) (W × X) :=
  fun n wx => ∃ a b, n = p.pair a b ∧ W.realizes a wx.1 ∧ E.predicate b (f wx.1, wx.2)

theorem mapOfSupport_relation (E : EqualityPrograms X) (f : W → X) (c : A)
    (hc : ∀ a w, W.realizes a w →
      ∃ b, b ∈ p.app c a ∧ E.predicate b (f w, f w)) :
    (mapOfSupport E f c hc).relation = Realizability.Relation.mk (supportedGraph E f) := by
  change ((Assembly.diagonal W).comp (Realizability.Relation.graph f)).comp X.equality = _
  rw [← E.represents]
  apply Quotient.sound
  constructor
  · refine ⟨p.fanout (p.compose p.first p.first) p.second, ?_⟩
    rintro _ ⟨w, x⟩ ⟨y, _, b, rfl, ⟨w', a, k, rfl, ⟨hww, ha⟩, hfy⟩, hb⟩
    have hy : f w = y := (congrArg f hww).trans hfy
    refine ⟨p.pair a b, by simp [p.app_fanout, p.app_compose], a, b, rfl, ha, ?_⟩
    exact congrArg (fun y => E.predicate b (y, x)) hy.symm ▸ hb
  · refine ⟨p.fanout (p.fanout p.first (p.kApply p.k)) p.second, ?_⟩
    rintro _ ⟨w, x⟩ ⟨a, b, rfl, ha, hb⟩
    exact ⟨p.pair (p.pair a p.k) b, by simp [p.app_fanout], f w, p.pair a p.k, b,
      rfl, ⟨w, a, p.k, rfl, ⟨rfl, ha⟩, rfl⟩, hb⟩

end EffectiveTopos.RealizabilityObject
