module

public import EffectiveTopos.Topos.SupportCover
public import Mathlib.Data.Set.Basic

/-!
# Realizability truth values

Truth values are sets of realizers. Equality is realized by a pair of
programs converting realizers in both directions, rather than by classical
equality or equivalence of their inhabitation propositions.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

def TruthEquality (p : PartialCombinatoryAlgebra A) (r : A) (P Q : Set A) : Prop :=
  ∃ f g, r = p.pair f g ∧
    (∀ a ∈ P, ∃ b, b ∈ p.app f a ∧ b ∈ Q) ∧
    (∀ b ∈ Q, ∃ a, a ∈ p.app g b ∧ a ∈ P)

theorem truthEquality_refl (P : Set A) :
    TruthEquality p (p.pair p.identity p.identity) P P :=
  ⟨p.identity, p.identity, rfl, fun a h => ⟨a, by simp, h⟩, fun a h => ⟨a, by simp, h⟩⟩

def truthSymCode (p : PartialCombinatoryAlgebra A) : A := p.fanout p.second p.first

theorem truthEquality_sym (r : A) (P Q : Set A) (h : TruthEquality p r P Q) :
    ∃ s, s ∈ p.app (truthSymCode p) r ∧ TruthEquality p s Q P := by
  obtain ⟨f, g, rfl, hf, hg⟩ := h
  exact ⟨p.pair g f, by simp [truthSymCode, p.app_fanout], g, f, rfl, hg, hf⟩

def truthTransCode (p : PartialCombinatoryAlgebra A) : A :=
  p.fanout
    (p.compose p.composeCode (p.fanout (p.compose p.first p.second) (p.compose p.first p.first)))
    (p.compose p.composeCode (p.fanout (p.compose p.second p.first) (p.compose p.second p.second)))

theorem truthEquality_trans (r s : A) (P Q R : Set A)
    (h : TruthEquality p r P Q) (k : TruthEquality p s Q R) :
    ∃ t, t ∈ p.app (truthTransCode p) (p.pair r s) ∧ TruthEquality p t P R := by
  obtain ⟨f, g, rfl, hf, hg⟩ := h
  obtain ⟨h, i, rfl, hh, hi⟩ := k
  refine ⟨p.pair (p.compose h f) (p.compose g i), ?_,
    p.compose h f, p.compose g i, rfl, ?_, ?_⟩
  · simp [truthTransCode, p.app_fanout, p.app_compose]
  · intro a ha
    obtain ⟨b, hb, hbQ⟩ := hf a ha
    obtain ⟨c, hc, hcR⟩ := hh b hbQ
    exact ⟨c, by rw [p.app_compose]; exact Part.mem_bind hb hc, hcR⟩
  · intro a ha
    obtain ⟨b, hb, hbQ⟩ := hi a ha
    obtain ⟨c, hc, hcP⟩ := hg b hbQ
    exact ⟨c, by rw [p.app_compose]; exact Part.mem_bind hb hc, hcP⟩

abbrev truthValues (p : PartialCombinatoryAlgebra A) : RealizabilityObject.{u, max u v} p where
  Carrier := ULift.{v} (Set A)
  equality := Realizability.Relation.mk (fun a PQ => TruthEquality p a PQ.1.down PQ.2.down)
  symmetric := by
    apply Quotient.sound
    constructor
    all_goals exact ⟨truthSymCode p, fun a PQ h => truthEquality_sym a _ _ h⟩
  idempotent := by
    apply Realizability.Relation.idempotent_of_symmetric_transitive
    · apply Quotient.sound
      constructor
      all_goals exact ⟨truthSymCode p, fun a PQ h => truthEquality_sym a _ _ h⟩
    · refine ⟨truthTransCode p, ?_⟩
      rintro _ ⟨P, R⟩ ⟨Q, a, b, rfl, ha, hb⟩
      exact truthEquality_trans a b P.down Q.down R.down ha hb

noncomputable def truthPrograms : EqualityPrograms (truthValues.{u, v} p) :=
  EqualityPrograms.ofPredicate (truthValues p)
    (fun a PQ => TruthEquality p a PQ.1.down PQ.2.down) rfl

noncomputable def truthFunction {W : Assembly.{u, max u v} p}
    (f : W → ULift.{v} (Set A)) : Assembly.quotientObject W ⟶ truthValues.{u, v} p :=
  mapOfSupport truthPrograms f (p.kApply (p.pair p.identity p.identity))
    (fun _ w _ => ⟨p.pair p.identity p.identity, by simp, truthEquality_refl (f w).down⟩)

end EffectiveTopos.RealizabilityObject
