module

public import EffectiveTopos.Computability.Combinators
public import Mathlib.Order.Quotient

/-!
# Uniform entailment of realizability predicates

Entailment is witnessed by one PCA program, uniformly in the index of the
predicate. In particular, a pointwise choice of programs is insufficient.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability

open Computability

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

/-- A family of sets of realizers. Empty fibers are allowed. -/
abbrev Predicate (I : Type v) := A → I → Prop

/-- Uniform computational entailment between two predicates. -/
def Entails {I : Type v} (P Q : Predicate (A := A) I) : Prop :=
  ∃ r, ∀ a i, P a i → ∃ b, b ∈ p.app r a ∧ Q b i

namespace Entails

variable {p} {I : Type v} {P Q R : Predicate (A := A) I}

theorem refl (P : Predicate (A := A) I) : Entails p P P :=
  ⟨p.identity, fun a i h => ⟨a, by simp, h⟩⟩

theorem of_imp (h : ∀ a i, P a i → Q a i) : Entails p P Q :=
  ⟨p.identity, fun a i ha => ⟨a, by simp, h a i ha⟩⟩

theorem trans (h : Entails p P Q) (k : Entails p Q R) : Entails p P R := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨p.compose s r, fun a i ha => ?_⟩
  obtain ⟨b, hb, hq⟩ := hr a i ha
  obtain ⟨c, hc, hR⟩ := hs b i hq
  exact ⟨c, by rw [p.app_compose]; exact Part.mem_bind hb hc, hR⟩

theorem reindex {J : Type*} (h : Entails p P Q) (f : J → I) :
    Entails p (fun a j => P a (f j)) (fun a j => Q a (f j)) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun a j => hr a (f j)⟩

end Entails

/-- Conjunction is represented by a Church pair of realizers. -/
def meet {I : Type v} (P Q : Predicate (A := A) I) : Predicate (A := A) I :=
  fun r i => ∃ a b, r = p.pair a b ∧ P a i ∧ Q b i

theorem meet_left {I : Type v} (P Q : Predicate (A := A) I) :
    Entails p (meet p P Q) P := by
  refine ⟨p.first, ?_⟩
  rintro _ i ⟨a, b, rfl, ha, _⟩
  exact ⟨a, by simp, ha⟩

theorem meet_right {I : Type v} (P Q : Predicate (A := A) I) :
    Entails p (meet p P Q) Q := by
  refine ⟨p.second, ?_⟩
  rintro _ i ⟨a, b, rfl, _, hb⟩
  exact ⟨b, by simp, hb⟩

theorem meet_intro {I : Type v} {P Q R : Predicate (A := A) I}
    (h : Entails p P Q) (k : Entails p P R) : Entails p P (meet p Q R) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨p.fanout r s, fun a i ha => ?_⟩
  obtain ⟨b, hb, hq⟩ := hr a i ha
  obtain ⟨c, hc, hR⟩ := hs a i ha
  refine ⟨p.pair b c, ?_, b, c, rfl, hq, hR⟩
  rw [p.app_fanout]
  exact Part.mem_bind hb (Part.mem_map _ hc)

/-- Existential quantification retains a realizer and hides an index. -/
def existsPred {I : Type v} {J : Type*} (P : Predicate (A := A) (I × J)) :
    Predicate (A := A) I := fun a i => ∃ j, P a (i, j)

theorem exists_mono {I : Type v} {J : Type*} {P Q : Predicate (A := A) (I × J)}
    (h : Entails p P Q) : Entails p (existsPred P) (existsPred Q) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rintro a i ⟨j, hj⟩
  obtain ⟨b, hb, hq⟩ := hr a (i, j) hj
  exact ⟨b, hb, j, hq⟩

/-- Equality of predicates means mutual uniform entailment. -/
def predicateSetoid (I : Type v) : Setoid (Predicate (A := A) I) where
  r P Q := Entails p P Q ∧ Entails p Q P
  iseqv := ⟨fun P => ⟨Entails.refl P, Entails.refl P⟩,
    fun h => h.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

end EffectiveTopos.Realizability
