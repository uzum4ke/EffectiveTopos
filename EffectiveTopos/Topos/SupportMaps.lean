module

public import EffectiveTopos.Topos.FunctionMaps

/-!
# Equality and reindexing of supported maps
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {U W : Assembly.{u, v} p} {X : RealizabilityObject.{u, v} p}

theorem mapOfSupport_eq_iff (E : EqualityPrograms X) (f g : W → X) (c d : A)
    (hc : ∀ a w, W.realizes a w → ∃ b, b ∈ p.app c a ∧ E.predicate b (f w, f w))
    (hd : ∀ a w, W.realizes a w → ∃ b, b ∈ p.app d a ∧ E.predicate b (g w, g w)) :
    mapOfSupport E f c hc = mapOfSupport E g d hd ↔
      Entails p W.realizes (fun a w => E.predicate a (f w, g w)) := by
  constructor
  · intro h
    have he := congrArg Hom.relation h
    rw [mapOfSupport_relation, mapOfSupport_relation] at he
    obtain ⟨t, ht⟩ := (Quotient.eq.mp he).1
    refine ⟨p.compose E.symCode (p.compose p.second
      (p.compose t (p.fanout p.identity c))), fun a w ha => ?_⟩
    obtain ⟨b, hb, hbE⟩ := hc a w ha
    obtain ⟨_, hn, a', e, rfl, _, heE⟩ := ht (p.pair a b) (w, f w)
      ⟨a, b, rfl, ha, hbE⟩
    obtain ⟨i, hi, hiE⟩ := E.symSpec e (g w) (f w) heE
    refine ⟨i, ?_, hiE⟩
    have hp : p.pair a b ∈ p.app (p.fanout p.identity c) a := by
      rw [p.app_fanout, p.app_identity, Part.bind_some]
      exact Part.mem_map _ hb
    have ht' : p.pair a' e ∈ p.app (p.compose t (p.fanout p.identity c)) a := by
      rw [p.app_compose]; exact Part.mem_bind hp hn
    have he' : e ∈ p.app (p.compose p.second (p.compose t (p.fanout p.identity c))) a := by
      rw [p.app_compose]; exact Part.mem_bind ht' (by simp)
    rw [p.app_compose]
    exact Part.mem_bind he' hi
  · rintro ⟨r, hr⟩
    apply Hom.eq_of_le
    rw [mapOfSupport_relation, mapOfSupport_relation]
    refine ⟨p.fanout p.first (p.compose E.transCode
      (p.fanout (p.compose E.symCode (p.compose r p.first)) p.second)), ?_⟩
    rintro _ ⟨w, x⟩ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨e, he, heE⟩ := hr a w ha
    obtain ⟨i, hi, hiE⟩ := E.symSpec e (f w) (g w) heE
    obtain ⟨j, hj, hjE⟩ := E.transSpec i b (g w) (f w) x hiE hb
    refine ⟨p.pair a j, ?_, a, j, rfl, ha, hjE⟩
    have hi' : i ∈ p.app (p.compose E.symCode (p.compose r p.first)) (p.pair a b) := by
      simp only [p.app_compose, p.first_pair, Part.bind_some]
      exact Part.mem_bind he hi
    have hp : p.pair i b ∈ p.app
        (p.fanout (p.compose E.symCode (p.compose r p.first)) p.second) (p.pair a b) := by
      rw [p.app_fanout]; exact Part.mem_bind hi' (by simp)
    rw [p.app_fanout, p.first_pair, Part.bind_some]
    apply Part.mem_map
    rw [p.app_compose]
    exact Part.mem_bind hp hj

theorem mapOfSupport_precomp (l : U ⟶ W) (E : EqualityPrograms X) (f : W → X) (c d : A)
    (hc : ∀ a w, W.realizes a w → ∃ b, b ∈ p.app c a ∧ E.predicate b (f w, f w))
    (hd : ∀ a w, U.realizes a w → ∃ b, b ∈ p.app d a ∧
      E.predicate b (f (l w), f (l w))) :
    Assembly.quotientMap l ≫ mapOfSupport E f c hc =
      mapOfSupport E (fun w => f (l w)) d hd := by
  apply Hom.ext
  rw [comp_relation, mapOfSupport_relation, mapOfSupport_relation]
  obtain ⟨r, hr⟩ := l.tracked
  apply Quotient.sound
  constructor
  · refine ⟨p.fanout p.first (p.compose p.second p.second), ?_⟩
    rintro _ ⟨w, x⟩ ⟨w', a, _, rfl, ⟨hl, ha⟩, b, c, rfl, _, hc⟩
    refine ⟨p.pair a c, by simp [p.app_fanout, p.app_compose], a, c, rfl, ha, ?_⟩
    exact congrArg (fun z => E.predicate c (f z, x)) hl.symm ▸ hc
  · refine ⟨p.fanout p.first (p.fanout (p.compose r p.first) p.second), ?_⟩
    rintro _ ⟨w, x⟩ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨c, hc, hcW⟩ := hr a w ha
    refine ⟨p.pair a (p.pair c b), ?_, l w, a, p.pair c b, rfl,
      ⟨rfl, ha⟩, c, b, rfl, hcW, hb⟩
    simp only [p.app_fanout, p.app_compose, p.first_pair, p.second_pair, Part.bind_some]
    exact Part.mem_map _ (Part.mem_bind hc (by simp))

end EffectiveTopos.RealizabilityObject
