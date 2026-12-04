module

public import EffectiveTopos.Topos.FunctionRelation
public import EffectiveTopos.Assemblies.Exponentials

/-!
# Pointwise equality in presentation quotients

Equality of quotient-valued assembly maps is equivalent to one uniform
program producing witnesses of the quotient relation at their values.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject.EqualityPrograms

open Computability Realizability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable def ofPredicate (X : RealizabilityObject.{u, v} p)
    (P : Predicate (A := A) (X × X)) (hP : Realizability.Relation.mk P = X.equality) :
    EqualityPrograms X := by
  let hs : Entails p P (fun a xy => P a (xy.2, xy.1)) := (Quotient.eq.mp (show
      Realizability.Relation.mk P = Realizability.Relation.mk (fun a xy => P a (xy.2, xy.1)) by
        change Realizability.Relation.mk P = (Realizability.Relation.mk P).dagger
        rw [hP, X.symmetric])).1
  let ht : Entails p (Realizability.Relation.compPred (p := p) P P) P :=
    (Quotient.eq.mp (show (Realizability.Relation.mk P).comp (Realizability.Relation.mk P) =
        Realizability.Relation.mk P by rw [hP, X.idempotent])).1
  exact {
    predicate := P
    represents := hP
    symCode := Classical.choose hs
    symSpec := fun a x y ha => Classical.choose_spec hs a (x, y) ha
    transCode := Classical.choose ht
    transSpec := fun a b x y z ha hb =>
      Classical.choose_spec ht (p.pair a b) (x, z) ⟨y, a, b, rfl, ha, hb⟩ }

end EffectiveTopos.RealizabilityObject.EqualityPrograms

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {Y W : Assembly.{u, v} p}

noncomputable def programs (S : InternalEquivalence Y) :
    RealizabilityObject.EqualityPrograms S.quotient :=
  RealizabilityObject.EqualityPrograms.ofPredicate S.quotient S.predicate rfl

theorem map_relation (S : InternalEquivalence Y) (f : W ⟶ Y) :
    (quotientMap f ≫ S.projection).relation = Realizability.Relation.mk
      (fun n wy => ∃ a b, n = p.pair a b ∧ W.realizes a wy.1 ∧
        S.predicate b (f wy.1, wy.2)) := by
  apply Quotient.sound
  constructor
  · apply Entails.of_imp
    rintro n ⟨w, y⟩ ⟨x, a, b, hn, ⟨hx, ha⟩, hb⟩
    exact ⟨a, b, hn, ha, hx ▸ hb⟩
  · apply Entails.of_imp
    rintro n ⟨w, y⟩ ⟨a, b, hn, ha, hb⟩
    exact ⟨f w, a, b, hn, ⟨rfl, ha⟩, hb⟩

theorem map_eq_iff (S : InternalEquivalence Y) (f g : W ⟶ Y) :
    quotientMap f ≫ S.projection = quotientMap g ≫ S.projection ↔
      Entails p W.realizes (fun a w => S.predicate a (f w, g w)) := by
  classical
  let E := S.programs
  constructor
  · intro h
    have he := congrArg RealizabilityObject.Hom.relation h
    rw [S.map_relation f, S.map_relation g] at he
    obtain ⟨t, ht⟩ := (Quotient.eq.mp he).1
    obtain ⟨c, hc⟩ := (f ≫ S.laws.r).tracked
    refine ⟨p.compose E.symCode (p.compose p.second
      (p.compose t (p.fanout p.identity c))), fun a w ha => ?_⟩
    obtain ⟨b, hb, hbR⟩ := hc a w ha
    have hbr : S.predicate b (f w, f w) :=
      ⟨S.laws.r (f w), hbR, congrArg (fun k => k (f w)) S.laws.reflexivity₁,
        congrArg (fun k => k (f w)) S.laws.reflexivity₂⟩
    obtain ⟨_, hd, a', d, rfl, _, hdS⟩ := ht (p.pair a b) (w, f w)
      ⟨a, b, rfl, ha, hbr⟩
    obtain ⟨e, he, heS⟩ := E.symSpec d (g w) (f w) hdS
    refine ⟨e, ?_, heS⟩
    rw [p.app_compose]
    have hp : p.pair a b ∈ p.app (p.fanout p.identity c) a := by
      rw [p.app_fanout, p.app_identity, Part.bind_some]
      exact Part.mem_map _ hb
    have ht' : p.pair a' d ∈ p.app (p.compose t (p.fanout p.identity c)) a := by
      rw [p.app_compose]
      exact Part.mem_bind hp hd
    have hd' : d ∈ p.app (p.compose p.second
        (p.compose t (p.fanout p.identity c))) a := by
      rw [p.app_compose]
      exact Part.mem_bind ht' (by simp)
    exact Part.mem_bind hd' he
  · rintro ⟨r, hr⟩
    apply RealizabilityObject.Hom.eq_of_le
    rw [S.map_relation f, S.map_relation g]
    refine ⟨p.fanout p.first (p.compose E.transCode
      (p.fanout (p.compose E.symCode (p.compose r p.first)) p.second)), ?_⟩
    rintro _ ⟨w, y⟩ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨c, hc, hcS⟩ := hr a w ha
    obtain ⟨d, hd, hdS⟩ := E.symSpec c (f w) (g w) hcS
    obtain ⟨e, he, heS⟩ := E.transSpec d b (g w) (f w) y hdS hb
    refine ⟨p.pair a e, ?_, a, e, rfl, ha, heS⟩
    rw [p.app_fanout, p.first_pair, Part.bind_some]
    apply Part.mem_map
    rw [p.app_compose]
    have hd' : d ∈ p.app (p.compose E.symCode (p.compose r p.first)) (p.pair a b) := by
      simp only [p.app_compose, p.first_pair, Part.bind_some]
      exact Part.mem_bind hc hd
    have hp : p.pair d b ∈ p.app
        (p.fanout (p.compose E.symCode (p.compose r p.first)) p.second) (p.pair a b) := by
      rw [p.app_fanout]
      exact Part.mem_bind hd' (by simp)
    exact Part.mem_bind hp he

end EffectiveTopos.Assembly.InternalEquivalence
