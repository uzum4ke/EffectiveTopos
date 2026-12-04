module

public import EffectiveTopos.ExactCompletion.AssemblyMaps

/-!
# Assembly spans representing supported computational relations

Every relation invariant under its source and target equalities has a span
of maps from an assembly. The construction retains the relation's realizers.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, v} p}

theorem exists_assembly_span (r : Realizability.Relation p X Y)
    (hl : X.equality.comp r = r) (hr : r.comp Y.equality = r) :
    ∃ (W : Assembly.{u, v} p) (a : Assembly.quotientObject W ⟶ X)
      (b : Assembly.quotientObject W ⟶ Y), a.relation.dagger.comp b.relation = r := by
  classical
  let E := equalityPrograms X
  let F := equalityPrograms Y
  let Q := r.representative
  have hQ : Realizability.Relation.mk Q = r := Realizability.Relation.mk_representative r
  have hL : (Realizability.Relation.mk (p := p) E.predicate).comp
      (Realizability.Relation.mk Q) = Realizability.Relation.mk Q :=
    (congrArg₂ Realizability.Relation.comp E.represents hQ).trans (hl.trans hQ.symm)
  have hR : (Realizability.Relation.mk (p := p) Q).comp
      (Realizability.Relation.mk F.predicate) = Realizability.Relation.mk Q :=
    (congrArg₂ Realizability.Relation.comp hQ F.represents).trans (hr.trans hQ.symm)
  obtain ⟨l, hlf⟩ := (Quotient.eq.mp hL).1
  obtain ⟨li, hli⟩ := (Quotient.eq.mp hL).2
  obtain ⟨t, hrf⟩ := (Quotient.eq.mp hR).1
  obtain ⟨ri, hri⟩ := (Quotient.eq.mp hR).2
  let W : Assembly.{u, v} p := {
    Carrier := {xy : X × Y // ∃ a, Q a xy}
    realizes := fun a w => Q a w.val
    inhabited := fun w => w.property }
  let L := p.compose E.leftCode (p.compose p.first li)
  let R := p.compose F.rightCode (p.compose p.second ri)
  have hLspec : ∀ a (w : W), W.realizes a w →
      ∃ b, b ∈ p.app L a ∧ E.predicate b (w.val.1, w.val.1) := by
    intro a w ha
    obtain ⟨_, hn, x', b, c, rfl, hb, _⟩ := hli a w.val ha
    obtain ⟨d, hd, hdiag⟩ := E.leftSpec b w.val.1 x' hb
    refine ⟨d, ?_, hdiag⟩
    rw [show L = p.compose E.leftCode (p.compose p.first li) from rfl, p.app_compose]
    apply Part.mem_bind _ hd
    rw [p.app_compose]
    exact Part.mem_bind hn (by simp)
  have hRspec : ∀ a (w : W), W.realizes a w →
      ∃ b, b ∈ p.app R a ∧ F.predicate b (w.val.2, w.val.2) := by
    intro a w ha
    obtain ⟨_, hn, y', b, c, rfl, _, hc⟩ := hri a w.val ha
    obtain ⟨d, hd, hdiag⟩ := F.rightSpec c y' w.val.2 hc
    refine ⟨d, ?_, hdiag⟩
    rw [show R = p.compose F.rightCode (p.compose p.second ri) from rfl, p.app_compose]
    apply Part.mem_bind _ hd
    rw [p.app_compose]
    exact Part.mem_bind hn (by simp)
  let a := mapOfSupport E (fun w : W => w.val.1) L hLspec
  let b := mapOfSupport F (fun w : W => w.val.2) R hRspec
  refine ⟨W, a, b, ?_⟩
  have he : a.relation.dagger.comp b.relation = Realizability.Relation.mk Q := by
    rw [show a.relation = Realizability.Relation.mk (supportedGraph E (fun w : W => w.val.1))
      from mapOfSupport_relation E _ L hLspec,
      show b.relation = Realizability.Relation.mk (supportedGraph F (fun w : W => w.val.2))
      from mapOfSupport_relation F _ R hRspec]
    apply Quotient.sound
    constructor
    · let transport := p.fanout
        (p.compose E.symCode (p.compose p.second p.first)) (p.compose p.first p.first)
      refine ⟨p.compose t (p.fanout (p.compose l transport) (p.compose p.second p.second)), ?_⟩
      rintro _ ⟨x, y⟩ ⟨w, _, _, rfl, ⟨a, c, rfl, ha, hc⟩, ⟨b, d, rfl, _, hd⟩⟩
      obtain ⟨c', hc', hcx⟩ := E.symSpec c w.val.1 x hc
      obtain ⟨e, he, hQe⟩ := hlf (p.pair c' a) (x, w.val.2)
        ⟨w.val.1, c', a, rfl, hcx, ha⟩
      obtain ⟨i, hi, hQi⟩ := hrf (p.pair e d) (x, y) ⟨w.val.2, e, d, rfl, hQe, hd⟩
      refine ⟨i, ?_, hQi⟩
      have htransport : p.pair c' a ∈ p.app transport (p.pair (p.pair a c) (p.pair b d)) := by
        simp only [transport, p.app_fanout, p.app_compose, p.first_pair,
          p.second_pair, Part.bind_some]
        exact Part.mem_bind hc' (by simp)
      have he' : e ∈ p.app (p.compose l transport) (p.pair (p.pair a c) (p.pair b d)) := by
        rw [p.app_compose]
        exact Part.mem_bind htransport he
      rw [p.app_compose]
      apply Part.mem_bind _ hi
      rw [p.app_fanout]
      exact Part.mem_bind he' (by simp [p.app_compose])
    · refine ⟨p.fanout (p.fanout p.identity L) (p.fanout p.identity R), ?_⟩
      intro a xy ha
      let w : W := ⟨xy, a, ha⟩
      obtain ⟨c, hc, hE⟩ := hLspec a w ha
      obtain ⟨d, hd, hF⟩ := hRspec a w ha
      refine ⟨p.pair (p.pair a c) (p.pair a d), ?_, w,
        p.pair a c, p.pair a d, rfl, ⟨a, c, rfl, ha, hE⟩, a, d, rfl, ha, hF⟩
      rw [p.app_fanout]
      have hc' : p.pair a c ∈ p.app (p.fanout p.identity L) a := by
        rw [p.app_fanout, p.app_identity, Part.bind_some]
        exact Part.mem_map _ hc
      have hd' : p.pair a d ∈ p.app (p.fanout p.identity R) a := by
        rw [p.app_fanout, p.app_identity, Part.bind_some]
        exact Part.mem_map _ hd
      exact Part.mem_bind hc' (Part.mem_map (p.pair (p.pair a c)) hd')
  exact he.trans hQ

end EffectiveTopos.RealizabilityObject
