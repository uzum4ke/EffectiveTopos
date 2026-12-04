module

public import EffectiveTopos.Realizability.RelationProducts

/-!
# Graphs of ordinary functions in the relation calculus
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X X' Y Y' W : Type v}

def reindex (r : Relation p X' Y') (f : X → X') (g : Y → Y') : Relation p X Y :=
  Quotient.liftOn r (fun P => mk (fun a xy => P a (f xy.1, g xy.2))) (by
    intro P Q h
    exact Quotient.sound ⟨h.1.reindex (fun (xy : X × Y) => (f xy.1, g xy.2)),
      h.2.reindex (fun (xy : X × Y) => (f xy.1, g xy.2))⟩)

theorem targetReindex_mono {r s : Relation p X Y} (h : r ≤ s) (f : X' → Y) :
    r.targetReindex f ≤ s.targetReindex f := by
  induction r using Quotient.inductionOn
  induction s using Quotient.inductionOn
  exact h.reindex (fun (xy : X × X') => (xy.1, f xy.2))

theorem fork_mono {f f' : Relation p W X} {g g' : Relation p W Y}
    (hf : f ≤ f') (hg : g ≤ g') : fork f g ≤ fork f' g' :=
  inf_le_inf (targetReindex_mono hf _) (targetReindex_mono hg _)

theorem tensor_fst (r : Relation p X X') (s : Relation p Y Y') :
    tensor r s ≤ reindex r Prod.fst Prod.fst := by
  induction r using Quotient.inductionOn
  induction s using Quotient.inductionOn
  exact meet_left p _ _

theorem tensor_snd (r : Relation p X X') (s : Relation p Y Y') :
    tensor r s ≤ reindex s Prod.snd Prod.snd := by
  induction r using Quotient.inductionOn
  induction s using Quotient.inductionOn
  exact meet_right p _ _

/-- An unrestricted function graph. Supports are supplied by the source and target PERs. -/
def graph (f : X → Y) : Relation p X Y := mk (fun _ xy => f xy.1 = xy.2)

@[simp] theorem graph_id : graph (p := p) (id : X → X) = identity X := rfl

@[simp] theorem reindex_id (r : Relation p X Y) : reindex r id id = r := by
  induction r using Quotient.inductionOn
  rfl

theorem graph_total (f : X → Y) : identity (p := p) X ≤ (graph f).comp (graph f).dagger := by
  refine ⟨p.kApply (p.pair p.k p.k), ?_⟩
  rintro a ⟨x, x'⟩ h
  exact ⟨p.pair p.k p.k, by simp, f x, p.k, p.k, rfl, rfl, congrArg f h.symm⟩

theorem graph_single (f : X → Y) : (graph f).dagger.comp (graph f) ≤ identity (p := p) Y := by
  apply Entails.of_imp
  rintro _ _ ⟨x, a, b, _, h, k⟩
  exact h.symm.trans k

theorem graph_respects {r : Relation p X X} {s : Relation p Y Y} (f : X → Y)
    (h : r ≤ reindex s f f) : ((graph f).dagger.comp r).comp (graph f) ≤ s := by
  induction r using Quotient.inductionOn with | _ P => ?_
  induction s using Quotient.inductionOn with | _ Q => ?_
  obtain ⟨t, ht⟩ := h
  refine ⟨p.compose t (p.compose p.second p.first), ?_⟩
  rintro _ ⟨y, y'⟩ ⟨x', _, c, rfl, ⟨x, a, b, rfl, hx, hb⟩, hx'⟩
  obtain ⟨d, hd, hQ⟩ := ht b (x, x') hb
  change f x = y at hx
  change f x' = y' at hx'
  refine ⟨d, ?_, ?_⟩
  · simpa only [p.app_compose, p.first_pair, p.second_pair, Part.bind_some] using hd
  · exact congrArg (Q d) (show (f x, f x') = (y, y') from Prod.ext hx hx') ▸ hQ

theorem fork_fst_le (f : Relation p W X) (g : Relation p W Y) :
    (fork f g).comp (graph Prod.fst) ≤ f := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  refine ⟨p.compose p.first p.first, ?_⟩
  rintro _ ⟨w, x'⟩ ⟨⟨x, y⟩, _, c, rfl, ⟨a, b, rfl, ha, _⟩, hx⟩
  change x = x' at hx
  subst x'
  exact ⟨a, by simp [p.app_compose], ha⟩

theorem fork_snd_le (f : Relation p W X) (g : Relation p W Y) :
    (fork f g).comp (graph Prod.snd) ≤ g := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  refine ⟨p.compose p.second p.first, ?_⟩
  rintro _ ⟨w, y'⟩ ⟨⟨x, y⟩, _, c, rfl, ⟨a, b, rfl, _, hb⟩, hy⟩
  change y = y' at hy
  subst y'
  exact ⟨b, by simp [p.app_compose], hb⟩

theorem fork_eta (f : Relation p W (X × Y)) :
    f ≤ fork (f.comp (graph Prod.fst)) (f.comp (graph Prod.snd)) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  refine ⟨p.fanout (p.fanout p.identity (p.kApply p.k))
    (p.fanout p.identity (p.kApply p.k)), ?_⟩
  rintro a ⟨w, ⟨x, y⟩⟩ ha
  exact ⟨p.pair (p.pair a p.k) (p.pair a p.k), by simp [p.app_fanout],
    p.pair a p.k, p.pair a p.k, rfl,
    ⟨(x, y), a, p.k, rfl, ha, rfl⟩, (x, y), a, p.k, rfl, ha, rfl⟩

end EffectiveTopos.Realizability.Relation
