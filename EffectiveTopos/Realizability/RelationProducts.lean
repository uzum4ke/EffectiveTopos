module

public import EffectiveTopos.Realizability.RelationOrder

/-!
# Products and pairing of computational relations
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Computability.PartialCombinatoryAlgebra

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

/-- Transpose a two by two array of Church-pair components. -/
def transposePairs : A :=
  p.fanout (p.fanout (p.compose p.first p.first) (p.compose p.first p.second))
    (p.fanout (p.compose p.second p.first) (p.compose p.second p.second))

@[simp] theorem app_transposePairs (a b c d : A) :
    p.app p.transposePairs (p.pair (p.pair a b) (p.pair c d)) =
      Part.some (p.pair (p.pair a c) (p.pair b d)) := by
  simp [transposePairs, p.app_fanout, p.app_compose]

end EffectiveTopos.Computability.PartialCombinatoryAlgebra

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X X' Y Y' Z Z' W : Type v}

def tensorPred (P : Predicate (A := A) (X × Y)) (Q : Predicate (A := A) (X' × Y')) :
    Predicate (A := A) ((X × X') × (Y × Y')) :=
  fun r xy => ∃ a b, r = p.pair a b ∧ P a (xy.1.1, xy.2.1) ∧ Q b (xy.1.2, xy.2.2)

private theorem tensorPred_mono {P P' : Predicate (A := A) (X × Y)}
    {Q Q' : Predicate (A := A) (X' × Y')}
    (h : Entails p P P') (k : Entails p Q Q') :
    Entails p (tensorPred (p := p) P Q) (tensorPred (p := p) P' Q') := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨p.fanout (p.compose r p.first) (p.compose s p.second), ?_⟩
  rintro _ ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ ⟨a, b, rfl, ha, hb⟩
  obtain ⟨c, hc, hP⟩ := hr a (x, y) ha
  obtain ⟨d, hd, hQ⟩ := hs b (x', y') hb
  refine ⟨p.pair c d, ?_, c, d, rfl, hP, hQ⟩
  simp only [p.app_fanout, p.app_compose, p.first_pair, p.second_pair, Part.bind_some]
  exact Part.mem_bind hc (Part.mem_map _ hd)

def tensor (f : Relation p X Y) (g : Relation p X' Y') : Relation p (X × X') (Y × Y') :=
  Quotient.liftOn₂ f g (fun P Q => mk (tensorPred (p := p) P Q)) (by
    intro P P' Q Q' h k
    exact Quotient.sound ⟨tensorPred_mono h.1 k.1, tensorPred_mono h.2 k.2⟩)

theorem tensor_mono {f f' : Relation p X Y} {g g' : Relation p X' Y'}
    (h : f ≤ f') (k : g ≤ g') : tensor f g ≤ tensor f' g' := by
  induction f using Quotient.inductionOn
  induction f' using Quotient.inductionOn
  induction g using Quotient.inductionOn
  induction g' using Quotient.inductionOn
  exact tensorPred_mono h k

@[simp] theorem dagger_tensor (f : Relation p X Y) (g : Relation p X' Y') :
    (tensor f g).dagger = tensor f.dagger g.dagger := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

theorem tensor_comp (f : Relation p X Y) (g : Relation p X' Y')
    (h : Relation p Y Z) (k : Relation p Y' Z') :
    (tensor f g).comp (tensor h k) = tensor (f.comp h) (g.comp k) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  induction h using Quotient.inductionOn with | _ R => ?_
  induction k using Quotient.inductionOn with | _ S => ?_
  apply Quotient.sound
  constructor
  · refine ⟨p.transposePairs, ?_⟩
    rintro _ ⟨⟨x, x'⟩, ⟨z, z'⟩⟩
      ⟨⟨y, y'⟩, _, _, rfl, ⟨a, b, rfl, ha, hb⟩, ⟨c, d, rfl, hc, hd⟩⟩
    exact ⟨p.pair (p.pair a c) (p.pair b d), by simp,
      p.pair a c, p.pair b d, rfl, ⟨y, a, c, rfl, ha, hc⟩, y', b, d, rfl, hb, hd⟩
  · refine ⟨p.transposePairs, ?_⟩
    rintro _ ⟨⟨x, x'⟩, ⟨z, z'⟩⟩
      ⟨_, _, rfl, ⟨y, a, c, rfl, ha, hc⟩, ⟨y', b, d, rfl, hb, hd⟩⟩
    exact ⟨p.pair (p.pair a b) (p.pair c d), by simp, (y, y'),
      p.pair a b, p.pair c d, rfl, ⟨a, b, rfl, ha, hb⟩, c, d, rfl, hc, hd⟩

/-- Reindex only the target coordinate of a relation. -/
def targetReindex (f : Relation p X Y) (h : Z → Y) : Relation p X Z :=
  Quotient.liftOn f (fun P => mk (fun a xz => P a (xz.1, h xz.2))) (by
    intro P Q e
    exact Quotient.sound ⟨e.1.reindex (fun (xz : X × Z) => (xz.1, h xz.2)),
      e.2.reindex (fun (xz : X × Z) => (xz.1, h xz.2))⟩)

theorem comp_targetReindex (f : Relation p X Y) (g : Relation p Y Z) (h : W → Z) :
    f.comp (targetReindex g h) = targetReindex (f.comp g) h := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- Conjunctive pairing, retaining one proof from each relation. -/
def fork (f : Relation p W X) (g : Relation p W Y) : Relation p W (X × Y) :=
  targetReindex f Prod.fst ⊓ targetReindex g Prod.snd

theorem comp_fork {r : Relation p W W} {f : Relation p W X} {g : Relation p W Y}
    (hs : r.dagger = r) (hf : r.comp f = f) (hg : r.comp g = g) :
    r.comp (fork f g) = fork f g := by
  apply comp_inf_eq hs
  · rw [comp_targetReindex, hf]
  · rw [comp_targetReindex, hg]

theorem fork_comp_tensor (f : Relation p W X) (g : Relation p W Y)
    (h : Relation p X X') (k : Relation p Y Y') :
    (fork f g).comp (tensor h k) = fork (f.comp h) (g.comp k) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  induction h using Quotient.inductionOn with | _ R => ?_
  induction k using Quotient.inductionOn with | _ S => ?_
  apply Quotient.sound
  constructor
  · refine ⟨p.transposePairs, ?_⟩
    rintro _ ⟨w, ⟨x', y'⟩⟩
      ⟨⟨x, y⟩, _, _, rfl, ⟨a, b, rfl, ha, hb⟩, ⟨c, d, rfl, hc, hd⟩⟩
    exact ⟨p.pair (p.pair a c) (p.pair b d), by simp,
      p.pair a c, p.pair b d, rfl, ⟨x, a, c, rfl, ha, hc⟩, y, b, d, rfl, hb, hd⟩
  · refine ⟨p.transposePairs, ?_⟩
    rintro _ ⟨w, ⟨x', y'⟩⟩
      ⟨_, _, rfl, ⟨x, a, c, rfl, ha, hc⟩, ⟨y, b, d, rfl, hb, hd⟩⟩
    exact ⟨p.pair (p.pair a b) (p.pair c d), by simp, (x, y),
      p.pair a b, p.pair c d, rfl, ⟨a, b, rfl, ha, hb⟩, c, d, rfl, hc, hd⟩

theorem fork_total {r : Relation p W W} {f : Relation p W X} {g : Relation p W Y}
    (hf : r ≤ f.comp f.dagger) (hg : r ≤ g.comp g.dagger) :
    r ≤ (fork f g).comp (fork f g).dagger := by
  induction r using Quotient.inductionOn with | _ E => ?_
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  obtain ⟨t, ht⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨p.compose p.transposePairs (p.fanout t s), fun a ww ha => ?_⟩
  obtain ⟨_, hb, x, b, c, rfl, hP, hP'⟩ := ht a ww ha
  obtain ⟨_, hd, y, d, e, rfl, hQ, hQ'⟩ := hs a ww ha
  refine ⟨p.pair (p.pair b d) (p.pair c e), ?_, (x, y),
    p.pair b d, p.pair c e, rfl, ⟨b, d, rfl, hP, hQ⟩, c, e, rfl, hP', hQ'⟩
  rw [p.app_compose]
  exact Part.mem_bind (by rw [p.app_fanout]; exact Part.mem_bind hb (Part.mem_map _ hd))
    (by simp)

theorem fork_single {f : Relation p W X} {g : Relation p W Y}
    {r : Relation p X X} {s : Relation p Y Y}
    (hf : f.dagger.comp f ≤ r) (hg : g.dagger.comp g ≤ s) :
    (fork f g).dagger.comp (fork f g) ≤ tensor r s := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  induction r using Quotient.inductionOn with | _ R => ?_
  induction s using Quotient.inductionOn with | _ S => ?_
  obtain ⟨t, ht⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨p.compose (p.fanout (p.compose t p.first) (p.compose s p.second))
    p.transposePairs, ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    ⟨w, _, _, rfl, ⟨a, b, rfl, ha, hb⟩, ⟨c, d, rfl, hc, hd⟩⟩
  obtain ⟨e, he, hR⟩ := ht (p.pair a c) (x, x') ⟨w, a, c, rfl, ha, hc⟩
  obtain ⟨i, hi, hS⟩ := hs (p.pair b d) (y, y') ⟨w, b, d, rfl, hb, hd⟩
  refine ⟨p.pair e i, ?_, e, i, rfl, hR, hS⟩
  rw [p.app_compose, p.app_transposePairs, Part.bind_some]
  simp only [p.app_fanout, p.app_compose, p.first_pair, p.second_pair, Part.bind_some]
  exact Part.mem_bind he (Part.mem_map _ hi)

theorem fork_kernel (f : Relation p W X) (g : Relation p W Y) :
    (fork f g).comp (fork f g).dagger = f.comp f.dagger ⊓ g.comp g.dagger := by
  apply le_antisymm
  · induction f using Quotient.inductionOn with | _ P => ?_
    induction g using Quotient.inductionOn with | _ Q => ?_
    refine ⟨p.transposePairs, ?_⟩
    rintro _ ⟨w, w'⟩ ⟨⟨x, y⟩, _, _, rfl,
      ⟨a, b, rfl, ha, hb⟩, ⟨c, d, rfl, hc, hd⟩⟩
    exact ⟨p.pair (p.pair a c) (p.pair b d), by simp, p.pair a c, p.pair b d,
      rfl, ⟨x, a, c, rfl, ha, hc⟩, y, b, d, rfl, hb, hd⟩
  · exact fork_total inf_le_left inf_le_right

end EffectiveTopos.Realizability.Relation
