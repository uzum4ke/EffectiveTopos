module

public import EffectiveTopos.Realizability.Predicates

/-!
# Realizability relations

Relations are predicates modulo mutual uniform entailment. Composition retains
both computational witnesses in a Church pair. Equality therefore records
uniform computational equivalence, not just equality of inhabited fibers.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability

open Computability

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

/-- A realizability relation, up to uniform equivalence of its witnesses. -/
def Relation (X Y : Type v) := Quotient (predicateSetoid p (X × Y))

namespace Relation

variable {p} {X Y Z W : Type v}

def mk (P : Predicate (A := A) (X × Y)) : Relation p X Y := Quotient.mk _ P

instance : LE (Relation p X Y) where
  le f g := Quotient.liftOn₂ f g (Entails p) (by
    intro P P' Q Q' h k
    apply propext
    exact ⟨fun t => h.2.trans (t.trans k.1), fun t => h.1.trans (t.trans k.2)⟩)

@[simp] theorem mk_le_mk (P Q : Predicate (A := A) (X × Y)) :
    (mk P : Relation p X Y) ≤ mk Q ↔ Entails p P Q := Iff.rfl

theorem mk_eq_mk (P Q : Predicate (A := A) (X × Y)) :
    (mk P : Relation p X Y) = mk Q ↔ Entails p P Q ∧ Entails p Q P :=
  Quotient.eq

instance : PartialOrder (Relation p X Y) where
  le_refl := by intro f; induction f using Quotient.inductionOn; exact Entails.refl _
  le_trans := by
    intro f g h
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    induction h using Quotient.inductionOn
    exact Entails.trans
  le_antisymm := by
    intro f g
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    exact fun h k => Quotient.sound ⟨h, k⟩

def compPred (P : Predicate (A := A) (X × Y)) (Q : Predicate (A := A) (Y × Z)) :
    Predicate (A := A) (X × Z) :=
  fun r xz => ∃ y a b, r = p.pair a b ∧ P a (xz.1, y) ∧ Q b (y, xz.2)

private theorem compPred_mono {P P' : Predicate (A := A) (X × Y)}
    {Q Q' : Predicate (A := A) (Y × Z)} (h : Entails p P P') (k : Entails p Q Q') :
    Entails p (compPred (p := p) P Q) (compPred (p := p) P' Q') := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨p.fanout (p.compose r p.first) (p.compose s p.second), ?_⟩
  rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, ha, hb⟩
  obtain ⟨c, hc, hP⟩ := hr a (x, y) ha
  obtain ⟨d, hd, hQ⟩ := hs b (y, z) hb
  refine ⟨p.pair c d, ?_, y, c, d, rfl, hP, hQ⟩
  simp only [p.app_fanout, p.app_compose, p.first_pair, p.second_pair, Part.bind_some]
  exact Part.mem_bind hc (Part.mem_map _ hd)

def comp (f : Relation p X Y) (g : Relation p Y Z) : Relation p X Z :=
  Quotient.liftOn₂ f g (fun P Q => mk (compPred (p := p) P Q)) (by
    intro P P' Q Q' h k
    exact Quotient.sound ⟨compPred_mono h.1 k.1, compPred_mono h.2 k.2⟩)

@[simp] theorem comp_mk (P : Predicate (A := A) (X × Y))
    (Q : Predicate (A := A) (Y × Z)) :
    comp (mk (p := p) P) (mk Q) = mk (compPred (p := p) P Q) := rfl

theorem comp_mono {f f' : Relation p X Y} {g g' : Relation p Y Z}
    (h : f ≤ f') (k : g ≤ g') : comp f g ≤ comp f' g' := by
  induction f using Quotient.inductionOn
  induction f' using Quotient.inductionOn
  induction g using Quotient.inductionOn
  induction g' using Quotient.inductionOn
  exact compPred_mono h k

theorem comp_assoc (f : Relation p X Y) (g : Relation p Y Z) (h : Relation p Z W) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  induction h using Quotient.inductionOn with | _ R => ?_
  apply Quotient.sound
  constructor
  · refine ⟨p.fanout (p.compose p.first p.first)
      (p.fanout (p.compose p.second p.first) p.second), ?_⟩
    rintro _ ⟨x, w⟩ ⟨z, _, c, rfl, ⟨y, a, b, rfl, ha, hb⟩, hc⟩
    refine ⟨p.pair a (p.pair b c), ?_, y, a, p.pair b c, rfl, ha,
      z, b, c, rfl, hb, hc⟩
    simp [p.app_fanout, p.app_compose]
  · refine ⟨p.fanout (p.fanout p.first (p.compose p.first p.second))
      (p.compose p.second p.second), ?_⟩
    rintro _ ⟨x, w⟩ ⟨y, a, _, rfl, ha, ⟨z, b, c, rfl, hb, hc⟩⟩
    refine ⟨p.pair (p.pair a b) c, ?_, z, p.pair a b, c, rfl,
      ⟨y, a, b, rfl, ha, hb⟩, hc⟩
    simp [p.app_fanout, p.app_compose]

def dagger (f : Relation p X Y) : Relation p Y X :=
  Quotient.liftOn f (fun P => mk (fun a yx => P a (yx.2, yx.1))) (by
    intro P Q h
    exact Quotient.sound ⟨h.1.reindex Prod.swap, h.2.reindex Prod.swap⟩)

@[simp] theorem dagger_mk (P : Predicate (A := A) (X × Y)) :
    dagger (mk (p := p) P) = mk (fun a yx => P a (yx.2, yx.1)) := rfl

@[simp] theorem dagger_dagger (f : Relation p X Y) : dagger (dagger f) = f := by
  induction f using Quotient.inductionOn
  rfl

theorem dagger_mono {f g : Relation p X Y} (h : f ≤ g) : dagger f ≤ dagger g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  exact h.reindex Prod.swap

theorem dagger_comp (f : Relation p X Y) (g : Relation p Y Z) :
    dagger (comp f g) = comp (dagger g) (dagger f) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  apply Quotient.sound
  constructor
  all_goals
    refine ⟨p.fanout p.second p.first, ?_⟩
    rintro _ ⟨_, _⟩ ⟨y, a, b, rfl, ha, hb⟩
    refine ⟨p.pair b a, ?_, y, b, a, rfl, hb, ha⟩
    simp [p.app_fanout]

/-- The diagonal with unrestricted witnesses; assembly diagonals are defined separately. -/
def identity (X : Type v) : Relation p X X := mk (fun _ xy => xy.1 = xy.2)

@[simp] theorem identity_comp (f : Relation p X Y) : comp (identity X) f = f := by
  induction f using Quotient.inductionOn with | _ P => ?_
  apply Quotient.sound
  constructor
  · refine ⟨p.second, ?_⟩
    rintro _ ⟨x, y⟩ ⟨x', a, b, rfl, hx, hb⟩
    change x = x' at hx
    subst x'
    exact ⟨b, by simp, hb⟩
  · refine ⟨p.fanout (p.kApply p.k) p.identity, fun a xy ha => ?_⟩
    exact ⟨p.pair p.k a, by simp [p.app_fanout], xy.1, p.k, a, rfl, rfl, ha⟩

@[simp] theorem comp_identity (f : Relation p X Y) : comp f (identity Y) = f := by
  induction f using Quotient.inductionOn with | _ P => ?_
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨x, y⟩ ⟨y', a, b, rfl, ha, hy⟩
    change y' = y at hy
    subst y'
    exact ⟨a, by simp, ha⟩
  · refine ⟨p.fanout p.identity (p.kApply p.k), fun a xy ha => ?_⟩
    exact ⟨p.pair a p.k, by simp [p.app_fanout], xy.2, a, p.k, rfl, ha, rfl⟩

end Relation

end EffectiveTopos.Realizability
