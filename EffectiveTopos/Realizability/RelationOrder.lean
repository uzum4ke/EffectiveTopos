module

public import EffectiveTopos.Realizability.Relations

/-!
# Meets and the modular law for computational relations

All witnesses below are explicit PCA programs. The regularity inequality
`R ≤ R ; R† ; R` is useful for constructing partial equivalence relations
from symmetry and transitivity without a separate reflexivity assumption.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A} {X Y Z : Type v}

def inf (f g : Relation p X Y) : Relation p X Y :=
  Quotient.liftOn₂ f g (fun P Q => mk (meet p P Q)) (by
    intro P Q P' Q' h k
    apply Quotient.sound
    exact ⟨meet_intro p ((meet_left p P Q).trans h.1) ((meet_right p P Q).trans k.1),
      meet_intro p ((meet_left p P' Q').trans h.2) ((meet_right p P' Q').trans k.2)⟩)

instance : SemilatticeInf (Relation p X Y) where
  inf := inf
  inf_le_left := by
    intro f g
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    exact meet_left p _ _
  inf_le_right := by
    intro f g
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    exact meet_right p _ _
  le_inf := by
    intro f g h
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    induction h using Quotient.inductionOn
    exact meet_intro p

@[simp] theorem inf_mk (P Q : Predicate (A := A) (X × Y)) :
    (mk (p := p) P ⊓ mk Q) = mk (meet p P Q) := rfl

@[simp] theorem dagger_inf (f g : Relation p X Y) :
    (f ⊓ g).dagger = f.dagger ⊓ g.dagger := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

theorem comp_inf_le (f : Relation p X Y) (g h : Relation p Y Z) :
    f.comp (g ⊓ h) ≤ f.comp g ⊓ f.comp h :=
  le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)

/-- The modular law, with an explicit witness that duplicates the first relation proof. -/
theorem modular (f : Relation p X Y) (g : Relation p Y Z) (h : Relation p X Z) :
    f.comp g ⊓ h ≤ f.comp (g ⊓ f.dagger.comp h) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  induction h using Quotient.inductionOn with | _ R => ?_
  refine ⟨p.fanout (p.compose p.first p.first)
    (p.fanout (p.compose p.second p.first)
      (p.fanout (p.compose p.first p.first) p.second)), ?_⟩
  rintro _ ⟨x, z⟩ ⟨_, c, rfl, ⟨y, a, b, rfl, ha, hb⟩, hc⟩
  refine ⟨p.pair a (p.pair b (p.pair a c)), ?_, y, a, p.pair b (p.pair a c),
    rfl, ha, b, p.pair a c, rfl, hb, x, a, c, rfl, ha, hc⟩
  simp [p.app_fanout, p.app_compose]

theorem modular_right (f : Relation p X Y) (g : Relation p Y Z) (h : Relation p X Z) :
    f.comp g ⊓ h ≤ (f ⊓ h.comp g.dagger).comp g := by
  have ht := dagger_mono (modular g.dagger f.dagger h.dagger)
  simpa only [dagger_comp, dagger_inf, dagger_dagger] using ht

/-- A symmetric relation acts as the identity on meets of its invariant relations. -/
theorem comp_inf_eq {r : Relation p X X} {f g : Relation p X Y}
    (hs : r.dagger = r) (hf : r.comp f = f) (hg : r.comp g = g) :
    r.comp (f ⊓ g) = f ⊓ g := by
  apply le_antisymm
  · simpa only [hf, hg] using comp_inf_le r f g
  · have h := modular r f g
    simpa only [hf, hs, hg] using h

/-- Every relation factors through itself and its converse, uniformly. -/
theorem regularity (f : Relation p X Y) : f ≤ (f.comp f.dagger).comp f := by
  induction f using Quotient.inductionOn with | _ P => ?_
  refine ⟨p.fanout (p.fanout p.identity p.identity) p.identity, fun a xy ha => ?_⟩
  refine ⟨p.pair (p.pair a a) a, ?_, xy.1, p.pair a a, a, rfl,
    ⟨xy.2, a, a, rfl, ha, ha⟩, ha⟩
  simp [p.app_fanout]

/-- Symmetric transitive computational relations are idempotent. -/
theorem idempotent_of_symmetric_transitive (r : Relation p X X)
    (hs : r.dagger = r) (ht : r.comp r ≤ r) : r.comp r = r := by
  apply le_antisymm ht
  calc
    r ≤ (r.comp r.dagger).comp r := regularity r
    _ = (r.comp r).comp r := by rw [hs]
    _ ≤ r.comp r := comp_mono ht le_rfl

@[simp] theorem dagger_identity (X : Type v) :
    (identity (p := p) X).dagger = identity X := by
  apply Quotient.sound
  exact ⟨Entails.of_imp (fun _ _ h => h.symm), Entails.of_imp (fun _ _ h => h.symm)⟩

/-- The supported diagonal of the image of a relation. -/
def range (f : Relation p X Y) : Relation p Y Y := identity Y ⊓ f.dagger.comp f

@[simp] theorem dagger_range (f : Relation p X Y) : (range f).dagger = range f := by
  simp only [range, dagger_inf, dagger_identity, dagger_comp, dagger_dagger]

theorem range_le_identity (f : Relation p X Y) : range f ≤ identity Y := inf_le_left

theorem comp_range (f : Relation p X Y) : f.comp (range f) = f := by
  apply le_antisymm
  · simpa only [comp_identity] using comp_mono (le_refl f) (range_le_identity f)
  · induction f using Quotient.inductionOn with | _ P => ?_
    refine ⟨p.fanout p.identity
      (p.fanout (p.kApply p.k) (p.fanout p.identity p.identity)), fun a xy ha => ?_⟩
    exact ⟨p.pair a (p.pair p.k (p.pair a a)), by simp [p.app_fanout],
      xy.2, a, p.pair p.k (p.pair a a), rfl, ha,
      p.k, p.pair a a, rfl, rfl, xy.1, a, a, rfl, ha, ha⟩

theorem subidentity_idempotent (d : Relation p X X)
    (hs : d.dagger = d) (hd : d ≤ identity X) : d.comp d = d :=
  idempotent_of_symmetric_transitive d hs
    (by simpa only [identity_comp] using comp_mono hd (le_refl d))

theorem sandwich_le {d r : Relation p X X} (hd : d ≤ identity X) :
    (d.comp r).comp d ≤ r := by
  simpa only [identity_comp, comp_identity] using comp_mono (comp_mono hd (le_refl r)) hd

theorem sandwich_transitive {d r : Relation p X X} (hd : d ≤ identity X)
    (hr : r.comp r = r) :
    ((d.comp r).comp d).comp ((d.comp r).comp d) ≤ (d.comp r).comp d := by
  have hdd : d.comp d ≤ identity X := by
    simpa only [identity_comp] using comp_mono hd hd
  calc
    _ = (d.comp r).comp ((d.comp d).comp (r.comp d)) := by simp only [comp_assoc]
    _ ≤ (d.comp r).comp ((identity X).comp (r.comp d)) :=
      comp_mono le_rfl (comp_mono hdd le_rfl)
    _ = (d.comp r).comp d := by
      rw [identity_comp]
      simpa only [comp_assoc] using congrArg (fun s => (d.comp s).comp d) hr

theorem sandwich_absorb_le {d r : Relation p X X} (hd : d ≤ identity X)
    (hr : r.comp r = r) :
    (((d.comp r).comp d).comp r).comp ((d.comp r).comp d) ≤ (d.comp r).comp d := by
  have hs := sandwich_le (r := r) hd
  calc
    _ = (d.comp r).comp (((d.comp r).comp d).comp (r.comp d)) := by
      simp only [comp_assoc]
    _ ≤ (d.comp r).comp (r.comp (r.comp d)) :=
      comp_mono le_rfl (comp_mono hs le_rfl)
    _ = (d.comp r).comp d := by
      simpa only [comp_assoc] using congrArg (fun s => (d.comp s).comp d)
        ((congrArg (fun s => s.comp r) hr).trans hr)

end EffectiveTopos.Realizability.Relation
