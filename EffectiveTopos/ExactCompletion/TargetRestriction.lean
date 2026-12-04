module

public import EffectiveTopos.ExactCompletion.Limits

/-!
# Lifting maps into subassemblies

A functional relation into an assembly lifts to an inherited subassembly when
all its outputs lie in the subset. Its realizer transformation is unchanged.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A} {X Y : Type v}

def OutputsSatisfy (f : Relation p X Y) (P : Y → Prop) : Prop :=
  Quotient.liftOn f (fun Q => ∀ a x y, Q a (x, y) → P y) (by
    intro Q R h
    apply propext
    constructor
    · intro hQ a x y ha
      obtain ⟨r, hr⟩ := h.2
      obtain ⟨b, _, hb⟩ := hr a (x, y) ha
      exact hQ b x y hb
    · intro hR a x y ha
      obtain ⟨r, hr⟩ := h.1
      obtain ⟨b, _, hb⟩ := hr a (x, y) ha
      exact hR b x y hb)

end EffectiveTopos.Realizability.Relation

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem graph_monic_kernel {X Y : Assembly.{u, v} p} (f : X ⟶ Y)
    (hf : Function.Injective f) : (graph f).comp (graph f).dagger = diagonal X := by
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨x, x'⟩ ⟨y, a, b, rfl, ⟨hx, ha⟩, ⟨hx', _⟩⟩
    exact ⟨a, by simp, hf (hx.trans hx'.symm), ha⟩
  · refine ⟨p.fanout p.identity p.identity, ?_⟩
    rintro a ⟨x, x'⟩ ⟨hxx, ha⟩
    exact ⟨p.pair a a, by simp [p.app_fanout], f x, a, a, rfl,
      ⟨rfl, ha⟩, congrArg f hxx.symm, hxx ▸ ha⟩

instance {X Y : Assembly.{u, v} p} (f : X ⟶ Y) [Mono f] : Mono (quotientMap f) :=
  RealizabilityObject.mono_of_relational_kernel _
    (graph_monic_kernel f ((mono_iff_injective f).mp inferInstance))

/-- A map whose outputs lie in a subset lifts to the corresponding subassembly. -/
theorem exists_target_restrict {W : RealizabilityObject.{u, v} p} {X : Assembly.{u, v} p}
    (h : W ⟶ quotientObject X) (P : X → Prop)
    (hP : h.relation.OutputsSatisfy P) :
    ∃ k : W ⟶ quotientObject (restrict X P), k ≫ quotientMap (inclusion X P) = h := by
  rcases h with ⟨F, hL, hR, hT, hS⟩
  induction F using Quotient.inductionOn with | _ Q => ?_
  let H : Realizability.Relation p W (restrict X P) :=
    Realizability.Relation.targetReindex (Realizability.Relation.mk Q) Subtype.val
  have htotal : (Realizability.Relation.mk (p := p) Q).comp
      (Realizability.Relation.mk Q).dagger ≤ H.comp H.dagger := by
    apply Entails.of_imp
    rintro a ww ⟨x, b, c, he, hb, hc⟩
    exact ⟨⟨x, hP b ww.1 x hb⟩, b, c, he, hb, hc⟩
  let k : W ⟶ quotientObject (restrict X P) := {
    relation := H
    left := by
      change W.equality.comp (Realizability.Relation.targetReindex
        (Realizability.Relation.mk Q) Subtype.val) = H
      rw [Realizability.Relation.comp_targetReindex]
      exact congrArg (fun r => Realizability.Relation.targetReindex r
        (Subtype.val : restrict X P → X)) hL
    right := by
      obtain ⟨r, hr⟩ := (Quotient.eq.mp hR).1
      obtain ⟨s, hs⟩ := (Quotient.eq.mp hR).2
      apply Quotient.sound
      constructor
      · refine ⟨r, ?_⟩
        rintro a ⟨w, x⟩ ⟨y, b, c, he, hb, hxy, hc⟩
        exact hr a (w, x.val) ⟨y.val, b, c, he, hb, congrArg Subtype.val hxy, hc⟩
      · refine ⟨s, ?_⟩
        intro a wx ha
        obtain ⟨b, hb, y, c, d, he, hc, hxy, hd⟩ := hs a (wx.1, wx.2.val) ha
        exact ⟨b, hb, ⟨y, hP c wx.1 y hc⟩, c, d, he, hc, Subtype.ext hxy, hd⟩
    total := hT.trans htotal
    single := by
      obtain ⟨r, hr⟩ := hS
      refine ⟨r, ?_⟩
      rintro a ⟨x, y⟩ ⟨w, b, c, he, hb, hc⟩
      obtain ⟨d, hd, hxy, hdx⟩ := hr a (x.val, y.val) ⟨w, b, c, he, hb, hc⟩
      exact ⟨d, hd, Subtype.ext hxy, hdx⟩ }
  refine ⟨k, RealizabilityObject.Hom.eq_of_le ?_⟩
  refine ⟨p.first, ?_⟩
  rintro _ ⟨w, x⟩ ⟨y, a, b, rfl, ha, hy, _⟩
  change y.val = x at hy
  exact ⟨a, by simp, congrArg (fun x => Q a (w, x)) hy ▸ ha⟩

theorem equalizing_outputs {W : RealizabilityObject.{u, v} p} {X Y : Assembly.{u, v} p}
    (h : W ⟶ quotientObject X) (f g : X ⟶ Y)
    (he : h ≫ quotientMap f = h ≫ quotientMap g) :
    h.relation.OutputsSatisfy (fun x => f x = g x) := by
  have he' := congrArg RealizabilityObject.Hom.relation he
  rcases h with ⟨F, hL, hR, hT, hS⟩
  induction F using Quotient.inductionOn with | _ Q => ?_
  obtain ⟨r, hr⟩ := (Quotient.eq.mp hR).2
  obtain ⟨s, hs⟩ := (Quotient.eq.mp he').1
  obtain ⟨t, ht⟩ := hS
  intro a w x ha
  obtain ⟨_, _, x', b, c, _, _, hxx, hcx⟩ := hr a (w, x) ha
  change x' = x at hxx
  have hx : X.realizes c x := hxx ▸ hcx
  obtain ⟨_, _, y, d, e, _, hd, hgy, _⟩ :=
    hs (p.pair a c) (w, f x) ⟨x, a, c, rfl, ha, rfl, hx⟩
  obtain ⟨_, _, hxy, _⟩ := ht (p.pair a d) (x, y) ⟨w, a, d, rfl, ha, hd⟩
  exact hgy.symm.trans (congrArg g hxy.symm)

end EffectiveTopos.Assembly
