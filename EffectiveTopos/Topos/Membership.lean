module

public import EffectiveTopos.Topos.TruthValues
public import EffectiveTopos.Topos.Descent

/-!
# Membership assemblies and the truth map
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {P U : Assembly.{u, max u v} p}

theorem truthFunction_precomp (f : P → ULift.{v} (Set A)) (l : U ⟶ P) :
    Assembly.quotientMap l ≫ truthFunction f = truthFunction (f ∘ l) :=
  mapOfSupport_precomp l truthPrograms f _ _
    (fun _ w _ => ⟨p.pair p.identity p.identity, by simp, truthEquality_refl (f w).down⟩)
    (fun _ w _ => ⟨p.pair p.identity p.identity, by simp, truthEquality_refl (f (l w)).down⟩)

theorem truthFunction_eq_iff (f g : P → ULift.{v} (Set A)) :
    truthFunction f = truthFunction g ↔
      Entails p P.realizes (fun a x => TruthEquality p a (f x).down (g x).down) :=
  mapOfSupport_eq_iff truthPrograms f g _ _
    (fun _ w _ => ⟨p.pair p.identity p.identity, by simp, truthEquality_refl (f w).down⟩)
    (fun _ w _ => ⟨p.pair p.identity p.identity, by simp, truthEquality_refl (g w).down⟩)

noncomputable def truth : terminalObject p ⟶ truthValues.{u, v} p :=
  truthFunction (fun _ : Assembly.unit p => ULift.up Set.univ)

instance : Mono (truth.{u, v} (p := p)) := terminalIsTerminal.mono_from _

theorem toTerminal_truth (P : Assembly.{u, max u v} p) :
    toTerminal (Assembly.quotientObject P) ≫ truth =
      truthFunction (fun _ : P => ULift.up Set.univ) := by
  have h : Assembly.quotientMap (Assembly.toUnit P) = toTerminal (Assembly.quotientObject P) :=
    terminal_unique _ _
  rw [← h]
  exact truthFunction_precomp _ _

abbrev membershipAssembly (f : P → ULift.{v} (Set A)) : Assembly.{u, max u v} p where
  Carrier := {x : P // ∃ b, b ∈ (f x).down}
  realizes n x := ∃ a b, n = p.pair a b ∧ P.realizes a x.val ∧ b ∈ (f x.val).down
  inhabited x := by
    obtain ⟨a, ha⟩ := P.inhabited x.val
    obtain ⟨b, hb⟩ := x.property
    exact ⟨p.pair a b, a, b, rfl, ha, hb⟩

def membershipInclusion (f : P → ULift.{v} (Set A)) : membershipAssembly f ⟶ P where
  toFun := Subtype.val
  tracked := by
    refine ⟨p.first, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, _⟩
    exact ⟨a, by simp, ha⟩

instance (f : P → ULift.{v} (Set A)) : Mono (membershipInclusion f) :=
  Assembly.mono_of_injective _ Subtype.val_injective

theorem membership_truth (f : P → ULift.{v} (Set A)) :
    Assembly.quotientMap (membershipInclusion f) ≫ truthFunction f =
      toTerminal (Assembly.quotientObject (membershipAssembly f)) ≫ truth := by
  rw [truthFunction_precomp, toTerminal_truth]
  apply (truthFunction_eq_iff _ _).mpr
  refine ⟨p.fanout (p.kApply p.identity) (p.compose p.k p.second), ?_⟩
  rintro _ x ⟨a, b, rfl, ha, hb⟩
  refine ⟨p.pair p.identity (p.kApply b), ?_, p.identity, p.kApply b, rfl, ?_, ?_⟩
  · simp [p.app_fanout, p.app_compose, p.kApply_spec]
  · intro c hc; exact ⟨c, by simp, trivial⟩
  · intro c hc; exact ⟨b, by simp, hb⟩

end EffectiveTopos.RealizabilityObject
