module

public import EffectiveTopos.Topos.Logic
public import EffectiveTopos.Computability.NativeBooleans

/-!
# Failure of excluded middle

The constant assembly on propositions has a single realizer shared by every
proposition. A decision of its generic predicate would have to choose the same
Boolean tag for both `True` and `False`. This is impossible in the native PCA.
The counterexample is a categorical subobject, not an ambient proposition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

theorem native_booleans_distinct : (PCA).k ≠ (PCA).falsehood :=
  TuringMachine.native_booleans_distinct

def propositionContext : Assembly.{0, v} PCA where
  Carrier := ULift.{v} Prop
  realizes _ _ := True
  inhabited _ := ⟨0, trivial⟩

def genericProposition : AssemblyPredicates propositionContext.{v} :=
  ⟨LogicalPredicates.mk (fun _ q => q.down), Entails.of_imp fun _ _ _ => trivial⟩

theorem genericProposition_excluded_middle :
    ¬ (⊤ : AssemblyPredicates propositionContext.{v}) ≤
      genericProposition ⊔ genericPropositionᶜ := by
  rintro ⟨r, hr⟩
  obtain ⟨b, hb, hfalse⟩ := hr 0 (ULift.up False) trivial
  obtain ⟨c, hc, htrue⟩ := hr 0 (ULift.up True) trivial
  have hbc : b = c := Part.mem_unique hb hc
  subst c
  change joinPred PCA (fun _ q => q.down)
    (meet PCA propositionContext.realizes
      (impPred PCA (fun _ q => q.down) botPred)) b (ULift.up False) at hfalse
  change joinPred PCA (fun _ q => q.down)
    (meet PCA propositionContext.realizes
      (impPred PCA (fun _ q => q.down) botPred)) b (ULift.up True) at htrue
  rcases hfalse with ⟨a, _, ha⟩ | ⟨a, ha, _⟩
  · exact ha.elim
  rcases htrue with ⟨d, hd, _⟩ | ⟨d, _, e, f, _, _, hf⟩
  · have he : Part.some (PCA).falsehood = Part.some (PCA).k := by
      rw [← (PCA).first_pair (PCA).falsehood a, ← (PCA).first_pair (PCA).k d, ← ha, ← hd]
    exact native_booleans_distinct (Part.some_injective he).symm
  · obtain ⟨_, _, hbot⟩ := hf 0 trivial
    exact hbot

def excludedMiddleCounterexample : Subobject (Assembly.quotientObject propositionContext.{v}) :=
  contextDenote genericProposition

theorem excluded_middle_fails :
    ¬ InternalLogic.Valid
      (excludedMiddleCounterexample.{v} ⊔ excludedMiddleCounterexampleᶜ) := by
  intro h
  apply genericProposition_excluded_middle.{v}
  apply (contextDenote_le_iff _ _).mp
  simpa only [contextDenote_top, contextDenote_sup, contextDenote_compl,
    InternalLogic.Valid, excludedMiddleCounterexample] using h

end

end EffectiveTopos.RealizabilityObject
