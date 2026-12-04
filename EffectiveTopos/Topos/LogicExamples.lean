module

public import EffectiveTopos.Topos

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Working with internal formulas

The examples include intuitionistic deduction, quantified formulas, a numerical
arithmetic sequent with a uniform realizer, higher-order membership, and the
realizability interpretation of quantifiers in arbitrary quotient contexts.
-/

@[expose] public section

universe v

namespace EffectiveTopos.LogicExamples

open Computability Realizability CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory RealizabilityObject

noncomputable section

example (X : NativeEffectiveTopos.{v}) : HeytingAlgebra (Subobject X) := inferInstance

example {X : NativeEffectiveTopos.{v}} (P Q : Subobject X) : P ⊓ (P ⇨ Q) ≤ Q := inf_himp_le

example {X : NativeEffectiveTopos.{v}} (P : Subobject X) : P ≤ Pᶜᶜ := le_compl_compl

example {X Y : NativeEffectiveTopos.{v}} (f : X ⟶ Y) (P Q R : Subobject Y) :
    substitute f ((P ⇨ Q) ⊔ Rᶜ) =
      (substitute f P ⇨ substitute f Q) ⊔ (substitute f R)ᶜ := by simp

example {X Y : NativeEffectiveTopos.{v}} (f : X ⟶ Y) (P : Subobject X) (Q : Subobject Y) :
    (Subobject.«exists» f).obj (P ⊓ substitute f Q) = (Subobject.«exists» f).obj P ⊓ Q :=
  CategoryTheory.Regular.exists_inf_pullback_eq_exists_inf f P Q

example {X Y : NativeEffectiveTopos.{v}} (f : X ⟶ Y) (P Q : Subobject X) :
    forallSubobject f (P ⊓ Q) = forallSubobject f P ⊓ forallSubobject f Q := by
  apply eq_of_forall_le_iff
  intro R
  change R ≤ universalAlong f (P ⊓ Q) ↔ R ≤ universalAlong f P ⊓ universalAlong f Q
  rw [universalAlong_adj, le_inf_iff, le_inf_iff, universalAlong_adj, universalAlong_adj]

-- Interpretation commutes with a formula containing both quantifiers and implication.
example {X Y : NativeAssembly.{v}} (f : X ⟶ Y) (P Q R : AssemblyPredicates X) :
    contextDenote (contextForall f (P ⇨ Q) ⊓ contextExists f R) =
      forallSubobject (Assembly.quotientMap f) (contextDenote P ⇨ contextDenote Q) ⊓
        (Subobject.«exists» (Assembly.quotientMap f)).obj (contextDenote R) := by
  simp only [contextDenote_inf, contextDenote_forall, contextDenote_himp, contextDenote_exists]

def numeralAtom (R : ℕ → Prop) : AssemblyPredicates Assembly.naturalNumbers.{v} :=
  ⟨LogicalPredicates.mk (fun a n => a = n.down ∧ R n.down),
    Entails.of_imp fun _ _ h => h.1⟩

theorem zero_lt_two : numeralAtom.{v} (· = 0) ≤ numeralAtom (· < 2) := by
  change (LogicalPredicates.mk _ : LogicalPredicates TuringMachine.nativeAlgebra _) ≤
    LogicalPredicates.mk _
  refine Entails.of_imp fun a n h => ⟨h.1, ?_⟩
  omega

-- The internal numerical formula `∀ n, n = 0 → n < 2` is valid.
example : InternalLogic.Valid
    (InternalLogic.allAlong (Assembly.quotientMap (Assembly.toUnit Assembly.naturalNumbers.{v}))
      (contextDenote (numeralAtom (· = 0)) ⇨ contextDenote (numeralAtom (· < 2)))) := by
  have h := (contextDenote_le_iff _ _).mpr zero_lt_two.{v}
  have ht := himp_eq_top_iff.mpr h
  change ⊤ ≤ forallSubobject _ _
  simp only [ht, (pullback_forall_adj _).u_top, le_refl]

-- Universal quantification over an empty fiber does not demand execution of its realizer.
example (r n : ℕ) (P : Predicate (A := ℕ) PEmpty) :
    forallAlong TuringMachine.nativeAlgebra (PEmpty.elim : PEmpty → ℕ) P r n := by
  intro i
  cases i

example (X Y : NativeEffectiveTopos.{v}) (S : Subobject (X ⊗ Y)) :
    ∃! m : Y ⟶ powerObject X, (Subobject.pullback (X ◁ m)).obj (powerMembership X) = S :=
  power_membership_unique X Y S

-- Quantification on arbitrary quotient objects is computed by an actual assembly presentation.
example {X Y : NativeEffectiveTopos.{v}} (f : X ⟶ Y) (S : Subobject X) :
    let P := assemblyPresentation Y
    let Q := assemblyPresentation (pullback f P.quotient)
    let b := Assembly.embedding.preimage (Q.quotient ≫ pullback.snd f P.quotient)
    substitute P.quotient (forallSubobject f S) =
      contextDenote (contextForall b ((contextSubobjectOrderIso Q.base).symm
        (substitute (Q.quotient ≫ pullback.fst f P.quotient) S))) := by
  dsimp only
  exact forall_realizability_on_covers f _ _ _ (Assembly.embedding.map_preimage _) S

end

end EffectiveTopos.LogicExamples
