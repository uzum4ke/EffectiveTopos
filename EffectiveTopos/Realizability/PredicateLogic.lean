module

public import EffectiveTopos.Realizability.LogicPrograms
public import Mathlib.Order.Heyting.Basic

/-!
# The realizability predicate doctrine

Predicates modulo mutual uniform entailment form Heyting algebras. Substitution
preserves the logical operations; existential and universal quantification are
the two adjoints to substitution. No pointwise selection of trackers is used.
-/

@[expose] public section

universe u v w z

namespace EffectiveTopos.Realizability

open Computability

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

def LogicalPredicates (I : Type v) := Quotient (predicateSetoid p I)

namespace LogicalPredicates

variable {p} {I : Type v} {J : Type w} {K : Type z}

def mk (P : Predicate (A := A) I) : LogicalPredicates p I := Quotient.mk _ P

instance : LE (LogicalPredicates p I) where
  le P Q := Quotient.liftOn₂ P Q (Entails p) (by
    intro P P' Q Q' h k
    exact propext ⟨fun t => h.2.trans (t.trans k.1), fun t => h.1.trans (t.trans k.2)⟩)

@[simp] theorem mk_le_mk (P Q : Predicate (A := A) I) :
    (mk P : LogicalPredicates p I) ≤ mk Q ↔ Entails p P Q := Iff.rfl

instance : PartialOrder (LogicalPredicates p I) where
  le_refl P := by induction P using Quotient.inductionOn; exact Entails.refl _
  le_trans P Q R := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    induction R using Quotient.inductionOn
    exact Entails.trans
  le_antisymm P Q := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact fun h k => Quotient.sound ⟨h, k⟩

def inf (P Q : LogicalPredicates p I) : LogicalPredicates p I :=
  Quotient.liftOn₂ P Q (fun P Q => mk (meet p P Q)) (by
    intro P Q P' Q' h k
    exact Quotient.sound ⟨meet_intro p ((meet_left p _ _).trans h.1)
      ((meet_right p _ _).trans k.1), meet_intro p ((meet_left p _ _).trans h.2)
      ((meet_right p _ _).trans k.2)⟩)

def sup (P Q : LogicalPredicates p I) : LogicalPredicates p I :=
  Quotient.liftOn₂ P Q (fun P Q => mk (joinPred p P Q)) (by
    intro P Q P' Q' h k
    exact Quotient.sound ⟨join_elim p (h.1.trans (join_left p _ _))
      (k.1.trans (join_right p _ _)), join_elim p (h.2.trans (join_left p _ _))
      (k.2.trans (join_right p _ _))⟩)

def himp (P Q : LogicalPredicates p I) : LogicalPredicates p I :=
  Quotient.liftOn₂ P Q (fun P Q => mk (impPred p P Q)) (by
    intro P Q P' Q' h k
    exact Quotient.sound ⟨imp_mono p h.2 k.1, imp_mono p h.1 k.2⟩)

instance : HeytingAlgebra (LogicalPredicates p I) where
  inf := inf
  sup := sup
  top := mk topPred
  bot := mk botPred
  himp := himp
  compl P := himp P (mk botPred)
  himp_bot _ := rfl
  le_top P := by induction P using Quotient.inductionOn; exact entails_top p _
  bot_le P := by induction P using Quotient.inductionOn; exact bot_entails p _
  inf_le_left P Q := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact meet_left p _ _
  inf_le_right P Q := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact meet_right p _ _
  le_inf P Q R := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    induction R using Quotient.inductionOn
    exact meet_intro p
  le_sup_left P Q := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact join_left p _ _
  le_sup_right P Q := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact join_right p _ _
  sup_le P Q R := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    induction R using Quotient.inductionOn
    exact join_elim p
  le_himp_iff P Q R := by
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    induction R using Quotient.inductionOn
    exact imp_adj p _ _ _

def subst (f : I → J) : LogicalPredicates p J →o LogicalPredicates p I where
  toFun P := Quotient.liftOn P (fun P => mk (reindexPred f P)) (by
    intro P Q h
    exact Quotient.sound ⟨h.1.reindex f, h.2.reindex f⟩)
  monotone' := by
    intro P Q h
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact h.reindex f

def existsQ (f : I → J) : LogicalPredicates p I →o LogicalPredicates p J where
  toFun P := Quotient.liftOn P (fun P => mk (existsAlong f P)) (by
    intro P Q h
    apply Quotient.sound
    constructor <;> apply (exists_adj p f _ _).mpr
    · exact h.1.trans ((exists_adj p f _ _).mp (Entails.refl _))
    · exact h.2.trans ((exists_adj p f _ _).mp (Entails.refl _)))
  monotone' := by
    intro P Q h
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact (exists_adj p f _ _).mpr
      (Entails.trans h ((exists_adj p f _ _).mp (Entails.refl _)))

def forallQ (f : I → J) : LogicalPredicates p I →o LogicalPredicates p J where
  toFun P := Quotient.liftOn P (fun P => mk (forallAlong p f P)) (by
    intro P Q h
    apply Quotient.sound
    constructor <;> apply (forall_adj p f _ _).mp
    · exact ((forall_adj p f _ _).mpr (Entails.refl _)).trans h.1
    · exact ((forall_adj p f _ _).mpr (Entails.refl _)).trans h.2)
  monotone' := by
    intro P Q h
    induction P using Quotient.inductionOn
    induction Q using Quotient.inductionOn
    exact (forall_adj p f _ _).mp
      (((forall_adj p f _ _).mpr (Entails.refl _)).trans h)

theorem exists_subst_adj (f : I → J) : GaloisConnection (existsQ (p := p) f) (subst f) := by
  intro P Q
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  exact exists_adj p f _ _

theorem subst_forall_adj (f : I → J) : GaloisConnection (subst (p := p) f) (forallQ f) := by
  intro P Q
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  exact forall_adj p f _ _

@[simp] theorem subst_id (P : LogicalPredicates p I) : subst id P = P := by
  induction P using Quotient.inductionOn
  rfl

theorem subst_comp (f : I → J) (g : J → K) (P : LogicalPredicates p K) :
    subst f (subst g P) = subst (g ∘ f) P := by
  induction P using Quotient.inductionOn
  rfl

@[simp] theorem subst_top (f : I → J) : subst (p := p) f ⊤ = ⊤ := rfl

@[simp] theorem subst_bot (f : I → J) : subst (p := p) f ⊥ = ⊥ := rfl

@[simp] theorem subst_inf (f : I → J) (P Q : LogicalPredicates p J) :
    subst f (P ⊓ Q) = subst f P ⊓ subst f Q := by
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  rfl

@[simp] theorem subst_sup (f : I → J) (P Q : LogicalPredicates p J) :
    subst f (P ⊔ Q) = subst f P ⊔ subst f Q := by
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  rfl

@[simp] theorem subst_himp (f : I → J) (P Q : LogicalPredicates p J) :
    subst f (P ⇨ Q) = subst f P ⇨ subst f Q := by
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  rfl

@[simp] theorem subst_compl (f : I → J) (P : LogicalPredicates p J) :
    subst f Pᶜ = (subst f P)ᶜ := by
  rw [← himp_bot, subst_himp, subst_bot, himp_bot]

end LogicalPredicates

end EffectiveTopos.Realizability
