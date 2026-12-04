module

public import EffectiveTopos.Realizability.PredicateLogic

/-!
# Substitution laws for realizability quantifiers

Both quantifiers satisfy Beck--Chevalley over pullbacks of index sets, with
the same realizing program on both sides. Existential quantification also
satisfies Frobenius reciprocity.
-/

@[expose] public section

universe u v w z

namespace EffectiveTopos.Realizability

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {I : Type v} {J : Type w} {K : Type z}

abbrev IndexPullback (f : I → J) (g : K → J) := {ik : I × K // f ik.1 = g ik.2}

theorem existsAlong_beckChevalley (f : I → J) (g : K → J) (P : Predicate (A := A) I) :
    reindexPred g (existsAlong f P) =
      existsAlong (fun z : IndexPullback f g => z.val.2)
        (reindexPred (fun z : IndexPullback f g => z.val.1) P) := by
  funext r k
  apply propext
  constructor
  · rintro ⟨i, hi, hP⟩
    exact ⟨⟨(i, k), hi⟩, rfl, hP⟩
  · rintro ⟨⟨⟨i, k'⟩, hi⟩, hk, hP⟩
    change k' = k at hk
    subst k'
    exact ⟨i, hi, hP⟩

theorem forallAlong_beckChevalley (f : I → J) (g : K → J) (P : Predicate (A := A) I) :
    reindexPred g (forallAlong p f P) =
      forallAlong p (fun z : IndexPullback f g => z.val.2)
        (reindexPred (fun z : IndexPullback f g => z.val.1) P) := by
  funext r k
  apply propext
  constructor
  · intro h z hz a
    exact h z.val.1 (z.property.trans (congrArg g hz)) a
  · intro h i hi a
    exact h ⟨(i, k), hi⟩ rfl a

theorem existsAlong_frobenius (f : I → J)
    (P : Predicate (A := A) I) (Q : Predicate (A := A) J) :
    existsAlong f (meet p P (reindexPred f Q)) = meet p (existsAlong f P) Q := by
  funext r j
  apply propext
  constructor
  · rintro ⟨i, rfl, a, b, rfl, ha, hb⟩
    exact ⟨a, b, rfl, ⟨i, rfl, ha⟩, hb⟩
  · rintro ⟨a, b, rfl, ⟨i, rfl, ha⟩, hb⟩
    exact ⟨i, rfl, a, b, rfl, ha, hb⟩

namespace LogicalPredicates

theorem exists_beckChevalley (f : I → J) (g : K → J) (P : LogicalPredicates p I) :
    subst g (existsQ f P) =
      existsQ (fun z : IndexPullback f g => z.val.2)
        (subst (fun z : IndexPullback f g => z.val.1) P) := by
  induction P using Quotient.inductionOn with | _ P => ?_
  exact congrArg mk (existsAlong_beckChevalley f g P)

theorem forall_beckChevalley (f : I → J) (g : K → J) (P : LogicalPredicates p I) :
    subst g (forallQ f P) =
      forallQ (fun z : IndexPullback f g => z.val.2)
        (subst (fun z : IndexPullback f g => z.val.1) P) := by
  induction P using Quotient.inductionOn with | _ P => ?_
  exact congrArg mk (forallAlong_beckChevalley f g P)

theorem exists_frobenius (f : I → J) (P : LogicalPredicates p I) (Q : LogicalPredicates p J) :
    existsQ f (P ⊓ subst f Q) = existsQ f P ⊓ Q := by
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  exact congrArg mk (existsAlong_frobenius f _ _)

end LogicalPredicates

end EffectiveTopos.Realizability
