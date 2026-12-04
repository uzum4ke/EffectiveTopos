module

public import EffectiveTopos.ExactCompletion.EquivalenceCongruence
public import EffectiveTopos.ExactCompletion.SpanComparison

/-!
# Effectiveness of every internal equivalence relation

Every internal equivalence relation has a quotient, and the given relation
is the categorical kernel pair of that quotient. Together with regularity,
this is Barr exactness.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X W : RealizabilityObject.{u, v} p} {a b : W ⟶ X}

theorem equivalenceQuotient_isKernelPair (e : CategoryTheory.EquivalenceRelation a b) :
    IsKernelPair (equivalenceCongruence e).projection a b := by
  let R := equivalenceCongruence e
  let q := R.projection
  have hw : a ≫ q = b ≫ q := R.conditionOfSpan a b rfl
  let c := pullback.fst q q
  let d := pullback.snd q q
  let l : W ⟶ pullback q q := pullback.lift a b hw
  have hl₁ : l ≫ c = a := pullback.lift_fst _ _ _
  have hl₂ : l ≫ d = b := pullback.lift_snd _ _ _
  have hv : JointlyMono₂ c d := {
    right_cancellation := by
      intro T u v h₁ h₂
      exact pullback.hom_ext h₁ h₂ }
  have hr : a.relation.dagger.comp b.relation = c.relation.dagger.comp d.relation := by
    rw [isPullback_relation (IsPullback.of_hasPullback q q)]
    change R.relation = R.relation.comp R.relation.dagger
    rw [R.symmetric, R.idempotent]
  have : IsIso l := spanComparison_isIso a b c d l e.toJointlyMono₂ hv hl₁ hl₂ hr
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso l) hl₁ hl₂

theorem equivalenceQuotient_isPushout
    (e : CategoryTheory.EquivalenceRelation a b) :
    IsPushout a b (equivalenceCongruence e).projection
      (equivalenceCongruence e).projection := by
  let R := equivalenceCongruence e
  let hw := R.conditionOfSpan a b rfl
  let hc := R.quotientIsColimitOfSpan a b rfl
  have legs (s : PushoutCocone a b) : s.inl = s.inr := by
    calc
      s.inl = (e.r ≫ a) ≫ s.inl := by rw [e.reflexivity₁, Category.id_comp]
      _ = (e.r ≫ b) ≫ s.inr := by rw [Category.assoc, s.condition, Category.assoc]
      _ = s.inr := by rw [e.reflexivity₂, Category.id_comp]
  have cond (s : PushoutCocone a b) : a ≫ s.inl = b ≫ s.inl := by
    rw [s.condition, legs s]
  have fac (s : PushoutCocone a b) :
      R.projection ≫ hc.desc (Cofork.ofπ s.inl (cond s)) = s.inl :=
    Cofork.IsColimit.π_desc hc
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s => hc.desc (Cofork.ofπ s.inl (cond s)))
    fac
    (fun s => (fac s).trans (legs s))
    (fun s m h₁ _ => Cofork.IsColimit.hom_ext hc
      (h₁.trans (fac s).symm)))

/-- A quotient with both its coequalizer and kernel-pair universal properties. -/
noncomputable def effectiveEquivalenceRelation
    (e : CategoryTheory.EquivalenceRelation a b) : EffectiveEquivalenceRelation a b where
  toEquivalenceRelation := e
  B := (equivalenceCongruence e).quotient
  π := (equivalenceCongruence e).projection
  isKernelPair := equivalenceQuotient_isKernelPair e
  isPushout := equivalenceQuotient_isPushout e

instance [h : IsEquivalenceRelation a b] : IsEffectiveEquivalenceRelation a b where
  nonempty_effectiveEquivalenceRelation := h.nonempty_equivalenceRelation.map
    effectiveEquivalenceRelation

end EffectiveTopos.RealizabilityObject
