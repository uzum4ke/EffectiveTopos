module

public import EffectiveTopos.Realizability.MarkovPrinciple
public import EffectiveTopos.Topos.NaturalNumbers
public import EffectiveTopos.Topos.Logic

/-!
# Internal Markov's Principle in every quotient context

For any predicate `P(x,n)`, the internal sequent is
`(∀ n, P(x,n) ∨ ¬P(x,n)) ∧ ¬¬(∃ n, P(x,n)) ⊢ ∃ n, P(x,n)`.
The assembly proof uses a single native search program. Beck--Chevalley and
reflection of entailment by assembly covers extend it to every quotient context.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

theorem assembly_markov_principle (X : Assembly.{0, v} PCA)
    (P : Subobject (Assembly.quotientObject (Assembly.product X Assembly.naturalNumbers.{v}))) :
    forallSubobject (Assembly.quotientMap (Assembly.fst X Assembly.naturalNumbers)) (P ⊔ Pᶜ) ⊓
        ((Subobject.«exists» (Assembly.quotientMap (Assembly.fst X Assembly.naturalNumbers))).obj
          P)ᶜᶜ ≤
      (Subobject.«exists» (Assembly.quotientMap
        (Assembly.fst X Assembly.naturalNumbers))).obj P := by
  obtain ⟨Q, rfl⟩ := contextDenote_surjective _ P
  have h := (contextDenote_le_iff _ _).mpr (Realizability.markov_principle X Q)
  simpa only [contextDenote_inf, contextDenote_compl, contextDenote_sup,
    contextDenote_forall, contextDenote_exists] using h

def numericalCover {Y : RealizabilityObject.{0, v} PCA} {X : Assembly.{0, v} PCA}
    (q : Assembly.quotientObject X ⟶ Y) :
    Assembly.quotientObject (Assembly.product X Assembly.naturalNumbers.{v}) ⟶
      product Y naturalNumbers.{v} :=
  pairLift (Assembly.quotientMap (Assembly.fst X Assembly.naturalNumbers) ≫ q)
    (Assembly.quotientMap (Assembly.snd X Assembly.naturalNumbers))

theorem numericalCover_pullback {Y : RealizabilityObject.{0, v} PCA}
    {X : Assembly.{0, v} PCA} (q : Assembly.quotientObject X ⟶ Y) :
    IsPullback (numericalCover q)
      (Assembly.quotientMap (Assembly.fst X Assembly.naturalNumbers.{v}))
      (productFst Y naturalNumbers) q := by
  have ht := IsPullback.of_is_product' (productIsLimit Y naturalNumbers.{v}) terminalIsTerminal
  have hs := IsPullback.of_is_product'
    (Assembly.embeddedProductIsLimit X Assembly.naturalNumbers.{v}) terminalIsTerminal
  have hs' : IsPullback
      (Assembly.quotientMap (Assembly.fst X Assembly.naturalNumbers.{v}))
      (numericalCover q ≫ productSnd Y naturalNumbers)
      (q ≫ terminalIsTerminal.from Y) (terminalIsTerminal.from naturalNumbers) := by
    simpa only [numericalCover, pairLift_snd, terminalIsTerminal.comp_from] using hs
  exact (IsPullback.of_bot hs' (pairLift_fst _ _).symm ht).flip

/-- Markov's Principle with arbitrary parameters and arbitrary numerical predicates. -/
theorem markov_principle {X : RealizabilityObject.{0, v} PCA}
    (P : Subobject (product X naturalNumbers.{v})) :
    forallSubobject (productFst X naturalNumbers) (P ⊔ Pᶜ) ⊓
        ((Subobject.«exists» (productFst X naturalNumbers)).obj P)ᶜᶜ ≤
      (Subobject.«exists» (productFst X naturalNumbers)).obj P := by
  let C := assemblyPresentation X
  have hp := numericalCover_pullback C.quotient
  apply (entailment_on_cover C.quotient _ _).mpr
  have h := assembly_markov_principle C.base (substitute (numericalCover C.quotient) P)
  have hf : substitute C.quotient
      (forallSubobject (productFst X naturalNumbers) (P ⊔ Pᶜ)) =
      forallSubobject (Assembly.quotientMap (Assembly.fst C.base Assembly.naturalNumbers))
        (substitute (numericalCover C.quotient) (P ⊔ Pᶜ)) := forall_beckChevalley hp _
  have he : substitute C.quotient ((Subobject.«exists» (productFst X naturalNumbers)).obj P) =
      (Subobject.«exists» (Assembly.quotientMap (Assembly.fst C.base Assembly.naturalNumbers))).obj
        (substitute (numericalCover C.quotient) P) := subobject_exists_beckChevalley hp _
  simpa only [substitute_inf, substitute_compl, hf, he, substitute_sup] using h

def markovFormula {X : RealizabilityObject.{0, v} PCA}
    (P : Subobject (product X naturalNumbers.{v})) : Subobject X :=
  forallSubobject (productFst X naturalNumbers) (P ⊔ Pᶜ) ⇨
    (((Subobject.«exists» (productFst X naturalNumbers)).obj P)ᶜᶜ ⇨
      (Subobject.«exists» (productFst X naturalNumbers)).obj P)

theorem markov_principle_valid {X : RealizabilityObject.{0, v} PCA}
    (P : Subobject (product X naturalNumbers.{v})) : InternalLogic.Valid (markovFormula P) := by
  change ⊤ ≤ _ ⇨ (_ ⇨ _)
  rw [le_himp_iff, top_inf_eq, le_himp_iff]
  exact markov_principle P

end

end EffectiveTopos.RealizabilityObject
