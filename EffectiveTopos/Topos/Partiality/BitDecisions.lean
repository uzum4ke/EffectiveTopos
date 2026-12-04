module

public import EffectiveTopos.Topos.Partiality.Semidecidable
public import EffectiveTopos.Topos.MarkovPrinciple

/-!
# Decidable truth values and Markov stability

The Boolean decision object embeds into Σ. Internal Markov's Principle
eliminates double negation for a stream observation in any parameter context.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

def bitInSigma : bitObject.{v} ⟶ sigmaObject.{v} := constantStream ≫ presentStream

@[reassoc (attr := simp)] theorem bitInSigma_arrow :
    bitInSigma.{v} ≫ semidecidableTruth.arrow = bitTruth := by
  rw [bitInSigma, Category.assoc, presentStream_arrow, constantStream_observation]

instance bitTruth_mono : Mono bitTruth.{v} := by
  refine ⟨fun {X} f g h => ?_⟩
  let q := (assemblyPresentation X).quotient
  let a := Assembly.embedding.preimage (q ≫ f)
  let b := Assembly.embedding.preimage (q ≫ g)
  apply (cancel_epi q).mp
  suffices a = b by
    exact (Assembly.embedding.map_preimage _).symm.trans
      ((congrArg Assembly.embedding.map this).trans (Assembly.embedding.map_preimage _))
  have he : Assembly.quotientMap a ≫ bitTruth = Assembly.quotientMap b ≫ bitTruth := by
    change Assembly.embedding.map a ≫ _ = Assembly.embedding.map b ≫ _
    simp only [a,b,Assembly.embedding.map_preimage, Category.assoc,h]
  rw [bitTruth, truthFunction_precomp, truthFunction_precomp] at he
  obtain ⟨r, hr⟩ := (truthFunction_eq_iff _ _).mp he
  apply Assembly.Hom.ext
  intro x
  obtain ⟨n, hn⟩ := (assemblyPresentation X).base.inhabited x
  obtain ⟨_, _, _, _, _, hab, hba⟩ := hr n x hn
  apply ULift.ext
  have equiv : (a x).down = true ↔ (b x).down = true :=
    ⟨fun ha => (hab 0 ha).choose_spec.2, fun hb => (hba 0 hb).choose_spec.2⟩
  cases h₁ : (a x).down <;> cases h₂ : (b x).down <;> simp_all

instance bitInSigma_mono : Mono bitInSigma.{v} := mono_of_mono_fac bitInSigma_arrow

theorem bitTruth_decidable :
    classifiedSubobject bitTruth.{v} ⊔ (classifiedSubobject bitTruth)ᶜ = ⊤ := by
  let P := classifiedSubobject bitTruth.{v}
  let chi := fun D : Subobject bitObject.{v} => truthRepresentation.homEquiv.symm D
  have atBit (b : Bool) (D : Subobject bitObject.{v}) :
      classifiedSubobject (bitPoint b ≫ chi D) = substitute (bitPoint b) D := by
    rw [classifiedSubobject_comp]
    exact congrArg (Subobject.pullback _).obj (truthRepresentation.homEquiv.apply_symm_apply D)
  apply truthRepresentation.homEquiv.symm.injective
  apply bit_hom_ext
  intro b
  apply classifiedSubobject_injective
  rw [atBit, atBit, substitute_sup, substitute_compl, substitute_top]
  change (Subobject.pullback _).obj P ⊔ ((Subobject.pullback _).obj P)ᶜ = ⊤
  change (Subobject.pullback _).obj (classifiedSubobject _) ⊔ _ = _
  rw [← classifiedSubobject_comp]
  cases b
  · rw [bitPoint_false_classified]
    simp
  · rw [bitPoint_true_classified]
    simp

theorem bit_decidable {X : NativeExactCompletion.{v}} (f : X ⟶ bitObject) :
    substitute f (Subobject.mk (bitPoint true)) ⊔
      (substitute f (Subobject.mk (bitPoint true)))ᶜ = ⊤ := by
  rw [← bitTruth_classifies, ← substitute_compl, ← substitute_sup, bitTruth_decidable,
    substitute_top]

theorem semidecidable_stable {X : NativeExactCompletion.{v}} (S : Subobject X)
    (hs : Semidecidable S) : Sᶜᶜ ≤ S := by
  obtain ⟨U, q, hq, s, h⟩ := (semidecidable_iff_locally_stream S).mp hs
  apply (entailment_on_cover q _ _).mpr
  rw [substitute_compl, substitute_compl, ← h, streamObservation_in_context]
  let test := Assembly.embeddedUncurry s
  let P := substitute test (Subobject.mk (bitPoint true))
  have hd : P ⊔ Pᶜ = ⊤ := bit_decidable test
  have mp := markov_principle P
  rwa [hd, (pullback_forall_adj _).u_top, top_inf_eq] at mp

end
end EffectiveTopos.Partiality
