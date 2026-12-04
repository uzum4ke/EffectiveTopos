module

public import EffectiveTopos.Topos.ConstantObjects
public import EffectiveTopos.Topos.NumericalMeaning

/-!
# The internal two-element object and its streams

The two tags have distinct numerical realizers, 0 and 1. In particular this is
not the constant object on the set of Booleans. We check the coproduct property
in the completion, including maps into objects that are not assemblies.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

abbrev bits : NativeAssembly.{v} where
  Carrier := ULift.{v} Bool
  realizes a b := a = b.down.toNat
  inhabited _ := ⟨_, rfl⟩

private def bitCases {X : NativeAssembly.{v}} (x : Bool → X) : bits.{v} ⟶ X where
  toFun b := x b.down
  tracked := by
    let chooseTag (n : ℕ) := cond (n == 0) (Assembly.realizer X (x false))
      (Assembly.realizer X (x true))
    have hc : Computable chooseTag := Computable.cond
      (Primrec.beq.to_comp.comp Computable.id (Computable.const 0))
      (Computable.const _) (Computable.const _)
    obtain ⟨e, he⟩ := (TotalComputableFunction.computable_iff_native_index _).mp hc
    refine ⟨e, fun a b ha => ⟨chooseTag a, ?_, ?_⟩⟩
    · exact Part.eq_some_iff.mp ((congrFun₂ TuringMachine.nativeAlgebra_app e a).trans (he a))
    · change a = b.down.toNat at ha
      subst a
      rcases b with ⟨_ | _⟩ <;> exact Assembly.realizer_spec X _

abbrev bitObject := Assembly.quotientObject bits.{v}

def bitPoint (b : Bool) : naturalOne.{v} ⟶ bitObject.{v} :=
  assemblyPoint bits (ULift.up b)

theorem exists_bitCases {Y : NativeExactCompletion.{v}} (y : Bool → (naturalOne ⟶ Y)) :
    ∃ k : bitObject ⟶ Y, ∀ b, bitPoint b ≫ k = y b := by
  let P := assemblyPresentation Y
  have lifts (b : Bool) : ∃ a : P.base, assemblyPoint P.base a ≫ P.quotient = y b := by
    obtain ⟨f, hf⟩ := exists_lift_of_partitioned P.quotient (y b)
    obtain ⟨a, rfl⟩ := assemblyPoint_surjective _ f
    exact ⟨a, hf⟩
  choose x hx using lifts
  refine ⟨Assembly.quotientMap (bitCases x) ≫ P.quotient, fun b => ?_⟩
  rw [bitPoint, ← Category.assoc, assemblyPoint_natural]
  exact hx b

private theorem bit_end_ext (f : bitObject.{v} ⟶ bitObject.{v})
    (h : ∀ b, bitPoint b ≫ f = bitPoint b) : f = 𝟙 _ := by
  obtain ⟨g, rfl⟩ := Assembly.embedding_full f
  have hg : g = 𝟙 _ := by
    apply Assembly.Hom.ext
    rintro ⟨b⟩
    exact assemblyPoint_injective bits ((assemblyPoint_natural g (ULift.up b)).symm.trans (h b))
  exact hg ▸ Assembly.embedding.map_id _

theorem bit_hom_ext {Y : NativeExactCompletion.{v}} (f g : bitObject ⟶ Y)
    (h : ∀ b, bitPoint b ≫ f = bitPoint b ≫ g) : f = g := by
  obtain ⟨k, hk⟩ := exists_bitCases (fun b => equalizer.lift (bitPoint b) (h b))
  have he : k ≫ equalizer.ι f g = 𝟙 _ := bit_end_ext _ fun b => by
    rw [← Category.assoc, hk, equalizer.lift_ι]
  calc
    f = (k ≫ equalizer.ι f g) ≫ f := by rw [he, Category.id_comp]
    _ = (k ≫ equalizer.ι f g) ≫ g := by rw [Category.assoc, equalizer.condition, Category.assoc]
    _ = g := by rw [he, Category.id_comp]

/-- The two points exhibit the internal Boolean object as 1 + 1. -/
def bitCoproduct : IsColimit (BinaryCofan.mk (bitPoint.{v} false) (bitPoint true)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => (exists_bitCases (fun b => cond b g f)).choose)
    (fun f g => (exists_bitCases (fun b => cond b g f)).choose_spec false)
    (fun f g => (exists_bitCases (fun b => cond b g f)).choose_spec true)
    (fun f g m hf hg => bit_hom_ext _ _ (fun b => by
      cases b
      · exact hf.trans ((exists_bitCases (fun b => cond b g f)).choose_spec false).symm
      · exact hg.trans ((exists_bitCases (fun b => cond b g f)).choose_spec true).symm))

abbrev streams := Assembly.exponential Assembly.naturalNumbers.{v} bits.{v}
abbrev streamObject := Assembly.quotientObject streams.{v}

/-- This presentation of streams has the full exponential universal property. -/
def streamObjectIso : streamObject.{v} ≅ (ihom naturalNumbers.{v}).obj bitObject.{v} :=
  Assembly.embeddedExponentialIso _ _

end
end EffectiveTopos.Partiality
