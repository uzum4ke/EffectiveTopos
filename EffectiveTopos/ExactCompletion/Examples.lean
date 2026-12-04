module

public import EffectiveTopos.ExactCompletion
public import EffectiveTopos.Assemblies.Examples

set_option linter.style.header false

/-!
# Integration checks for quotient presentations

The checks exercise exactness, the regular embedding, effective presentations,
and the universal property with an arbitrary exact target category.
-/

@[expose] public section

universe v w w'

namespace EffectiveTopos.ExactCompletionExamples

open Computability CategoryTheory CategoryTheory.Limits Assembly

noncomputable section

local notation "p" => TuringMachine.nativeAlgebra
local notation "N" => numerals p

-- A map in the presentation category between two assemblies has a tracked preimage.
example (X Y : NativeAssembly.{v}) (f : quotientObject X ⟶ quotientObject Y) :
    embedding.map (embedding.preimage f) = f := embedding.map_preimage f

-- No tracked functions are identified by the embedding.
example (X Y : NativeAssembly.{v}) (f g : X ⟶ Y) :
    embedding.map f = embedding.map g ↔ f = g := embedding.map_injective_iff f g

-- The successor image has an effective presentation quotient.
local notation "s" => Assembly.Examples.successor
local notation "e" => toImage s
def successorImageKernel : InternalEquivalence N := kernelEquivalence e

example : IsColimit (Cofork.ofπ successorImageKernel.projection
    successorImageKernel.condition) := successorImageKernel.quotientIsColimit

example : IsRegularEpi (embedding.map e) := inferInstance

example : Nonempty (successorImageKernel.quotient ≅ quotientObject (Assembly.image s)) :=
  ⟨coverQuotientIso e (cover_toImage s)⟩

-- The comparison commutes with the actual quotient projection.
example : successorImageKernel.projection ≫
    (coverQuotientIso e (cover_toImage s)).hom = embedding.map e :=
  coverQuotientIso_fac e (cover_toImage s)

example : HasFiniteLimits NativeExactCompletion.{v} := inferInstance

example : Regular NativeExactCompletion.{v} := inferInstance

example : ExactCategory NativeExactCompletion.{v} := inferInstance

example : IsRegularFunctor (embedding : NativeAssembly.{v} ⥤ NativeExactCompletion.{v}) :=
  inferInstance

example (X : NativeExactCompletion.{v}) :
    Nonempty (RealizabilityObject.AssemblyPresentation X) :=
  RealizabilityObject.exists_assembly_presentation X

example {R X : NativeExactCompletion.{v}} (a b : R ⟶ X) [IsEquivalenceRelation a b] :
    IsEffectiveEquivalenceRelation a b := inferInstance

-- Extending the embedding itself recovers the identity on the exact completion.
example : 𝟭 NativeExactCompletion.{v} ≅ RealizabilityObject.extension
    (embedding : NativeAssembly.{v} ⥤ NativeExactCompletion.{v}) :=
  RealizabilityObject.regularExtensionIso _ (Functor.rightUnitor _)

section UniversalProperty

variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : NativeAssembly.{v} ⥤ D) [IsRegularFunctor F]

example : IsRegularFunctor (RealizabilityObject.extension F) := inferInstance

example : PreservesFiniteLimits (RealizabilityObject.extension F) := inferInstance

example : embedding ⋙ RealizabilityObject.extension F ≅ F :=
  RealizabilityObject.extensionEmbeddingIso F

example (G : NativeExactCompletion.{v} ⥤ D) [IsRegularFunctor G]
    (ε : embedding ⋙ G ≅ F) :
    ∃! i : G ≅ RealizabilityObject.extension F,
      ∀ B : NativeAssembly.{v}, i.hom.app (quotientObject B) ≫
        (RealizabilityObject.extensionEmbeddingIso F).hom.app B = ε.hom.app B :=
  ⟨RealizabilityObject.regularExtensionIso F ε,
    RealizabilityObject.regularExtensionIso_compatible F ε,
    fun i hi => RealizabilityObject.regularExtensionIso_unique F ε i hi⟩

example (G H : NativeExactCompletion.{v} ⥤ D) [IsRegularFunctor G] [IsRegularFunctor H] :
    (G ⟶ H) ≃ (embedding ⋙ G ⟶ embedding ⋙ H) :=
  RealizabilityObject.restrictionNatTransEquiv

end UniversalProperty

end

end EffectiveTopos.ExactCompletionExamples
