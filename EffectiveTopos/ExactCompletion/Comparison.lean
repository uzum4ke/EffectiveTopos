module

public import EffectiveTopos.ExactCompletion.Universal

/-!
# Extending equivalences of assembly categories

The exact/regular completion universal property extends a regular assembly
equivalence to an equivalence of completions. The inverse laws descend from
the assembly inverse laws, with explicit natural compatibility isomorphisms
for both assembly embeddings.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {A : Type u} {p q : PartialCombinatoryAlgebra A}
variable (e : Assembly.{u, v} p ≌ Assembly.{u, v} q)
variable [IsRegularFunctor e.functor] [IsRegularFunctor e.inverse]

noncomputable section

local instance : IsRegularFunctor e.symm.functor := by
  change IsRegularFunctor e.inverse
  infer_instance

local instance : IsRegularFunctor e.symm.inverse := by
  change IsRegularFunctor e.functor
  infer_instance

def comparisonExtension : RealizabilityObject.{u, v} p ⥤ RealizabilityObject.{u, v} q :=
  extension (e.functor ⋙ Assembly.embedding)

instance : IsRegularFunctor (comparisonExtension e) := by
  unfold comparisonExtension
  infer_instance

def comparisonExtensionEmbeddingIso :
    Assembly.embedding ⋙ comparisonExtension e ≅ e.functor ⋙ Assembly.embedding :=
  extensionEmbeddingIso (e.functor ⋙ Assembly.embedding)

def comparisonExtensionRoundTrip :
    comparisonExtension e ⋙ comparisonExtension e.symm ≅ 𝟭 (RealizabilityObject.{u, v} p) :=
  descendNatIso (
    (Functor.associator Assembly.embedding (comparisonExtension e)
      (comparisonExtension e.symm)).symm ≪≫
    isoWhiskerRight (comparisonExtensionEmbeddingIso e) (comparisonExtension e.symm) ≪≫
    Functor.associator e.functor Assembly.embedding (comparisonExtension e.symm) ≪≫
    isoWhiskerLeft e.functor (comparisonExtensionEmbeddingIso e.symm) ≪≫
    (Functor.associator e.functor e.inverse Assembly.embedding).symm ≪≫
    isoWhiskerRight e.unitIso.symm Assembly.embedding ≪≫
    Functor.leftUnitor Assembly.embedding ≪≫ (Functor.rightUnitor Assembly.embedding).symm)

/-- Equivalent assembly presentations have equivalent exact/regular completions. -/
def completionEquivalence : RealizabilityObject.{u, v} p ≌ RealizabilityObject.{u, v} q :=
  CategoryTheory.Equivalence.mk (comparisonExtension e) (comparisonExtension e.symm)
    (comparisonExtensionRoundTrip e).symm (comparisonExtensionRoundTrip e.symm)

instance : IsRegularFunctor (completionEquivalence e).functor := by
  change IsRegularFunctor (comparisonExtension e)
  infer_instance

instance : IsRegularFunctor (completionEquivalence e).inverse := by
  change IsRegularFunctor (comparisonExtension e.symm)
  infer_instance

def completionEquivalenceEmbeddingIso :
    Assembly.embedding ⋙ (completionEquivalence e).functor ≅ e.functor ⋙ Assembly.embedding :=
  comparisonExtensionEmbeddingIso e

def completionEquivalenceInverseEmbeddingIso :
    Assembly.embedding ⋙ (completionEquivalence e).inverse ≅ e.inverse ⋙ Assembly.embedding :=
  comparisonExtensionEmbeddingIso e.symm

end

end EffectiveTopos.RealizabilityObject
