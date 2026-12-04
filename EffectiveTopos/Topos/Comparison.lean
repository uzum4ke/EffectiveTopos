module

public import EffectiveTopos.Assemblies.Comparison
public import EffectiveTopos.ExactCompletion.Comparison
public import EffectiveTopos.Topos.CartesianClosed
public import EffectiveTopos.Topos.Classifier
public import EffectiveTopos.Topos.NaturalNumbers
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Equivalence of the native and reference realizability toposes

The regular assembly equivalence extends to an equivalence of exact completions.
Both embedding squares commute up to specified natural isomorphisms. Finite
limits and exponential comparison maps are preserved; transported classifiers
are identified with the chosen reference classifier, including characteristic maps.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

def nativeReferenceEquivalence : NativeExactCompletion.{v} ≌ ReferenceExactCompletion.{v} :=
  RealizabilityObject.completionEquivalence Assembly.nativeReferenceEquivalence

instance : IsRegularFunctor nativeReferenceEquivalence.{v}.functor := by
  change IsRegularFunctor
    (RealizabilityObject.completionEquivalence Assembly.nativeReferenceEquivalence).functor
  infer_instance

instance : IsRegularFunctor nativeReferenceEquivalence.{v}.inverse := by
  change IsRegularFunctor
    (RealizabilityObject.completionEquivalence Assembly.nativeReferenceEquivalence).inverse
  infer_instance

def nativeReferenceEmbeddingIso :
    (Assembly.embedding : NativeAssembly.{v} ⥤ NativeExactCompletion.{v}) ⋙
        nativeReferenceEquivalence.functor ≅
      Assembly.nativeReferenceEquivalence.functor ⋙ Assembly.embedding :=
  RealizabilityObject.completionEquivalenceEmbeddingIso Assembly.nativeReferenceEquivalence

def referenceNativeEmbeddingIso :
    (Assembly.embedding : ReferenceAssembly.{v} ⥤ ReferenceExactCompletion.{v}) ⋙
        nativeReferenceEquivalence.inverse ≅
      Assembly.nativeReferenceEquivalence.inverse ⋙ Assembly.embedding :=
  RealizabilityObject.completionEquivalenceInverseEmbeddingIso Assembly.nativeReferenceEquivalence

theorem nativeReferenceEmbedding_naturality {X Y : NativeAssembly.{v}} (f : X ⟶ Y) :
    nativeReferenceEquivalence.functor.map (Assembly.quotientMap f) ≫
        nativeReferenceEmbeddingIso.hom.app Y =
      nativeReferenceEmbeddingIso.hom.app X ≫
        Assembly.quotientMap (Assembly.nativeReferenceEquivalence.functor.map f) :=
  nativeReferenceEmbeddingIso.hom.naturality f

instance : MonoidalClosedFunctor nativeReferenceEquivalence.{v}.functor :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts _
    nativeReferenceEquivalence.symm.toAdjunction

instance : MonoidalClosedFunctor nativeReferenceEquivalence.{v}.inverse :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts _
    nativeReferenceEquivalence.toAdjunction

def nativeReferenceExponentialIso (X Y : NativeExactCompletion.{v}) :
    nativeReferenceEquivalence.functor.obj ((ihom X).obj Y) ≅
      (ihom (nativeReferenceEquivalence.functor.obj X)).obj
        (nativeReferenceEquivalence.functor.obj Y) :=
  asIso ((expComparison nativeReferenceEquivalence.functor X).app Y)

theorem nativeReferenceExponentialIso_evaluation (X Y : NativeExactCompletion.{v}) :
    nativeReferenceEquivalence.functor.obj X ◁ (nativeReferenceExponentialIso X Y).hom ≫
        (ihom.ev (nativeReferenceEquivalence.functor.obj X)).app
          (nativeReferenceEquivalence.functor.obj Y) =
      inv (CartesianMonoidalCategory.prodComparison nativeReferenceEquivalence.functor _ _) ≫
        nativeReferenceEquivalence.functor.map ((ihom.ev X).app Y) :=
  expComparison_ev nativeReferenceEquivalence.functor X Y

def nativeReferenceClassifier : Subobject.Classifier ReferenceExactCompletion.{v} :=
  RealizabilityObject.subobjectClassifier.ofEquivalence nativeReferenceEquivalence

def nativeReferenceClassifierIso :
    nativeReferenceEquivalence.functor.obj
        (RealizabilityObject.truthValues.{0, v} TuringMachine.nativeAlgebra) ≅
      RealizabilityObject.truthValues.{0, v} Kleene.algebra :=
  nativeReferenceClassifier.uniqueUpToIso RealizabilityObject.subobjectClassifier

theorem nativeReferenceClassifierIso_truth :
    nativeReferenceEquivalence.{v}.functor.map RealizabilityObject.subobjectClassifier.truth ≫
        nativeReferenceClassifierIso.hom =
      RealizabilityObject.subobjectClassifier.χ₀ _ ≫
        RealizabilityObject.subobjectClassifier.truth :=
  Subobject.Classifier.truth_comp_hom (𝒞₁ := nativeReferenceClassifier)
    (𝒞₂ := RealizabilityObject.subobjectClassifier)

theorem nativeReferenceClassifierIso_characteristic {U X : NativeExactCompletion.{v}}
    (m : U ⟶ X) [Mono m] :
    nativeReferenceEquivalence.functor.map (RealizabilityObject.subobjectClassifier.χ m) ≫
        nativeReferenceClassifierIso.hom =
      RealizabilityObject.subobjectClassifier.χ (nativeReferenceEquivalence.functor.map m) :=
  RealizabilityObject.subobjectClassifier.uniq _
    (((RealizabilityObject.subobjectClassifier.isPullback m).map
      nativeReferenceEquivalence.functor).paste_vert
        (RealizabilityObject.subobjectClassifier.isPullback
          (nativeReferenceEquivalence.functor.map RealizabilityObject.subobjectClassifier.truth)))

end

end EffectiveTopos
