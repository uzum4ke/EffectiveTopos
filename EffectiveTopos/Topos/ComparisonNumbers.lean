module

public import EffectiveTopos.Topos.Comparison
public import EffectiveTopos.Topos.NaturalNumbersTransport

/-!
# The numerical objects under the native/reference equivalence

The reference numerical assembly has the same carrier and numeral realizers
as the native one. The completion equivalence identifies their embeddings,
including zero and successor. Transport supplies the full reference NNO
universal property, for arbitrary reference quotient objects.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev referenceNaturalNumbers : ReferenceAssembly.{v} :=
  nativeReferenceEquivalence.functor.obj naturalNumbers

theorem referenceNaturalNumbers_realizes (a : ℕ) (n : ULift.{v} ℕ) :
    referenceNaturalNumbers.realizes a n ↔ a = n.down := Iff.rfl

def referenceNaturalNumbersObject : NaturalNumbersObject ReferenceAssembly.{v} :=
  naturalNumbersObject.mapEquivalence nativeReferenceEquivalence

instance : HasNaturalNumbersObject ReferenceAssembly.{v} := ⟨⟨referenceNaturalNumbersObject⟩⟩

def referenceUnitIso :
    nativeReferenceEquivalence.{v}.functor.obj (partitionedUnit TuringMachine.nativeAlgebra) ≅
      partitionedUnit Kleene.algebra :=
  (IsNaturalNumbersObject.mapTerminal nativeReferenceEquivalence partitionedUnitIsTerminal)
    |>.uniqueUpToIso partitionedUnitIsTerminal

end

end EffectiveTopos.Assembly

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev referenceNaturalNumbers : ReferenceExactCompletion.{v} :=
  Assembly.quotientObject Assembly.referenceNaturalNumbers

abbrev referenceNaturalOne : ReferenceExactCompletion.{v} :=
  Assembly.quotientObject (Assembly.partitionedUnit Kleene.algebra)

def referenceNaturalZero : referenceNaturalOne.{v} ⟶ referenceNaturalNumbers.{v} :=
  Assembly.quotientMap (Assembly.const _ (ULift.up 0))

def referenceNaturalSucc : referenceNaturalNumbers.{v} ⟶ referenceNaturalNumbers.{v} :=
  Assembly.quotientMap (Assembly.nativeReferenceEquivalence.functor.map Assembly.naturalSucc)

def nativeReferenceNumbersIso :
    nativeReferenceEquivalence.{v}.functor.obj naturalNumbers.{v} ≅ referenceNaturalNumbers.{v} :=
  nativeReferenceEmbeddingIso.app Assembly.naturalNumbers

def nativeReferenceOneIso :
    nativeReferenceEquivalence.{v}.functor.obj naturalOne.{v} ≅ referenceNaturalOne.{v} :=
  nativeReferenceEmbeddingIso.app (Assembly.partitionedUnit TuringMachine.nativeAlgebra) ≪≫
    Assembly.embedding.mapIso Assembly.referenceUnitIso

theorem nativeReferenceNumbersIso_zero :
    nativeReferenceEquivalence.{v}.functor.map naturalZero ≫ nativeReferenceNumbersIso.hom =
      nativeReferenceOneIso.hom ≫ referenceNaturalZero := by
  change nativeReferenceEquivalence.functor.map (Assembly.quotientMap Assembly.naturalZero) ≫
    nativeReferenceEmbeddingIso.hom.app Assembly.naturalNumbers = _
  rw [nativeReferenceEmbedding_naturality]
  change nativeReferenceEmbeddingIso.hom.app _ ≫ Assembly.embedding.map
      (Assembly.nativeReferenceEquivalence.functor.map Assembly.naturalZero) =
    (nativeReferenceEmbeddingIso.hom.app _ ≫ Assembly.embedding.map Assembly.referenceUnitIso.hom) ≫
      Assembly.embedding.map (Assembly.const _ (ULift.up 0))
  rw [Category.assoc, ← Assembly.embedding.map_comp]
  exact congrArg (fun f => nativeReferenceEmbeddingIso.hom.app _ ≫ Assembly.embedding.map f)
    (Assembly.Hom.ext fun _ => rfl)

theorem nativeReferenceNumbersIso_succ :
    nativeReferenceEquivalence.{v}.functor.map naturalSucc ≫ nativeReferenceNumbersIso.hom =
      nativeReferenceNumbersIso.hom ≫ referenceNaturalSucc :=
  nativeReferenceEmbedding_naturality Assembly.naturalSucc

def transportedReferenceNNO : NaturalNumbersObject ReferenceExactCompletion.{v} :=
  (naturalNumbersObject.mapEquivalence nativeReferenceEquivalence).ofIso
    nativeReferenceOneIso nativeReferenceNumbersIso

def referenceNaturalOneIsTerminal : IsTerminal referenceNaturalOne.{v} :=
  transportedReferenceNNO.isTerminal

theorem referenceNaturalNumbers_isNNO :
    IsNaturalNumbersObject referenceNaturalOneIsTerminal
      referenceNaturalZero.{v} referenceNaturalSucc.{v} := by
  have h := transportedReferenceNNO.{v}.isNaturalNumbersObject
  change IsNaturalNumbersObject referenceNaturalOneIsTerminal
    (nativeReferenceOneIso.inv ≫ nativeReferenceEquivalence.functor.map naturalZero ≫
      nativeReferenceNumbersIso.hom)
    (nativeReferenceNumbersIso.inv ≫ nativeReferenceEquivalence.functor.map naturalSucc ≫
      nativeReferenceNumbersIso.hom) at h
  rw [nativeReferenceNumbersIso_zero, nativeReferenceNumbersIso_succ] at h
  simpa only [Iso.inv_hom_id_assoc] using h

def referenceNaturalNumbersObject : NaturalNumbersObject ReferenceExactCompletion.{v} where
  one := referenceNaturalOne
  isTerminal := referenceNaturalOneIsTerminal
  N := referenceNaturalNumbers
  zero := referenceNaturalZero
  succ := referenceNaturalSucc
  isNaturalNumbersObject := referenceNaturalNumbers_isNNO

instance : HasNaturalNumbersObject ReferenceExactCompletion.{v} :=
  ⟨⟨referenceNaturalNumbersObject⟩⟩

end

end EffectiveTopos.RealizabilityObject
