module

public import EffectiveTopos.Topos.NaturalNumbers
public import EffectiveTopos.Topos.AssemblyExponentials
public import EffectiveTopos.Assemblies.NumericalMeaning

/-!
# The computational meaning of the effective topos

The global elements of the numerical object are natural numbers. Its endomorphisms
are precisely total computable functions, with the usual identity and composition.
Its exponential is the embedded assembly of computable functions whose realizers
are native program indices. All statements hold in every carrier universe.

These are external correspondences. Internal Church's Thesis additionally requires
a uniform interpretation of its quantified formula, supplied in `ChurchThesis.lean`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

/-- Every categorical numerical map has a unique underlying total computable function. -/
def numericalHomEquiv : (naturalNumbers.{v} ⟶ naturalNumbers.{v}) ≃ TotalComputableFunction :=
  (Functor.FullyFaithful.ofFullyFaithful Assembly.embedding).homEquiv.symm.trans
    Assembly.numericalHomEquiv

/-- The morphism induced by a total computable numerical function. -/
def numericalMap (f : TotalComputableFunction) : naturalNumbers.{v} ⟶ naturalNumbers.{v} :=
  Assembly.quotientMap (Assembly.numericalMap f)

@[simp] theorem numericalHomEquiv_quotientMap
    (f : Assembly.naturalNumbers.{v} ⟶ Assembly.naturalNumbers.{v}) :
    numericalHomEquiv (Assembly.quotientMap f) = Assembly.numericalHomEquiv f := by
  change Assembly.numericalHomEquiv (Assembly.embedding.preimage (Assembly.embedding.map f)) = _
  rw [Assembly.embedding.preimage_map]

@[simp] theorem numericalHomEquiv_numericalMap (f : TotalComputableFunction) :
    numericalHomEquiv (numericalMap.{v} f) = f := numericalHomEquiv.apply_symm_apply f

@[simp] theorem numericalMap_numericalHomEquiv (f : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    numericalMap (numericalHomEquiv f) = f := numericalHomEquiv.symm_apply_apply f

@[simp] theorem numericalHomEquiv_id :
    numericalHomEquiv (𝟙 naturalNumbers.{v}) = TotalComputableFunction.id := by
  change Assembly.numericalHomEquiv
    (Assembly.embedding.preimage (𝟙 (Assembly.embedding.obj Assembly.naturalNumbers))) = _
  rw [Assembly.embedding.preimage_id]
  rfl

@[simp] theorem numericalHomEquiv_comp (f g : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    numericalHomEquiv (f ≫ g) =
      TotalComputableFunction.comp (numericalHomEquiv f) (numericalHomEquiv g) := by
  change Assembly.numericalHomEquiv (Assembly.embedding.preimage (f ≫ g)) = _
  rw [Assembly.embedding.preimage_comp]
  rfl

@[simp] theorem numericalMap_id : numericalMap.{v} TotalComputableFunction.id = 𝟙 _ := by
  apply numericalHomEquiv.injective
  simp

@[simp] theorem numericalMap_comp (f g : TotalComputableFunction) :
    numericalMap.{v} f ≫ numericalMap g = numericalMap (f.comp g) := by
  apply numericalHomEquiv.injective
  simp

/-- The global point corresponding to an ordinary natural number. -/
def naturalPoint (n : ℕ) : naturalOne.{v} ⟶ naturalNumbers.{v} :=
  Assembly.quotientMap (Assembly.const _ (ULift.up n))

/-- Global elements, using the terminal object of the NNO presentation. -/
def naturalPointsEquiv : (naturalOne.{v} ⟶ naturalNumbers.{v}) ≃ ℕ :=
  (Assembly.embeddedElementEquiv Assembly.naturalNumbers).trans Equiv.ulift

@[simp] theorem naturalPointsEquiv_symm (n : ℕ) :
    naturalPointsEquiv.symm n = naturalPoint.{v} n := rfl

@[simp] theorem naturalPointsEquiv_naturalPoint (n : ℕ) :
    naturalPointsEquiv (naturalPoint.{v} n) = n := naturalPointsEquiv.apply_symm_apply n

theorem naturalPoint_bijective : Function.Bijective (naturalPoint.{v}) :=
  naturalPointsEquiv.symm.bijective

/-- The same statement for mathlib's chosen terminal object. -/
def naturalGlobalElementsEquiv : (⊤_ NativeExactCompletion.{v} ⟶ naturalNumbers.{v}) ≃ ℕ :=
  (CategoryTheory.Limits.terminalIsTerminal.uniqueUpToIso naturalOneIsTerminal).homFromEquiv.trans
    naturalPointsEquiv

/-- The correspondence agrees with evaluating a categorical map on global points. -/
@[simp] theorem naturalPoint_comp (n : ℕ) (f : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    naturalPoint n ≫ f = naturalPoint (numericalHomEquiv f n) := by
  obtain ⟨g, rfl⟩ := Assembly.embedding_full f
  rw [numericalHomEquiv_quotientMap]
  change Assembly.embedding.map (Assembly.const _ (ULift.up n)) ≫ Assembly.embedding.map g =
    Assembly.embedding.map (Assembly.const _ (ULift.up (Assembly.numericalFunction g n)))
  rw [← Assembly.embedding.map_comp]
  apply congrArg Assembly.embedding.map
  exact Assembly.Hom.ext fun _ => rfl

theorem numericalHomEquiv_eq_iff (f : naturalNumbers.{v} ⟶ naturalNumbers.{v})
    (g : TotalComputableFunction) :
    numericalHomEquiv f = g ↔ ∀ n, naturalPoint n ≫ f = naturalPoint (g n) := by
  constructor
  · intro h n
    rw [naturalPoint_comp, h]
  · intro h
    apply TotalComputableFunction.ext
    intro n
    apply naturalPoint_bijective.injective
    exact (naturalPoint_comp n f).symm.trans (h n)

@[simp] theorem naturalZero_eq_naturalPoint : naturalZero.{v} = naturalPoint 0 := rfl

@[simp] theorem numericalHomEquiv_succ :
    numericalHomEquiv naturalSucc.{v} =
      (⟨Nat.succ, Computable.succ⟩ : TotalComputableFunction) := by
  rw [naturalSucc, numericalHomEquiv_quotientMap]
  exact TotalComputableFunction.ext fun _ => rfl

abbrev computableFunctionObject : NativeExactCompletion.{v} :=
  Assembly.quotientObject Assembly.computableFunctions

/-- The numerical exponential is the embedded assembly of native-indexed computable functions. -/
def computableFunctionObjectIso :
    computableFunctionObject.{v} ≅ (ihom naturalNumbers.{v}).obj naturalNumbers.{v} :=
  Assembly.embedding.mapIso Assembly.computableFunctionsIso ≪≫
    Assembly.embeddedExponentialIso Assembly.naturalNumbers Assembly.naturalNumbers

/-- The explicit function assembly has the universal property for every quotient parameter. -/
def numericalExponentialHomEquiv (Z : NativeExactCompletion.{v}) :
    (product Z naturalNumbers ⟶ naturalNumbers) ≃ (Z ⟶ computableFunctionObject) :=
  (Assembly.embeddedExponentialHomEquiv Assembly.naturalNumbers Assembly.naturalNumbers Z).trans
    (Assembly.embedding.mapIso Assembly.computableFunctionsIso).symm.homToEquiv

def computableFunctionPointsEquiv :
    (naturalOne.{v} ⟶ computableFunctionObject.{v}) ≃ TotalComputableFunction :=
  (Assembly.embeddedElementEquiv Assembly.computableFunctions).trans Equiv.ulift

def computableFunctionPoint (f : TotalComputableFunction) :
    naturalOne.{v} ⟶ computableFunctionObject.{v} :=
  Assembly.quotientMap (Assembly.const _ (ULift.up f))

def naturalExponentialPointsEquiv :
    (naturalOne.{v} ⟶ (ihom naturalNumbers.{v}).obj naturalNumbers.{v}) ≃
      TotalComputableFunction :=
  computableFunctionObjectIso.symm.homToEquiv.trans computableFunctionPointsEquiv

def naturalExponentialPoint (f : TotalComputableFunction) :
    naturalOne.{v} ⟶ (ihom naturalNumbers.{v}).obj naturalNumbers.{v} :=
  computableFunctionPoint f ≫ computableFunctionObjectIso.hom

@[simp] theorem naturalExponentialPointsEquiv_symm (f : TotalComputableFunction) :
    naturalExponentialPointsEquiv.symm f = naturalExponentialPoint.{v} f := rfl

@[simp] theorem naturalExponentialPointsEquiv_point (f : TotalComputableFunction) :
    naturalExponentialPointsEquiv (naturalExponentialPoint.{v} f) = f :=
  naturalExponentialPointsEquiv.apply_symm_apply f

@[simp] theorem naturalExponentialPoint_evaluation (f : TotalComputableFunction) (n : ℕ) :
    pairLift (naturalPoint.{v} n) (naturalExponentialPoint f) ≫
        (ihom.ev naturalNumbers).app naturalNumbers = naturalPoint (f n) := by
  have hp : computableFunctionPoint.{v} f ≫
        (Assembly.embedding.mapIso Assembly.computableFunctionsIso).hom =
      Assembly.quotientMap (Assembly.const _ (Assembly.numericalMap.{v} f)) := by
    change Assembly.embedding.map (Assembly.const _ (ULift.up f)) ≫
      Assembly.embedding.map Assembly.computableFunctionsIso.hom = Assembly.embedding.map _
    rw [← Assembly.embedding.map_comp]
    exact congrArg Assembly.embedding.map (Assembly.Hom.ext fun _ => rfl)
  have he : naturalExponentialPoint.{v} f =
      Assembly.quotientMap (Assembly.const _ (Assembly.numericalMap.{v} f)) ≫
        (Assembly.embeddedExponentialIso Assembly.naturalNumbers Assembly.naturalNumbers).hom := by
    change computableFunctionPoint f ≫
        (Assembly.embedding.mapIso Assembly.computableFunctionsIso).hom ≫
        (Assembly.embeddedExponentialIso Assembly.naturalNumbers Assembly.naturalNumbers).hom = _
    rw [← Category.assoc, hp]
  rw [he]
  exact Assembly.embeddedExponentialIso_point_evaluation (Assembly.numericalMap f) (ULift.up n)

def naturalExponentialGlobalElementsEquiv :
    (⊤_ NativeExactCompletion.{v} ⟶ (ihom naturalNumbers.{v}).obj naturalNumbers.{v}) ≃
      TotalComputableFunction :=
  (CategoryTheory.Limits.terminalIsTerminal.uniqueUpToIso naturalOneIsTerminal).homFromEquiv.trans
    naturalExponentialPointsEquiv

end

end EffectiveTopos.RealizabilityObject
