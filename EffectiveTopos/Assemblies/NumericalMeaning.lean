module

public import EffectiveTopos.Assemblies.NaturalNumbers
public import EffectiveTopos.Assemblies.Exponentials
public import EffectiveTopos.Computability.TotalFunctions

/-!
# The computational meaning of numerical assemblies

Numerical morphisms are exactly total computable functions. The tracked-function
assembly is isomorphic to the assembly whose realizers are native machine indices.
-/

@[expose] public section

universe v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

def numericalFunction (f : naturalNumbers.{v} ⟶ naturalNumbers.{v}) (n : ℕ) : ℕ :=
  (f (ULift.up n)).down

theorem tracks_numerical_iff (r : ℕ) (f : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    Tracks r f ↔ ∀ n, TuringMachine.universal r n = Part.some (numericalFunction f n) := by
  constructor
  · intro h n
    obtain ⟨b, hb, he⟩ := h n (ULift.up n) rfl
    change b = numericalFunction f n at he
    subst b
    exact Part.eq_some_iff.mpr (by simpa only [TuringMachine.nativeAlgebra_app] using hb)
  · intro h a n ha
    change a = n.down at ha
    subst a
    exact ⟨numericalFunction f n.down,
      by rw [TuringMachine.nativeAlgebra_app]; exact Part.eq_some_iff.mp (h n.down), rfl⟩

theorem numericalFunction_computable (f : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    Computable (numericalFunction f) :=
  (TotalComputableFunction.computable_iff_native_index _).mpr
    (f.tracked.imp (fun _ hr => (tracks_numerical_iff _ f).mp hr))

/-- A computable numerical function, lifted to any carrier universe. -/
def numericalMap (f : TotalComputableFunction) : naturalNumbers.{v} ⟶ naturalNumbers.{v} where
  toFun n := ULift.up (f n.down)
  tracked := by
    refine ⟨f.nativeIndex, fun a n ha => ?_⟩
    change a = n.down at ha
    subst a
    refine ⟨f n.down, ?_, rfl⟩
    rw [TuringMachine.nativeAlgebra_app]
    exact Part.eq_some_iff.mp (f.nativeIndex_spec n.down)

@[simp] theorem numericalMap_apply (f : TotalComputableFunction) (n : ℕ) :
    numericalMap f (ULift.up n : naturalNumbers.{v}) = ULift.up (f n) := rfl

/-- The exact correspondence between numerical assembly morphisms and total
computable functions. Trackers are forgotten, rather than identified with functions. -/
def numericalHomEquiv :
    (naturalNumbers.{v} ⟶ naturalNumbers.{v}) ≃ TotalComputableFunction where
  toFun f := ⟨numericalFunction f, numericalFunction_computable f⟩
  invFun := numericalMap
  left_inv _ := Hom.ext fun n => by cases n; rfl
  right_inv _ := TotalComputableFunction.ext fun _ => rfl

@[simp] theorem numericalHomEquiv_id :
    numericalHomEquiv (𝟙 naturalNumbers.{v}) = TotalComputableFunction.id := rfl

@[simp] theorem numericalHomEquiv_comp (f g : naturalNumbers.{v} ⟶ naturalNumbers.{v}) :
    numericalHomEquiv (f ≫ g) =
      TotalComputableFunction.comp (numericalHomEquiv f) (numericalHomEquiv g) := rfl

abbrev computableFunctions : NativeAssembly.{v} where
  Carrier := ULift.{v} TotalComputableFunction
  realizes r f := ∀ n, TuringMachine.universal r n = Part.some (f.down n)
  inhabited f := ⟨f.down.nativeIndex, f.down.nativeIndex_spec⟩

/-- The realizers in the numerical function assembly are exactly native indices. -/
theorem computableFunctions_realizes (e : ℕ) (f : TotalComputableFunction) :
    computableFunctions.{v}.realizes e (ULift.up f) ↔
      ∀ n, TuringMachine.universal e n = Part.some (f n) := Iff.rfl

def computableFunctionsIso :
    computableFunctions.{v} ≅ exponential naturalNumbers.{v} naturalNumbers.{v} where
  hom := {
    toFun f := numericalMap f.down
    tracked := ⟨(PCA).identity, fun a f ha => ⟨a, by simp,
      (tracks_numerical_iff a _).mpr ha⟩⟩ }
  inv := {
    toFun f := ULift.up (numericalHomEquiv f)
    tracked := ⟨(PCA).identity, fun a f ha => ⟨a, by simp,
      (tracks_numerical_iff a f).mp ha⟩⟩ }
  hom_inv_id := Hom.ext fun f => by
    apply ULift.ext
    exact numericalHomEquiv.apply_symm_apply f.down
  inv_hom_id := Hom.ext fun f => numericalHomEquiv.symm_apply_apply f

/-- Evaluation of a computable function is tracked uniformly in its index and input. -/
def computableEvaluation : product computableFunctions.{v} naturalNumbers.{v} ⟶ naturalNumbers :=
  pairLift (fst _ _ ≫ computableFunctionsIso.hom) (snd _ _) ≫ evaluation _ _

@[simp] theorem computableEvaluation_apply (f : TotalComputableFunction) (n : ℕ) :
    computableEvaluation ((ULift.up f, ULift.up n) :
      product computableFunctions.{v} naturalNumbers.{v}) = ULift.up (f n) := rfl

end

end EffectiveTopos.Assembly
