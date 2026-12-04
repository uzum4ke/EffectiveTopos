module

public import EffectiveTopos.Assemblies
public import EffectiveTopos.Assemblies.Partitioned
public import EffectiveTopos.Topos.NaturalNumbersObject

/-!
# The numerical natural numbers object of native assemblies

Primitive recursion of trackers is compiled to the original finite-table
machine model. Both recursion equations and uniqueness are proved.
-/

@[expose] public section

universe v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

abbrev naturalNumbers : NativeAssembly.{v} where
  Carrier := ULift.{v} ℕ
  realizes a n := a = n.down
  inhabited n := ⟨n.down, rfl⟩

instance : IsPartitioned naturalNumbers.{v} where
  unique_realizer _ _ _ h k := h.trans k.symm

def naturalZero : partitionedUnit PCA ⟶ naturalNumbers.{v} := const _ (ULift.up 0)

def naturalSucc : naturalNumbers.{v} ⟶ naturalNumbers.{v} where
  toFun n := ULift.up (n.down + 1)
  tracked := by
    obtain ⟨r, hr⟩ := TuringMachine.exists_total_native_index_of_reverse
      TuringMachine.reverseCompilerExists Computable.succ
    refine ⟨r, fun a n h => ⟨n.down + 1, ?_, rfl⟩⟩
    change a = n.down at h
    subst a
    rw [TuringMachine.nativeAlgebra_app]
    exact Part.eq_some_iff.mp (hr n.down)

def iterateRealizer (r a : ℕ) : ℕ → Part ℕ
  | 0 => Part.some a
  | n + 1 => (iterateRealizer r a n).bind (TuringMachine.nativeAlgebra.app r)

theorem iterateRealizer_partrec (r a : ℕ) : Partrec (iterateRealizer r a) := by
  have hs : Partrec fun z : ℕ × (ℕ × ℕ) => TuringMachine.nativeAlgebra.app r z.2.2 := by
    rw [TuringMachine.nativeAlgebra_app]
    exact TuringMachine.universal_partrec.comp (Computable.const r)
      (Computable.snd.comp Computable.snd)
  exact (Partrec.nat_rec Computable.id (Computable.const a).partrec hs.to₂).of_eq
    (fun n => by
      change Nat.rec (motive := fun _ => Part ℕ) (Part.some a)
        (fun _ ih => ih.bind (TuringMachine.nativeAlgebra.app r)) n = _
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun v => v.bind (TuringMachine.nativeAlgebra.app r)) ih)

def recurseValue {X : NativeAssembly.{v}} (s : X ⟶ X) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => s (recurseValue s x n)

theorem recurseValue_realizes {X : NativeAssembly.{v}} (s : X ⟶ X) (x : X)
    (a r : ℕ) (ha : X.realizes a x) (hr : Tracks r s) (n : ℕ) :
    ∃ b, b ∈ iterateRealizer r a n ∧ X.realizes b (recurseValue s x n) := by
  induction n with
  | zero => exact ⟨a, by simp [iterateRealizer], ha⟩
  | succ n ih =>
    obtain ⟨b, hb, hbx⟩ := ih
    obtain ⟨c, hc, hcx⟩ := hr b _ hbx
    exact ⟨c, Part.mem_bind hb hc, hcx⟩

def naturalRec {X : NativeAssembly.{v}} (z : partitionedUnit PCA ⟶ X) (s : X ⟶ X) :
    naturalNumbers.{v} ⟶ X where
  toFun n := recurseValue s (z PUnit.unit) n.down
  tracked := by
    obtain ⟨a, ha⟩ := X.inhabited (z PUnit.unit)
    obtain ⟨r, hr⟩ := s.tracked
    obtain ⟨e, he⟩ := TuringMachine.exists_native_index
      (Partrec.nat_iff.mp (iterateRealizer_partrec r a))
    refine ⟨e, fun b n hb => ?_⟩
    obtain ⟨c, hc, hcx⟩ := recurseValue_realizes s (z PUnit.unit) a r ha hr n.down
    change b = n.down at hb
    subst b
    exact ⟨c, by rw [TuringMachine.nativeAlgebra_app, he]; exact hc, hcx⟩

theorem naturalRec_zero {X : NativeAssembly.{v}} (z : partitionedUnit PCA ⟶ X) (s : X ⟶ X) :
    naturalZero ≫ naturalRec z s = z := Hom.ext fun x => by cases x; rfl

theorem naturalRec_succ {X : NativeAssembly.{v}} (z : partitionedUnit PCA ⟶ X) (s : X ⟶ X) :
    naturalSucc ≫ naturalRec z s = naturalRec z s ≫ s := Hom.ext fun _ => rfl

theorem naturalRec_unique {X : NativeAssembly.{v}} (z : partitionedUnit PCA ⟶ X) (s : X ⟶ X)
    (f : naturalNumbers.{v} ⟶ X) (hz : naturalZero ≫ f = z)
    (hs : naturalSucc ≫ f = f ≫ s) : f = naturalRec z s := by
  apply Hom.ext
  rintro ⟨n⟩
  induction n with
  | zero => exact congrArg (fun k => k PUnit.unit) hz
  | succ n ih =>
    exact (congrArg (fun k => k (ULift.up n)) hs).trans (congrArg s ih)

theorem naturalNumbers_isNNO :
    IsNaturalNumbersObject (partitionedUnitIsTerminal (p := PCA))
      naturalZero.{v} naturalSucc.{v} where
  recursion _X z s := ⟨naturalRec z s, ⟨naturalRec_zero z s, naturalRec_succ z s⟩,
    fun f hf => naturalRec_unique z s f hf.1 hf.2⟩

def naturalNumbersObject : NaturalNumbersObject NativeAssembly.{v} where
  one := partitionedUnit PCA
  isTerminal := partitionedUnitIsTerminal
  N := naturalNumbers
  zero := naturalZero
  succ := naturalSucc
  isNaturalNumbersObject := naturalNumbers_isNNO

instance : HasNaturalNumbersObject NativeAssembly.{v} := ⟨⟨naturalNumbersObject⟩⟩

end

end EffectiveTopos.Assembly
