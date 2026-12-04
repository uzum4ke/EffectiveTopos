module

public import EffectiveTopos.Computability.NativeBooleans
public import EffectiveTopos.Realizability.LogicPrograms

/-!
# Uniform search for a positive numerical decision

The search runs the supplied decision program on successive natural numbers.
It returns the payload of the first positive Boolean tag. Termination is proved
only under the existence premise; the search does not inspect that proof.
Compilation supplies an index in the native finite-table numbering.
-/

@[expose] public section

universe v

namespace EffectiveTopos.Realizability

open Computability

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

theorem native_kApply_computable : Computable (PCA).kApply := by
  apply (TuringMachine.universal_partrec.comp (Computable.const (PCA).k) Computable.id).of_eq_tot
  intro a
  rw [← TuringMachine.nativeAlgebra_app, (PCA).kApply_spec]
  simp

theorem native_sApply_computable : Computable₂ (PCA).sApply := by
  have h : Partrec fun x : ℕ × ℕ =>
      ((PCA).app (PCA).s x.1).bind (fun t => (PCA).app t x.2) := by
    simp only [TuringMachine.nativeAlgebra_app]
    exact (TuringMachine.universal_partrec.comp (Computable.const (PCA).s) Computable.fst).bind
      (TuringMachine.universal_partrec.comp Computable.snd (Computable.snd.comp Computable.fst))
  apply h.of_eq_tot
  intro x
  rw [(PCA).sApply_spec]
  simp

theorem native_pair_computable : Computable₂ (PCA).pair :=
  native_sApply_computable.comp
    (native_sApply_computable.comp (Computable.const (PCA).identity)
      (native_kApply_computable.comp Computable.fst))
    (native_kApply_computable.comp Computable.snd)

def decisionTest (d a n : ℕ) : Part Bool :=
  ((PCA).app d ((PCA).pair a n)).bind fun q =>
    ((PCA).app (PCA).first q).map fun tag => decide (tag = (PCA).k)

def decisionSearch (d a : ℕ) : Part ℕ :=
  (Nat.rfind (decisionTest d a)).bind fun n =>
    ((PCA).app d ((PCA).pair a n)).bind ((PCA).app (PCA).second)

theorem decisionTest_partrec : Partrec fun x : (ℕ × ℕ) × ℕ =>
    decisionTest x.1.1 x.1.2 x.2 := by
  unfold decisionTest
  have hpair : Computable fun x : (ℕ × ℕ) × ℕ => (PCA).pair x.1.2 x.2 :=
    native_pair_computable.comp (Computable.snd.comp Computable.fst) Computable.snd
  simp only [TuringMachine.nativeAlgebra_app]
  apply (TuringMachine.universal_partrec.comp
    (Computable.fst.comp Computable.fst) hpair).bind
  apply (TuringMachine.universal_partrec.comp (Computable.const (PCA).first) Computable.snd).map
  exact Primrec.beq.to_comp.comp Computable.snd (Computable.const (PCA).k)

theorem decisionSearch_partrec : Partrec fun x : ℕ × ℕ => decisionSearch x.1 x.2 := by
  unfold decisionSearch
  apply (Partrec.rfind decisionTest_partrec.to₂).bind
  simp only [TuringMachine.nativeAlgebra_app]
  apply (TuringMachine.universal_partrec.comp
    (Computable.fst.comp Computable.fst)
    (native_pair_computable.comp (Computable.snd.comp Computable.fst) Computable.snd)).bind
  exact TuringMachine.universal_partrec.comp (Computable.const (PCA).second) Computable.snd

theorem decisionSearch_correct {I : Type v} (E P : Predicate (A := ℕ) (I × ℕ))
    (d a : ℕ) (x : I)
    (hd : ∀ n, ∃ q, q ∈ (PCA).app d ((PCA).pair a n) ∧
      joinPred PCA P (meet PCA E (impPred PCA P botPred)) q (x, n))
    (hne : ∃ n b, P b (x, n)) :
    ∃ b, b ∈ decisionSearch d a ∧ ∃ n, P b (x, n) := by
  have hneg {n q} (hq : meet PCA E (impPred PCA P botPred) q (x, n)) :
      ¬ ∃ b, P b (x, n) := by
    rintro ⟨b, hb⟩
    obtain ⟨c, e, _, _, he⟩ := hq
    obtain ⟨_, _, hbot⟩ := he b hb
    exact hbot
  have htotal (n : ℕ) : (decisionTest d a n).Dom := by
    obtain ⟨q, hq, hdec⟩ := hd n
    rcases hdec with ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩
    · exact Part.dom_iff_mem.mpr ⟨true, Part.mem_bind hq
        (by simp [(PCA).first_pair])⟩
    · exact Part.dom_iff_mem.mpr ⟨false, Part.mem_bind hq
        (by simp [(PCA).first_pair, TuringMachine.native_booleans_distinct.symm])⟩
  have hpositive : ∃ n, true ∈ decisionTest d a n := by
    obtain ⟨n, b, hb⟩ := hne
    obtain ⟨q, hq, hdec⟩ := hd n
    rcases hdec with ⟨c, rfl, hc⟩ | ⟨c, _, hc⟩
    · exact ⟨n, Part.mem_bind hq (by simp [(PCA).first_pair])⟩
    · exact False.elim (hneg hc ⟨b, hb⟩)
  have hdom : (Nat.rfind (decisionTest d a)).Dom :=
    Nat.rfind_dom.mpr (by obtain ⟨n, hn⟩ := hpositive; exact ⟨n, hn, fun {m} _ => htotal m⟩)
  obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp hdom
  have ht := Nat.rfind_spec hn
  obtain ⟨q, hq, hdec⟩ := hd n
  rcases hdec with ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩
  · exact ⟨b, Part.mem_bind hn (Part.mem_bind hq (by simp)), n, hb⟩
  · have hf : false ∈ decisionTest d a n := Part.mem_bind hq
      (by simp [(PCA).first_pair, TuringMachine.native_booleans_distinct.symm])
    exact False.elim (Bool.false_ne_true (Part.mem_unique hf ht))

end

end EffectiveTopos.Realizability
