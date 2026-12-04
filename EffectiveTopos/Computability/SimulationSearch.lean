module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Complete
public import EffectiveTopos.Computability.Combinators

/-! # Recovering finite execution witnesses uniformly from terminating application -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace EffectiveTopos.Computability.TuringMachine

noncomputable section

def simulationFuel (e n : ℕ) : Part ℕ :=
  Nat.rfind fun fuel => Part.some (simulate e fuel n).isSome

theorem simulationFuel_partrec : Partrec fun x : ℕ × ℕ => simulationFuel x.1 x.2 := by
  have hargs : Computable fun x : (ℕ × ℕ) × ℕ => (x.1.1, x.2, x.1.2) :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
  have hc := simulate_primrec.to_comp.comp hargs
  exact Partrec.rfind (Primrec.option_isSome.to_comp.comp hc).partrec.to₂

theorem simulationFuel_correct {e n m : ℕ} (hm : m ∈ universal e n) :
    ∃ fuel, fuel ∈ simulationFuel e n ∧ simulate e fuel n = some m := by
  obtain ⟨k, hk⟩ := exists_simulate_iff_mem_universal.mpr hm
  have hdom : (simulationFuel e n).Dom := Nat.rfind_dom.mpr
    ⟨k, by simp [hk], fun {_} _ => Part.some_dom _⟩
  obtain ⟨fuel, hf⟩ := Part.dom_iff_mem.mp hdom
  have ht := Nat.rfind_spec hf
  have his : true = (simulate e fuel n).isSome := by simpa only [Part.mem_some_iff] using ht
  cases hs : simulate e fuel n with
  | none => simp [hs] at his
  | some b =>
    have hb : b ∈ universal e n := exists_simulate_iff_mem_universal.mp ⟨fuel, hs⟩
    have he : b = m := Part.mem_unique hb hm
    exact ⟨fuel, hf, he ▸ hs⟩

local notation "PCA" => nativeAlgebra

/-- Read `(f,e,n)` from its Church-paired context realizer and search for a run of `e(n)`. -/
def contextSimulationFuel (a : ℕ) : Part ℕ :=
  ((PCA).app (PCA).first a).bind fun b =>
    ((PCA).app (PCA).second b).bind fun e =>
      ((PCA).app (PCA).second a).bind fun n => simulationFuel e n

theorem contextSimulationFuel_partrec : Partrec contextSimulationFuel := by
  unfold contextSimulationFuel
  simp only [nativeAlgebra_app]
  apply (universal_partrec.comp (Computable.const (PCA).first) Computable.id).bind
  apply (universal_partrec.comp (Computable.const (PCA).second) Computable.snd).bind
  apply (universal_partrec.comp (Computable.const (PCA).second)
    (Computable.fst.comp Computable.fst)).bind
  have hargs : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ => (x.1.2, x.2) :=
    (Computable.snd.comp Computable.fst).pair Computable.snd
  have h := simulationFuel_partrec.comp hargs
  exact h

def contextSimulationIndex : ℕ :=
  (exists_native_index (Partrec.nat_iff.mp contextSimulationFuel_partrec)).choose

theorem contextSimulationIndex_spec (f e n : ℕ) :
    universal contextSimulationIndex ((PCA).pair ((PCA).pair f e) n) = simulationFuel e n := by
  rw [contextSimulationIndex,
    (exists_native_index (Partrec.nat_iff.mp contextSimulationFuel_partrec)).choose_spec]
  simp only [contextSimulationFuel, (PCA).first_pair, (PCA).second_pair, Part.bind_some]

end

end EffectiveTopos.Computability.TuringMachine
