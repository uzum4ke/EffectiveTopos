module

public import EffectiveTopos.Computability.TuringMachine.Encoding
public import Mathlib.Computability.Partrec

/-!
# Interpreting coded finite-table machines

`simulate` is a uniform executable bounded interpreter for program codes.
`universal` gives the corresponding unbounded partial semantics. Rejected program
codes have no output. The interpreter is related both to the original machine
semantics and to execution with natural-number configuration codes.

These interpreter correctness results do not, by themselves, supply a finite
transition table that implements the interpreter. That representability theorem
is a separate obligation in the machine-to-recursion-theory bridge.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

/-- Step a coded configuration of a coded machine. Invalid encodings have no successor. -/
def stepCode (e c : ℕ) : Option ℕ := do
  let p ← Program.ofCode e
  let c ← Encodable.decode (α := p.Config) c
  let c' ← p.step c
  return Encodable.encode c'

/-- A coded step agrees exactly with the original machine's step. -/
@[simp]
theorem stepCode_encode (p : Program) (c : p.Config) :
    stepCode p.code (Encodable.encode c) = (p.step c).map Encodable.encode := by
  simp [stepCode]
  cases p.step c <;> rfl

/-- Run directly on natural-number configuration codes. -/
def runCode (e fuel c : ℕ) : Option ℕ := Execution.run (stepCode e) fuel c

/-- Coding preserves every bounded run, including its terminal configuration. -/
@[simp]
theorem runCode_encode (p : Program) (fuel : ℕ) (c : p.Config) :
    runCode p.code fuel (Encodable.encode c) = (p.run fuel c).map Encodable.encode :=
  Execution.run_map (stepCode p.code) Encodable.encode (stepCode_encode p) fuel c

/-- Uniform bounded interpretation of a program code on a natural-number input. -/
def simulate (e fuel input : ℕ) : Option ℕ :=
  (Program.ofCode e).bind fun p => p.runNat fuel input

@[simp]
theorem simulate_code (p : Program) (fuel input : ℕ) :
    simulate p.code fuel input = p.runNat fuel input := by
  simp [simulate]

/-- The unbounded semantics of the encoded machine, undefined for rejected codes. -/
def universal (e input : ℕ) : Part ℕ :=
  match Program.ofCode e with
  | none => Part.none
  | some p => p.eval input

/-- Every original machine occurs in this numbering with exactly its original semantics. -/
@[simp]
theorem universal_code (p : Program) (input : ℕ) :
    universal p.code input = p.eval input := by
  simp [universal]

/-- Exact operational interpretation of an arbitrary program code. -/
theorem mem_universal_iff {e input output : ℕ} :
    output ∈ universal e input ↔
      ∃ p, Program.ofCode e = some p ∧ p.Halts input output := by
  cases hp : Program.ofCode e with
  | none => simp [universal, hp]
  | some p => simp [universal, hp, p.halts_iff_mem_eval]

/-- The uniform bounded interpreter finds exactly the outputs of the unbounded interpreter. -/
theorem exists_simulate_iff_mem_universal {e input output : ℕ} :
    (∃ fuel, simulate e fuel input = some output) ↔ output ∈ universal e input := by
  cases hp : Program.ofCode e with
  | none => simp [simulate, universal, hp]
  | some p =>
    simpa [simulate, universal, hp] using
      (p.halts_iff_exists_runNat.symm.trans p.halts_iff_mem_eval)

/-- A successful universal simulation remains successful with any larger budget. -/
theorem simulate_mono {e input output fuel fuel' : ℕ} (hle : fuel ≤ fuel')
    (h : simulate e fuel input = some output) : simulate e fuel' input = some output := by
  cases hp : Program.ofCode e with
  | none => simp [simulate, hp] at h
  | some p =>
    simpa [simulate, hp] using p.runNat_mono hle (by simpa [simulate, hp] using h)

/-- Unbounded interpretation can equivalently be presented as search over bounded runs. -/
theorem universal_eq_rfindOpt (e input : ℕ) :
    universal e input = Nat.rfindOpt (fun fuel => simulate e fuel input) := by
  apply Part.ext
  intro output
  rw [Nat.rfindOpt_mono (fun h hmem => simulate_mono h hmem)]
  exact exists_simulate_iff_mem_universal.symm

/-- Divergence, including rejected codes, is failure at every finite simulation budget. -/
theorem universal_eq_none_iff (e input : ℕ) :
    universal e input = Part.none ↔ ∀ fuel, simulate e fuel input = none := by
  rw [Part.eq_none_iff]
  constructor
  · intro h fuel
    cases hr : simulate e fuel input with
    | none => rfl
    | some output => exact False.elim (h output
        (exists_simulate_iff_mem_universal.mp ⟨fuel, hr⟩))
  · intro h output hout
    obtain ⟨fuel, hf⟩ := exists_simulate_iff_mem_universal.mpr hout
    simp [h fuel] at hf

end EffectiveTopos.Computability.TuringMachine
