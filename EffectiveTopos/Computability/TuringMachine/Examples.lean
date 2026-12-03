module

public import EffectiveTopos.Computability.TuringMachine
meta import EffectiveTopos.Computability.TuringMachine
meta import Mathlib.Computability.TuringMachine.Tape

set_option linter.style.header false
-- Executable checks are intentional in this project's examples module.
set_option linter.hashCommand false

/-!
# Operational checks for the finite-table machine

These examples exercise the input/output convention, exact fuel boundaries,
both directions of tape movement, persistent writes, and an infinite run.
They are imported by the library entry point so that `lake build` checks them.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine.Examples

/-- A row that performs the same instruction for every scanned symbol. -/
def always {states : ℕ} (i : Instruction states) : Row states :=
  ⟨some i, some i, some i⟩

/-- A row that halts for every scanned symbol. -/
def stop (states : ℕ) : Row states := ⟨none, none, none⟩

/-- Halt immediately, leaving the input unchanged. -/
def halt : Program where
  extraStates := 0
  table := #v[stop 1]

/-- Write one at the head, then halt. The rest of the input remains on the tape. -/
def writeOne : Program where
  extraStates := 1
  table := #v[always ⟨1, .write .one⟩, stop 2]

/-- Discard the least significant input bit by moving right, then halt. -/
def shiftRight : Program where
  extraStates := 1
  table := #v[always ⟨1, .right⟩, stop 2]

/-- Write one to the cell left of the initial head, then revisit that cell and halt. -/
def leftOne : Program where
  extraStates := 4
  table := #v[always ⟨1, .left⟩, always ⟨2, .write .one⟩,
    always ⟨3, .right⟩, always ⟨4, .left⟩, stop 5]

/-- Move right forever. There is no halting entry in its table. -/
def loop : Program where
  extraStates := 0
  table := #v[always ⟨0, .right⟩]

/-- Immediate halting is recognized at every configuration. -/
theorem halt_step (c : halt.Config) : halt.step c = none := by
  rcases c with ⟨q, a, left, right⟩
  have hq : q = 0 := Fin.eq_zero q
  subst q
  cases a <;> rfl

/-- The immediate-halting program computes the identity at every budget. -/
theorem halt_runNat (fuel input : ℕ) : halt.runNat fuel input = some input := by
  unfold Program.runNat Program.run
  rw [Execution.run_of_halt (halt_step _) fuel]
  simp

/-- Every configuration of `loop` has a successor. -/
theorem loop_has_step (c : loop.Config) : ∃ c', loop.step c = some c' := by
  rcases c with ⟨q, a, left, right⟩
  have hq : q = 0 := Fin.eq_zero q
  subst q
  refine ⟨⟨0, (⟨a, left, right⟩ : Turing.Tape Symbol).move .right⟩, ?_⟩
  cases a <;> rfl

/-- No finite budget can make the infinite right-moving program report termination. -/
theorem loop_run (fuel : ℕ) (c : loop.Config) : loop.run fuel c = none := by
  induction fuel generalizing c with
  | zero =>
    obtain ⟨c', hs⟩ := loop_has_step c
    simp [Program.run, Execution.run, hs]
  | succ fuel ih =>
    obtain ⟨c', hs⟩ := loop_has_step c
    change Execution.run loop.step (fuel + 1) c = none
    simp only [Execution.run, hs]
    exact ih c'

/-- The unbounded semantics also records divergence on every natural-number input. -/
theorem loop_eval (input : ℕ) : loop.eval input = Part.none := by
  apply (loop.eval_eq_none_iff input).mpr
  intro fuel
  simp [Program.runNat, loop_run]

-- Binary encoding and the first-blank output delimiter.
#guard encodeNat 0 = []
#guard encodeNat 6 = [.zero, .one, .one]
#guard decodeSymbols [.one, .blank, .one] = 1
#guard readTapeNat (Turing.Tape.mk₂ [.one] [.zero, .one, .blank, .one]) = 2

-- Exact budgets: halting checks do not consume a successful transition.
#guard halt.runNat 0 37 = some 37
#guard writeOne.runNat 0 0 = none
#guard writeOne.runNat 1 0 = some 1
#guard writeOne.runNat 1 2 = some 3
#guard shiftRight.runNat 1 13 = some 6
#guard leftOne.runNat 3 0 = none
#guard leftOne.runNat 4 0 = some 1
#guard leftOne.runNat 9 0 = some 1
#guard loop.runNat 100 13 = none

end EffectiveTopos.Computability.TuringMachine.Examples
