module

public import EffectiveTopos.Computability.Execution
public import Mathlib.Data.Fin.Basic

/-!
# Finite counter-machine control

The register-to-tape backend uses increment and conditional decrement. Registers
are natural numbers, their number is fixed by `R`, and all control locations
come from `Λ`. Halting is an explicit transition to a terminal configuration,
matching the control convention of the target TM1 machine.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Counter

inductive Op (R : ℕ) (Λ : Type*) where
  | jump (next : Λ)
  | inc (register : Fin R) (next : Λ)
  | dec (register : Fin R) (zero positive : Λ)
  | read (empty zero one : Λ)
  | emit (bit : Bool) (next : Λ)
  | halt
  deriving DecidableEq, Repr

abbrev Registers (R : ℕ) := Fin R → ℕ

structure Config (R : ℕ) (Λ : Type*) where
  label : Option Λ
  regs : Registers R
  word : List Bool

def step {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) : Config R Λ → Option (Config R Λ)
  | ⟨none, _, _⟩ => none
  | ⟨some q, regs, word⟩ => some <| match M q with
    | .jump next => ⟨some next, regs, word⟩
    | .inc r next => ⟨some next, Function.update regs r (regs r + 1), word⟩
    | .dec r zero positive =>
      if regs r = 0 then ⟨some zero, regs, word⟩
      else ⟨some positive, Function.update regs r (regs r - 1), word⟩
    | .read empty zero one =>
      ⟨some (match word.getLast? with | none => empty | some false => zero | some true => one),
        regs, word.dropLast⟩
    | .emit bit next => ⟨some next, regs, word ++ [bit]⟩
    | .halt => ⟨none, regs, word⟩

def eval {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) : Config R Λ → Part (Config R Λ) :=
  StateTransition.eval (step M)

@[simp]
theorem step_terminal {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) (regs : Registers R)
    (word : List Bool) : step M ⟨none, regs, word⟩ = none := rfl

@[simp]
theorem step_inc {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) (q next : Λ)
    (r : Fin R) (regs : Registers R) (word : List Bool) (hm : M q = .inc r next) :
    step M ⟨some q, regs, word⟩ = some ⟨some next, Function.update regs r (regs r + 1), word⟩ := by
  simp [step, hm]

@[simp]
theorem step_dec_zero {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) (q zero positive : Λ)
    (r : Fin R) (regs : Registers R) (word : List Bool)
    (hm : M q = .dec r zero positive) (hr : regs r = 0) :
    step M ⟨some q, regs, word⟩ = some ⟨some zero, regs, word⟩ := by
  simp [step, hm, hr]

@[simp]
theorem step_dec_succ {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) (q zero positive : Λ)
    (r : Fin R) (regs : Registers R) (word : List Bool)
    (hm : M q = .dec r zero positive) (hr : regs r ≠ 0) :
    step M ⟨some q, regs, word⟩ =
      some ⟨some positive, Function.update regs r (regs r - 1), word⟩ := by
  simp [step, hm, hr]

@[simp]
theorem step_halt {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) (q : Λ)
    (regs : Registers R) (word : List Bool) (hm : M q = .halt) :
    step M ⟨some q, regs, word⟩ = some ⟨none, regs, word⟩ := by simp [step, hm]

theorem terminal_of_mem_eval {R : ℕ} {Λ : Type*} {M : Λ → Op R Λ}
    {a b : Config R Λ} (hb : b ∈ eval M a) : b.label = none := by
  obtain ⟨_, ht⟩ := StateTransition.mem_eval.mp hb
  rcases b with ⟨q, regs, word⟩
  cases q with
  | none => rfl
  | some q => simp [step] at ht

end EffectiveTopos.Computability.TuringMachine.Compiler.Counter
