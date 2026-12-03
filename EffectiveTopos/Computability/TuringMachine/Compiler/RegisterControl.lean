module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Counter

/-!
# Finite register control with binary input and output

The register instructions have their usual numerical semantics. Binary words
are consumed from the right and emitted from the left, matching the native
least-significant-bit-first convention.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl

inductive Op (R : ℕ) (Λ : Type*) where
  | jump (next : Λ)
  | inc (r : Fin R) (next : Λ)
  | dec (r : Fin R) (zero positive : Λ)
  | clear (r : Fin R) (next : Λ)
  | copy (src dst : Fin R) (next : Λ)
  | test (r s : Fin R) (equal different : Λ)
  | read (empty zero one : Λ)
  | emit (bit : Bool) (next : Λ)
  | halt
  deriving DecidableEq, Repr

abbrev Config := Counter.Config
abbrev Registers := Counter.Registers

def step {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) : Config R Λ → Option (Config R Λ)
  | ⟨none, _, _⟩ => none
  | ⟨some q, regs, word⟩ => some <| match M q with
    | .jump next => ⟨some next, regs, word⟩
    | .inc r next => ⟨some next, Function.update regs r (regs r + 1), word⟩
    | .dec r zero positive =>
      if regs r = 0 then ⟨some zero, regs, word⟩
      else ⟨some positive, Function.update regs r (regs r - 1), word⟩
    | .clear r next => ⟨some next, Function.update regs r 0, word⟩
    | .copy src dst next => ⟨some next, Function.update regs dst (regs src), word⟩
    | .test r s equal different =>
      ⟨some (if regs r = regs s then equal else different), regs, word⟩
    | .read empty zero one =>
      ⟨some (match word.getLast? with | none => empty | some false => zero | some true => one),
        regs, word.dropLast⟩
    | .emit bit next => ⟨some next, regs, word ++ [bit]⟩
    | .halt => ⟨none, regs, word⟩

def eval {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) : Config R Λ → Part (Config R Λ) :=
  StateTransition.eval (step M)


theorem terminal_of_mem_eval {R : ℕ} {Λ : Type*} {M : Λ → Op R Λ}
    {a b : Config R Λ} (hb : b ∈ eval M a) : b.label = none := by
  obtain ⟨_, ht⟩ := StateTransition.mem_eval.mp hb
  rcases b with ⟨q, regs, word⟩
  cases q with
  | none => rfl
  | some q => simp [step] at ht

end EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl
