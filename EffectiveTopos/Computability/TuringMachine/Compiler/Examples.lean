module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Complete
public import EffectiveTopos.Computability.TuringMachine.Examples
meta import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterToCounter
meta import EffectiveTopos.Computability.TuringMachine.Compiler.CounterToTM
meta import EffectiveTopos.Computability.TuringMachine.Compiler.Prefix
meta import EffectiveTopos.Computability.TuringMachine.Universal
meta import EffectiveTopos.Computability.TuringMachine.Examples

/-!
# End-to-end checks for the native compiler

Small literal tables exercise prefix code generation. Tape execution exercises
register copying and comparison through both verified compiler stages.
-/

@[expose] public section

set_option linter.hashCommand false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Examples

open Turing

inductive Phase where
  | start | copy | test | emit | halt | fail
  deriving DecidableEq, Repr, Inhabited

def controller : Phase → RegisterControl.Op 2 Phase
  | .start => .inc 0 .copy
  | .copy => .copy 0 1 .test
  | .test => .test 0 1 .emit .fail
  | .emit => .emit true .halt
  | .halt => .halt
  | .fail => .jump .fail

def input : RegisterControl.Config 2 Phase :=
  ⟨some .start, fun r => if r = 0 then 2 else 0, []⟩

#guard (Execution.run (RegisterControl.step controller) 10 input).map
  (fun c => (c.regs 0, c.regs 1, c.word)) = some (3, 3, [true])

#guard (Execution.run (Counter.step (RegisterToCounter.machine controller)) 200
  (RegisterToCounter.encode input)).map
    (fun c => (c.regs 0, c.regs 1, c.regs 2, c.word)) = some (3, 3, 0, [true])

#guard (Execution.run (TM1.step (CounterToTM.machine (RegisterToCounter.machine controller)))
  5000 (CounterToTM.encode (RegisterToCounter.encode input))).map
    (fun c => readTapeNat c.Tape) = some 1


def unequalController : Phase → RegisterControl.Op 2 Phase
  | .start => .test 0 1 .fail .emit
  | .emit => .emit false .halt
  | .halt => .halt
  | _ => .jump .start

def unequalInput : RegisterControl.Config 2 Phase :=
  ⟨some .start, fun r => if r = 0 then 2 else 1, []⟩

#guard (Execution.run (Counter.step (RegisterToCounter.machine unequalController)) 200
  (RegisterToCounter.encode unequalInput)).map
    (fun c => (c.regs 0, c.regs 1, c.regs 2, c.word)) = some (2, 1, 0, [false])

#guard (Execution.run (TM1.step (CounterToTM.machine (RegisterToCounter.machine unequalController)))
  5000 (CounterToTM.encode (RegisterToCounter.encode unequalInput))).map
    (fun c => readTapeNat c.Tape) = some 0

def prefixActions : List Action := [.write .one, .right, .write .zero, .left]

#guard simulate (Encodable.encode (Prefix.description TuringMachine.Examples.halt prefixActions))
  3 0 = none

#guard simulate (Encodable.encode (Prefix.description TuringMachine.Examples.halt prefixActions))
  4 0 = some 1

example : ReverseCompilerExists := reverseCompilerExists
example : ∃ p : Program, ∀ e n, p.eval (Nat.pair e n) = universal e n := native_universal
example : ∃ p : PartialCombinatoryAlgebra ℕ, p.app = universal := native_pca

end EffectiveTopos.Computability.TuringMachine.Compiler.Examples
