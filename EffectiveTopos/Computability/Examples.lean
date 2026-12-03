module

public import EffectiveTopos.Computability.TuringMachine.Universal
public import EffectiveTopos.Computability.TuringMachine.ToPartrec
public import EffectiveTopos.Computability.TuringMachine.Description
public import EffectiveTopos.Computability.TuringMachine.FiniteControl
public import EffectiveTopos.Computability.TuringMachine.Bridge
public import EffectiveTopos.Computability.TuringMachine.Examples
public import EffectiveTopos.Computability.Kleene.Algebra
public import EffectiveTopos.Computability.Combinators
meta import EffectiveTopos.Computability.TuringMachine.Universal
meta import EffectiveTopos.Computability.TuringMachine.ToPartrec
meta import EffectiveTopos.Computability.TuringMachine.Description
meta import EffectiveTopos.Computability.TuringMachine.FiniteControl
meta import EffectiveTopos.Computability.TuringMachine.Examples
meta import EffectiveTopos.Computability.Kleene.Algebra
meta import Mathlib.Computability.PartrecCode

set_option linter.style.header false
set_option linter.hashCommand false

/-!
# Checks for coded execution and the reference Kleene algebra

The executable checks concern actual encoders, interpreters and explicit code
transformations. The S law and the derived combinator laws are checked as
theorems. The explicit S generator is certified for all inputs; these checks
avoid materializing its enormous closed numerical index.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Examples

open TuringMachine
open TuringMachine.Examples
open Nat.Partrec (Code)

-- The code contains an invalid direction tag (four) in its first instruction.
/-- An invalid action tag inside an otherwise well-formed numerical description. -/
def invalidProgramCode : ℕ :=
  Nat.pair 0 (1 + Nat.pair (Nat.pair (1 + Nat.pair 0 4) (Nat.pair 0 0)) 0)

-- Canonicalization must preserve internal blanks and zero bits.
#guard halfSymbols (Turing.ListBlank.mk [.blank, .zero, .blank, .blank]) = [.blank, .zero]
#guard Encodable.encode (Turing.ListBlank.mk [Symbol.zero, .blank, .blank]) =
  Encodable.encode (Turing.ListBlank.mk [Symbol.zero])

-- Recover the exact finite program, including its state count and unused rows.
#guard Program.ofCode halt.code = some halt
#guard Program.ofCode writeOne.code = some writeOne
#guard Program.ofCode leftOne.code = some leftOne
#guard Program.ofCode invalidProgramCode = none
#guard simulate 0 0 13 = some 13

-- The single uniform interpreter handles halting, a fuel boundary and an infinite run.
#guard simulate halt.code 0 13 = some 13
#guard simulate leftOne.code 3 0 = none
#guard simulate leftOne.code 4 0 = some 1
#guard simulate loop.code 100 13 = none
#guard simulate invalidProgramCode 100 13 = none

-- Execution on encoded configurations recovers the original final configuration code.
#guard runCode leftOne.code 4 (Encodable.encode (leftOne.init 0)) =
  (leftOne.run 4 (leftOne.init 0)).map Encodable.encode

-- The primitive-recursive raw-tape simulation uses the same binary conventions.
#guard collectBits 6 (6, []) = (0, [false, true, true])
#guard (Execution.run (rawStep leftOne) 4 (rawInit leftOne 0)).map
  (fun c => rawOutput c.2) = some 1

-- Reference s-m-n performs an actual program transformation.
#guard Kleene.index (Kleene.program (Kleene.index Code.succ)) = Kleene.index Code.succ
#guard Code.evaln 1000 (Kleene.program (Kleene.specialize (Kleene.index Code.left) 7)) 9 = some 7
#guard Code.evaln 1000 (Kleene.program (Kleene.specialize (Kleene.index Code.right) 7)) 9 = some 9
#guard Code.evaln 1000 (Kleene.program
  (Kleene.specialize (Kleene.index (Code.rfind' (Code.const 1))) 7)) 9 = none

-- The K generator is a literal program, not a noncomputably chosen index.
-- Mathlib's evaln bound also limits intermediate numerical encodings, not just steps.
#guard Code.evaln 1000000000000000 Kleene.constantIndexCode 2 = some (Kleene.constant 2)

example (e a : ℕ) :
    Kleene.specializerCode.eval (Nat.pair e a) = Part.some (Kleene.specialize e a) :=
  Kleene.specializerCode_eval e a

example (a b : ℕ) :
    (Kleene.app Kleene.k a).bind (fun ka => Kleene.app ka b) = Part.some a :=
  Kleene.algebra.k_rule a b

example (a b c : ℕ) :
    ((Kleene.app Kleene.s a).bind fun sa => Kleene.app sa b).bind
      (fun sab => Kleene.app sab c) =
    (Kleene.app a c).bind (fun ac => (Kleene.app b c).bind fun bc => Kleene.app ac bc) :=
  Kleene.algebra.s_rule a b c

example (a b : ℕ) :
    Kleene.app Kleene.algebra.first (Kleene.algebra.pair a b) = Part.some a :=
  Kleene.algebra.first_pair a b

example (a b : ℕ) :
    Kleene.app Kleene.algebra.second (Kleene.algebra.pair a b) = Part.some b :=
  Kleene.algebra.second_pair a b

-- The comparison applies to genuine finite-table machines, not just the reference codes.
example : Partrec writeOne.eval := eval_partrec writeOne

example : ∃ e, Kleene.app e = loop.eval := exists_reference_index loop

-- Descriptions are finite tables, and data outside the declared control is normalized.
#guard halt.description.toProgram = halt
#guard leftOne.description.toProgram = leftOne
#guard writeOne.description.toProgram = writeOne
#guard (Description.toProgram (0, [(some (17, Action.right), none, none)])).extraStates = 0
#guard ((Description.toProgram (0, [(some (17, Action.right), none, none)])).table.get 0).onBlank =
  some ⟨0, Action.right⟩
#guard (show Control writeOne.toTM0 from Control.ofEquiv 1 (Equiv.refl _) rfl).program = writeOne
#guard (Execution.run descriptionStep 4 (leftOne.description, descriptionInit 0)).map
  (fun s => rawOutput s.2.2) = some 1

example (p : Program) (n : ℕ) : descriptionApp p.descriptionIndex n = p.eval n := by simp

example : Partrec₂ descriptionApp := descriptionApp_partrec

example : Partrec₂ universal := universal_partrec

example : Primrec fun s : ℕ × ℕ × ℕ => simulate s.1 s.2.1 s.2.2 := simulate_primrec

example : ∃ translate : ℕ → ℕ, Computable translate ∧
    ∀ e n, Kleene.app (translate e) n = descriptionApp e n :=
  exists_uniform_reference_compiler

example : ∃ translate : ℕ → ℕ, Computable translate ∧
    ∀ e n, Kleene.app (translate e) n = universal e n :=
  exists_native_reference_compiler

-- The generic bridge takes a comparison; Compiler/Complete.lean supplies it.
example (h : ReverseCompilerExists) :
    ∃ p : Program, ∀ e n, p.eval (Nat.pair e n) = universal e n :=
  native_universal_of_reverse h

example (h : ReverseCompilerExists) :
    ∃ p : PartialCombinatoryAlgebra ℕ, p.app = universal := native_pca_of_reverse h

end EffectiveTopos.Computability.Examples
