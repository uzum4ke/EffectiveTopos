module

public import EffectiveTopos.Computability.Execution
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.DeriveFintype

/-!
# Finite-table Post-Turing machines

Milestone 1 of the construction of the effective topos starts with deterministic,
single-tape machines. The alphabet is fixed to blank, zero and one; a program is
a finite vector of transition rows, with states `Fin (extraStates + 1)` and
initial state zero. Each transition either halts or changes state while writing
one symbol or moving the head by one cell.

The tape and operational semantics are mathlib's `Turing.TM0` model. No semantic
functions are stored in a program: `Program.toTM0` interprets its finite table.

Natural numbers use least-significant-bit-first binary, with zero encoded by the
empty word. The head starts on the first input bit, with blanks elsewhere. At
termination, output is read from the current head to the right, stopping at the
first blank; tape contents to the left and beyond that blank are ignored. This
gives every halting configuration an output, including noncanonical bit strings.

`Program.halts_iff_exists_runNat` is the operational adequacy theorem:
bounded execution finds an output exactly when a finite halting run produces it.
Program numbering, universal simulation and s-m-n are developed in the
`TuringMachine/` modules, culminating in `Compiler/Complete.lean`.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

/-- The fixed tape alphabet. `blank`, rather than the bit `zero`, is the default. -/
inductive Symbol
  | blank
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- Encode a binary digit as a nonblank symbol. -/
def Symbol.ofBool (b : Bool) : Symbol := if b then .one else .zero

/-- A canonical binary input word, least significant bit first; zero has no bits. -/
def encodeNat (n : ℕ) : List Symbol := n.bits.map Symbol.ofBool

/-- Decode a binary word up to its first blank, ignoring any subsequent symbols. -/
def decodeSymbols : List Symbol → ℕ
  | [] => 0
  | .blank :: _ => 0
  | .zero :: xs => 2 * decodeSymbols xs
  | .one :: xs => 2 * decodeSymbols xs + 1

/-- Input encoding preserves the represented natural number. -/
@[simp]
theorem decodeSymbols_encodeNat (n : ℕ) : decodeSymbols (encodeNat n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    cases b with
    | false =>
      by_cases hn : n = 0
      · subst n; rfl
      · simpa [encodeNat, Nat.bit_val, Nat.bit0_bits n hn, Symbol.ofBool, decodeSymbols]
          using congrArg (2 * ·) ih
    | true =>
      simpa [encodeNat, Nat.bit_val, Symbol.ofBool, decodeSymbols]
        using congrArg (2 * ·) ih

/-- Adding trailing blanks does not change a word's output. -/
theorem decodeSymbols_append_blanks (xs : List Symbol) (n : ℕ) :
    decodeSymbols (xs ++ List.replicate n .blank) = decodeSymbols xs := by
  induction xs with
  | nil => cases n <;> rfl
  | cons a xs ih => cases a <;> simp [decodeSymbols, ih]

/-- Decode a half-tape. Invariance under trailing blanks makes this executable
quotient lift independent of the finite representative of the half-tape. -/
def readHalfNat (xs : Turing.ListBlank Symbol) : ℕ :=
  xs.liftOn decodeSymbols fun a _ ⟨n, h⟩ => by
    subst h
    exact (decodeSymbols_append_blanks a n).symm

@[simp]
theorem readHalfNat_mk (xs : List Symbol) :
    readHalfNat (Turing.ListBlank.mk xs) = decodeSymbols xs := rfl

/-- Read the binary output starting at the current head and continuing right. -/
def readTapeNat (t : Turing.Tape Symbol) : ℕ := readHalfNat t.right₀

@[simp]
theorem readTapeNat_mk₁ (xs : List Symbol) :
    readTapeNat (Turing.Tape.mk₁ xs) = decodeSymbols xs := by
  simp [readTapeNat, Turing.Tape.mk₁, Turing.Tape.mk₂]

/-- One primitive tape action. Writing and moving are separate instructions. -/
inductive Action
  | left
  | right
  | write (symbol : Symbol)
  deriving DecidableEq, Repr

/-- Interpret a primitive action as a mathlib Post-Turing instruction. -/
def Action.toTM0 : Action → Turing.TM0.Stmt Symbol
  | .left => .move .left
  | .right => .move .right
  | .write a => .write a

/-- A successful transition contains both its next state and its tape action. -/
structure Instruction (states : ℕ) where
  next : Fin states
  action : Action
  deriving DecidableEq, Repr

/-- The three entries of a transition table row; `none` means halt. -/
structure Row (states : ℕ) where
  onBlank : Option (Instruction states)
  onZero : Option (Instruction states)
  onOne : Option (Instruction states)
  deriving DecidableEq, Repr

/-- Look up an entry in a transition row. -/
def Row.lookup {states : ℕ} (row : Row states) : Symbol → Option (Instruction states)
  | .blank => row.onBlank
  | .zero => row.onZero
  | .one => row.onOne

/-- A finite program with at least one state, whose initial state is zero.
The vector stores data for every state and symbol, rather than a transition function. -/
structure Program where
  extraStates : ℕ
  table : Vector (Row (extraStates + 1)) (extraStates + 1)
  deriving DecidableEq, Repr

namespace Program

/-- The finite control states of a program. -/
abbrev State (p : Program) := Fin (p.extraStates + 1)

/-- Interpret a finite program as a mathlib TM0 machine. -/
def toTM0 (p : Program) : Turing.TM0.Machine Symbol p.State :=
  fun q a => ((p.table.get q).lookup a).map fun i => (i.next, i.action.toTM0)

/-- Configurations use mathlib's finitely supported, doubly infinite tape. -/
abbrev Config (p : Program) := Turing.TM0.Cfg Symbol p.State

/-- Execute one primitive transition; `none` means the current configuration is terminal. -/
def step (p : Program) : p.Config → Option p.Config := Turing.TM0.step p.toTM0

/-- One configuration cannot have two different successors. -/
theorem step_deterministic (p : Program) {a b c : p.Config}
    (hb : p.step a = some b) (hc : p.step a = some c) : b = c :=
  Option.some.inj (hb.symm.trans hc)

/-- Initial state zero, with the binary input starting at the tape head. -/
def init (p : Program) (n : ℕ) : p.Config := Turing.TM0.init (encodeNat n)

@[simp]
theorem init_state (p : Program) (n : ℕ) : (p.init n).q = 0 := rfl

@[simp]
theorem read_init (p : Program) (n : ℕ) : readTapeNat (p.init n).Tape = n := by
  simp [init, Turing.TM0.init]

/-- The finite-run semantics, expressed using mathlib's reachability relation. -/
def Halts (p : Program) (input output : ℕ) : Prop :=
  ∃ c : p.Config, Turing.TM0.Reaches p.toTM0 (p.init input) c ∧
    p.step c = none ∧ readTapeNat c.Tape = output

/-- Bounded execution, with fuel counting successful transitions.
Zero fuel may still recognize an already halted configuration. -/
def run (p : Program) (fuel : ℕ) (c : p.Config) : Option p.Config :=
  Execution.run p.step fuel c

/-- Execute a natural-number input, returning an output only after halting.
`none` means budget exhaustion; it does not decide nontermination. -/
def runNat (p : Program) (fuel input : ℕ) : Option ℕ :=
  (p.run fuel (p.init input)).map fun c => readTapeNat c.Tape

/-- Unbounded partial semantics obtained from mathlib's deterministic evaluator. -/
def eval (p : Program) (input : ℕ) : Part ℕ :=
  (StateTransition.eval p.step (p.init input)).map fun c => readTapeNat c.Tape

/-- The number-valued semantics agrees with mathlib's tape-valued TM0 semantics. -/
theorem eval_eq_mathlib (p : Program) (input : ℕ) :
    p.eval input = (Turing.TM0.eval p.toTM0 (encodeNat input)).map readHalfNat := by
  simp [eval, Turing.TM0.eval, init, step, Part.map_map, readTapeNat, Function.comp_def]

/-- Bounded execution returns exactly terminal configurations reachable within its budget. -/
theorem run_eq_some_iff (p : Program) {fuel : ℕ} {a b : p.Config} :
    p.run fuel a = some b ↔
      ∃ n ≤ fuel, Execution.Steps p.step n a b ∧ p.step b = none :=
  Execution.run_eq_some_iff

/-- Unbounded partial evaluation is equivalent to a finite halting run. -/
theorem halts_iff_mem_eval (p : Program) {input output : ℕ} :
    p.Halts input output ↔ output ∈ p.eval input := by
  simp only [Halts, eval, Part.mem_map_iff, StateTransition.mem_eval, and_assoc]
  rfl

/-- A natural-number output is found exactly when a finite halting run produces it. -/
theorem halts_iff_exists_runNat (p : Program) {input output : ℕ} :
    p.Halts input output ↔ ∃ fuel, p.runNat fuel input = some output := by
  rw [halts_iff_mem_eval]
  simp only [eval, Part.mem_map_iff, runNat, run, Option.map_eq_some_iff,
    ← Execution.exists_run_iff_mem_eval]
  constructor
  · rintro ⟨c, ⟨fuel, h⟩, hout⟩
    exact ⟨fuel, c, h, hout⟩
  · rintro ⟨fuel, c, h, hout⟩
    exact ⟨c, ⟨fuel, h⟩, hout⟩

/-- Increasing the execution budget preserves a previously computed output. -/
theorem runNat_mono (p : Program) {fuel fuel' input output : ℕ}
    (hle : fuel ≤ fuel') (h : p.runNat fuel input = some output) :
    p.runNat fuel' input = some output := by
  obtain ⟨c, hc, hout⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨c, Execution.run_mono hle hc, hout⟩

/-- The finite-run semantics is single-valued. -/
theorem halts_unique (p : Program) {input output output' : ℕ}
    (h : p.Halts input output) (h' : p.Halts input output') : output = output' :=
  Part.mem_unique (p.halts_iff_mem_eval.mp h) (p.halts_iff_mem_eval.mp h')

/-- Divergence is equivalent to exhausting every finite execution budget. -/
theorem eval_eq_none_iff (p : Program) (input : ℕ) :
    p.eval input = Part.none ↔ ∀ fuel, p.runNat fuel input = none := by
  rw [Part.eq_none_iff]
  constructor
  · intro h fuel
    cases hr : p.runNat fuel input with
    | none => rfl
    | some output =>
      exact False.elim (h output (p.halts_iff_mem_eval.mp
        (p.halts_iff_exists_runNat.mpr ⟨fuel, hr⟩)))
  · intro h output hout
    obtain ⟨fuel, hfuel⟩ := p.halts_iff_exists_runNat.mp (p.halts_iff_mem_eval.mpr hout)
    simp [h fuel] at hfuel

end Program

end EffectiveTopos.Computability.TuringMachine
