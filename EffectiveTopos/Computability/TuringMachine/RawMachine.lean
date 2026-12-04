module

public import EffectiveTopos.Computability.TuringMachine.Encoding
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Primitive-recursive simulation using finite tape representatives

The raw representation uses lists for both sides of the tape. Different raw
states may describe the same blank-extended tape. The quotient map is proved to
preserve single steps and full partial evaluation in both directions.

For a fixed finite program, its raw single-step function is primitive recursive.
This is a machine-level ingredient of the translation to partial-recursive
programs, not a mere assertion that executable Lean code is computable.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

instance : Primcodable Symbol := Primcodable.ofEquiv (Option Bool) Symbol.equivOptionBool

instance : Primcodable Action := Primcodable.ofEquiv (Bool ⊕ Symbol) Action.equivSum

instance : Finite Action := Finite.of_injective Action.equivSum Action.equivSum.injective

/-- A supplied finite lookup list gives a constructive computability derivation. -/
theorem primrec_of_list {α β : Type*} [Primcodable α] [Primcodable β]
    (values : List α) (covers : ∀ a, a ∈ values) (f : α → β) : Primrec f := by
  letI := Encodable.decidableEqOfEncodable α
  apply Primrec.option_some_iff.mp
  exact ((Primrec.list_getElem?₁ (values.map f)).comp
    (Primrec.list_idxOf₁ values)).of_eq fun a => by
      rw [List.getElem?_map, List.getElem?_idxOf (covers a), Option.map_some]

/-- The alphabet has a literal enumeration, with no selected finite-type witness. -/
theorem Symbol.primrec {β : Type*} [Primcodable β] (f : Symbol → β) : Primrec f :=
  primrec_of_list [.blank, .zero, .one] (by intro a; cases a <;> simp) f

/-- The five primitive actions have a literal enumeration. -/
theorem Action.primrec {β : Type*} [Primcodable β] (f : Action → β) : Primrec f :=
  primrec_of_list [.left, .right, .write .blank, .write .zero, .write .one] (by
    intro a
    cases a with
    | left => simp
    | right => simp
    | write a => cases a <;> simp) f

theorem bool_primrec {β : Type*} [Primcodable β] (f : Bool → β) : Primrec f :=
  primrec_of_list [false, true] (by intro a; cases a <;> simp) f

/-- A tape with possibly redundant trailing blanks. -/
abbrev RawTape := Symbol × List Symbol × List Symbol

/-- The finite control state, scanned symbol, left half-tape and right half-tape. -/
abbrev RawConfig (p : Program) := p.State × RawTape

def rawTape (t : RawTape) : Turing.Tape Symbol :=
  ⟨t.1, Turing.ListBlank.mk t.2.1, Turing.ListBlank.mk t.2.2⟩

def rawToConfig (p : Program) (c : RawConfig p) : p.Config := ⟨c.1, rawTape c.2⟩

/-- Execute a primitive tape action on finite representatives. -/
def rawAction : Action → RawTape → RawTape
  | .left, (a, left, right) => (left.headI, left.tail, a :: right)
  | .right, (a, left, right) => (right.headI, a :: left, right.tail)
  | .write b, (_, left, right) => (b, left, right)

def writtenSymbol : Action → Symbol
  | .write a => a
  | _ => .blank

theorem rawAction_primrec : Primrec fun x : Action × RawTape => rawAction x.1 x.2 := by
  have hh : Primrec fun x : Action × RawTape => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : Action × RawTape => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec fun x : Action × RawTape => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hleft : Primrec fun x : Action × RawTape =>
      (x.2.2.1.headI, x.2.2.1.tail, x.2.1 :: x.2.2.2) :=
    (Primrec.list_headI.comp hl).pair
      ((Primrec.list_tail.comp hl).pair (Primrec.list_cons.comp hh hr))
  have hright : Primrec fun x : Action × RawTape =>
      (x.2.2.2.headI, x.2.1 :: x.2.2.1, x.2.2.2.tail) :=
    (Primrec.list_headI.comp hr).pair
      ((Primrec.list_cons.comp hh hl).pair (Primrec.list_tail.comp hr))
  have hwrite : Primrec fun x : Action × RawTape =>
      (writtenSymbol x.1, x.2.2.1, x.2.2.2) :=
    ((Action.primrec writtenSymbol).comp Primrec.fst).pair (hl.pair hr)
  refine (Primrec.cond
    ((Action.primrec (fun a : Action => decide (a = .left))).comp Primrec.fst)
    hleft (Primrec.cond
      ((Action.primrec (fun a : Action => decide (a = .right))).comp Primrec.fst)
      hright hwrite)).of_eq ?_
  rintro ⟨a, h, left, right⟩
  cases a <;> rfl

/-- The finite transition table, forgetting only its proof-carrying instruction structure. -/
def rawLookup (p : Program) (qa : p.State × Symbol) : Option (p.State × Action) :=
  ((p.table.get qa.1).lookup qa.2).map fun i => (i.next, i.action)

def rawStep (p : Program) (c : RawConfig p) : Option (RawConfig p) :=
  (rawLookup p (c.1, c.2.1)).map fun i => (i.1, rawAction i.2 c.2)

/-- A fixed finite table gives a primitive-recursive transition function on raw data. -/
theorem rawStep_primrec (p : Program) : Primrec (rawStep p) := by
  have hlookup : Primrec fun c : RawConfig p => rawLookup p (c.1, c.2.1) :=
    (Primrec.dom_finite (rawLookup p)).comp
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_map hlookup
    (((Primrec.fst.comp Primrec.snd).pair
      (rawAction_primrec.comp
        ((Primrec.snd.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst)))).to₂)

/-- Taking quotients of tape representatives commutes with every primitive step. -/
theorem rawStep_correct (p : Program) (c : RawConfig p) :
    p.step (rawToConfig p c) = (rawStep p c).map (rawToConfig p) := by
  rcases c with ⟨q, a, left, right⟩
  cases hi : (p.table.get q).lookup a with
  | none => simp [Program.step, Program.toTM0, Turing.TM0.step,
      rawToConfig, rawTape, rawStep, rawLookup, hi]
  | some i =>
    rcases i with ⟨q', action⟩
    cases action <;>
      simp [Program.step, Program.toTM0, Turing.TM0.step, rawToConfig, rawTape,
        rawStep, rawLookup, hi, rawAction, Action.toTM0, Turing.Tape.move, Turing.Tape.write]

/-- Exact equality of unbounded partial evaluations, so divergence is also preserved. -/
theorem rawEval_correct (p : Program) (c : RawConfig p) :
    StateTransition.eval p.step (rawToConfig p c) =
      (StateTransition.eval (rawStep p) c).map (rawToConfig p) :=
  Execution.eval_map p.step (rawToConfig p) (rawStep_correct p) c

/-- Iterating the fixed machine's primitive-recursive step is partial recursive. -/
theorem rawEval_partrec (p : Program) : Partrec (StateTransition.eval (rawStep p)) := by
  have hnext : Primrec fun c : RawConfig p =>
      (rawStep p c).elim (Sum.inl c) Sum.inr :=
    (Primrec.option_casesOn (rawStep_primrec p) Primrec.sumInl
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun c => by
        cases rawStep p c <;> rfl
  exact Partrec.fix hnext.to_comp

/-- The raw initial configuration preserves the machine model's binary input convention. -/
def rawInit (p : Program) (n : ℕ) : RawConfig p :=
  (0, (encodeNat n).headI, [], (encodeNat n).tail)

@[simp]
theorem rawInit_correct (p : Program) (n : ℕ) :
    rawToConfig p (rawInit p n) = p.init n := rfl

def rawOutput (t : RawTape) : ℕ := decodeSymbols (t.1 :: t.2.2)

@[simp]
theorem rawOutput_correct (t : RawTape) : readTapeNat (rawTape t) = rawOutput t := rfl

/-- Original number-valued evaluation agrees with evaluation on raw finite tapes. -/
theorem eval_eq_rawEval (p : Program) (n : ℕ) :
    p.eval n = (StateTransition.eval (rawStep p) (rawInit p n)).map
      (fun c => rawOutput c.2) := by
  rw [Program.eval, ← rawInit_correct, rawEval_correct]
  simp [Part.map_map, rawToConfig, Function.comp_def]

end EffectiveTopos.Computability.TuringMachine
