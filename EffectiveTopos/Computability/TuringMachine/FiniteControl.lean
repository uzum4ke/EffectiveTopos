module

public import EffectiveTopos.Computability.TuringMachine.Encoding
public import Mathlib.Data.Fintype.EquivFin

/-!
# Packing finite control into literal transition tables

A machine presented with labels and a transition function is compiled by
enumerating its reachable labels and evaluating its finitely many transitions.
The resulting `Program` contains only a vector of rows. The simulation theorem
preserves the tape at each step and the complete partial evaluation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine

def Action.ofTM0 : Turing.TM0.Stmt Symbol → Action
  | .move .left => .left
  | .move .right => .right
  | .write a => .write a

@[simp]
theorem Action.toTM0_ofTM0 (a : Turing.TM0.Stmt Symbol) : (Action.ofTM0 a).toTM0 = a := by
  cases a with
  | move d => cases d <;> rfl
  | write a => rfl

/-- A concrete enumeration of finite reachable control, with its inverse on successors. -/
structure Control {Λ : Type*} [Inhabited Λ] (M : Turing.TM0.Machine Symbol Λ) where
  extraStates : ℕ
  label : Fin (extraStates + 1) → Λ
  locate : Λ → Fin (extraStates + 1)
  start : label 0 = default
  closed : ∀ q a q' action, M (label q) a = some (q', action) → label (locate q') = q'

namespace Control

variable {Λ : Type*} [Inhabited Λ] {M : Turing.TM0.Machine Symbol Λ}

def entry (c : Control M) (q : Fin (c.extraStates + 1)) (a : Symbol) :
    Option (Instruction (c.extraStates + 1)) :=
  (M (c.label q) a).map fun i => ⟨c.locate i.1, Action.ofTM0 i.2⟩

def program (c : Control M) : Program :=
  ⟨c.extraStates, Vector.ofFn fun q => ⟨c.entry q .blank, c.entry q .zero, c.entry q .one⟩⟩

@[simp]
theorem program_lookup (c : Control M) (q : c.program.State) (a : Symbol) :
    (c.program.table.get q).lookup a = c.entry q a := by
  have h : c.program.table.get q =
      (⟨c.entry q .blank, c.entry q .zero, c.entry q .one⟩ : Row (c.extraStates + 1)) := by
    change (Vector.ofFn fun q : Fin (c.extraStates + 1) =>
      (⟨c.entry q .blank, c.entry q .zero, c.entry q .one⟩ : Row (c.extraStates + 1)))[q.val] = _
    simp only [Vector.getElem_ofFn]
    rfl
  rw [h]
  cases a <;> rfl

def config (c : Control M) (s : c.program.Config) : Turing.TM0.Cfg Symbol Λ :=
  ⟨c.label s.q, s.Tape⟩

theorem step_correct (c : Control M) (s : c.program.Config) :
    Turing.TM0.step M (c.config s) = (c.program.step s).map c.config := by
  rcases s with ⟨q, tape⟩
  simp only [Program.step, Program.toTM0, Turing.TM0.step, config, program_lookup,
    entry, Option.map_map]
  cases h : M (c.label q) tape.head with
  | none => rfl
  | some i =>
    rcases i with ⟨q', action⟩
    change some (Turing.TM0.Cfg.mk q' _) = some (Turing.TM0.Cfg.mk (c.label (c.locate q')) _)
    rw [c.closed q tape.head q' action h]
    cases action with
    | move d => cases d <;> rfl
    | write a => rfl

@[simp]
theorem init_correct (c : Control M) (n : ℕ) :
    c.config (c.program.init n) = Turing.TM0.init (encodeNat n) := by
  change Turing.TM0.Cfg.mk (c.label 0) _ = Turing.TM0.Cfg.mk default _
  rw [c.start]
  rfl

/-- Relabeling preserves partial evaluation from every initial tape and state. -/
theorem eval_config_correct (c : Control M) (s : c.program.Config) :
    StateTransition.eval (Turing.TM0.step M) (c.config s) =
      (StateTransition.eval c.program.step s).map c.config :=
  Execution.eval_map (Turing.TM0.step M) c.config c.step_correct s

/-- Tape output is preserved when starting at the distinguished state. -/
theorem eval_tape_correct (c : Control M) (tape : Turing.Tape Symbol) :
    (StateTransition.eval c.program.step ⟨0, tape⟩).map (fun s => readTapeNat s.Tape) =
      (StateTransition.eval (Turing.TM0.step M) ⟨default, tape⟩).map
        (fun s => readTapeNat s.Tape) := by
  have h := c.eval_config_correct ⟨0, tape⟩
  have hi : c.config ⟨0, tape⟩ = ⟨default, tape⟩ := by
    simp [config, c.start]
  rw [hi] at h
  rw [h, Part.map_map]
  rfl

/-- Exact equality, including divergence; the output tape is unchanged by relabeling. -/
theorem eval_correct (c : Control M) (n : ℕ) :
    c.program.eval n = (Turing.TM0.eval M (encodeNat n)).map readHalfNat := by
  have h := Execution.eval_map (Turing.TM0.step M) c.config c.step_correct (c.program.init n)
  rw [c.init_correct] at h
  simp only [Program.eval, Turing.TM0.eval, h, Part.map_map, Function.comp_def]
  rfl

/-- Any equivalence with a finite initial segment gives a concrete packing. -/
def ofEquiv (n : ℕ) (e : Fin (n + 1) ≃ Λ) (hstart : e 0 = default) : Control M where
  extraStates := n
  label := e
  locate := e.symm
  start := hstart
  closed _ _ _ _ _ := e.apply_symm_apply _

/-- Enumerate a finite inhabited type with its distinguished element at index zero. -/
noncomputable def pointedEnumeration (α : Type*) [Inhabited α] [Finite α] :
    Σ n : ℕ, {e : Fin (n + 1) ≃ α // e 0 = default} := by
  classical
  letI := Fintype.ofFinite α
  have hcard : 0 < Fintype.card α := Fintype.card_pos
  let n := Fintype.card α - 1
  have hn : n + 1 = Fintype.card α := Nat.sub_add_cancel hcard
  let e : Fin (n + 1) ≃ α :=
    (finCongr hn).trans (Fintype.equivFin α).symm
  let e' := e.trans (Equiv.swap (e 0) default)
  exact ⟨n, e', by simp [e']⟩

/-- Finite control always admits a packing; concrete compilers can supply their own enumeration. -/
noncomputable def ofFinite [Finite Λ] : Control M :=
  let e := pointedEnumeration Λ
  ofEquiv e.1 e.2.val e.2.property

/-- Unreachable labels need not form a finite type; a finite closed support suffices. -/
noncomputable def ofSupport (S : Finset Λ) (hS : Turing.TM0.Supports M (S : Set Λ)) :
    Control M := by
  classical
  letI : Inhabited (↥S) := ⟨⟨default, hS.1⟩⟩
  let en := pointedEnumeration (↥S)
  let e := en.2.val
  refine ⟨en.1, (fun q => (e q).val),
    (fun q => if h : q ∈ S then e.symm ⟨q, h⟩ else 0), ?_, ?_⟩
  · exact congrArg Subtype.val en.2.property
  · intro q a q' action h
    have hq' : q' ∈ S := hS.2 h (e q).property
    simp only [dite_eq_left hq', Equiv.apply_symm_apply]

end Control

/-- Every finite-state TM0 over the fixed alphabet has the original finite-table semantics. -/
theorem exists_program_of_finite {Λ : Type*} [Inhabited Λ] [Finite Λ]
    (M : Turing.TM0.Machine Symbol Λ) :
    ∃ p : Program, ∀ n, p.eval n = (Turing.TM0.eval M (encodeNat n)).map readHalfNat :=
  ⟨(Control.ofFinite (M := M)).program, (Control.ofFinite (M := M)).eval_correct⟩

/-- A finite reachable support can be packed even when the ambient label type is infinite. -/
theorem exists_program_of_support {Λ : Type*} [Inhabited Λ]
    (M : Turing.TM0.Machine Symbol Λ) (S : Finset Λ)
    (hS : Turing.TM0.Supports M (S : Set Λ)) :
    ∃ p : Program, ∀ n, p.eval n = (Turing.TM0.eval M (encodeNat n)).map readHalfNat :=
  ⟨(Control.ofSupport S hS).program, (Control.ofSupport S hS).eval_correct⟩

/-- Mathlib's finite-support TM1 compiler lands in the actual finite-table model.
This theorem concerns the fixed alphabet; it does not perform binary I/O adaptation. -/
theorem exists_program_of_tm1 {Λ σ : Type*} [Inhabited Λ] [Inhabited σ] [Finite σ]
    (M : Λ → Turing.TM1.Stmt Symbol Λ σ) (S : Finset Λ)
    (hS : Turing.TM1.Supports M S) :
    ∃ p : Program, ∀ n, p.eval n = (Turing.TM1.eval M (encodeNat n)).map readHalfNat := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨p, hp⟩ := exists_program_of_support (Turing.TM1to0.tr M)
    (Turing.TM1to0.trStmts M S) (Turing.TM1to0.tr_supports M hS)
  exact ⟨p, fun n => (hp n).trans (congrArg (Part.map readHalfNat)
    (Turing.TM1to0.tr_eval M (encodeNat n)))⟩

end EffectiveTopos.Computability.TuringMachine
