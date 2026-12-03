module

public import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterUniversality
public import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl
public import EffectiveTopos.Computability.TuringMachine.Compiler.BinaryIO
public import EffectiveTopos.Computability.TuringMachine.Compiler.Finish
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

/-!
# A fixed finite universal register controller with binary I/O

The reference universal register program is enclosed by verified binary input
and output procedures. Every control location and every register is bounded.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.TuringMachine.Compiler.UniversalControl

open ComputabilityEquivalence

inductive Label (L : ℕ) where
  | input | inputCopy (bit : Bool) | inputClear (bit : Bool)
  | inputLoop (bit : Bool) | inputAdd₁ (bit : Bool) | inputAdd₂ (bit : Bool)
  | inputDone (bit : Bool)
  | run (pc : Fin (L + 1))
  | output | outputRestore | outputClear | outputLoop | outputOdd | outputAdd
  | outputEvenDone | outputOddDone | outputTransfer | halt
  deriving DecidableEq, Repr, Fintype

instance {L : ℕ} : Inhabited (Label L) := ⟨.input⟩

end EffectiveTopos.Computability.TuringMachine.Compiler.UniversalControl

namespace EffectiveTopos.Computability.TuringMachine.Compiler.UniversalRegisterProgram

open ComputabilityEquivalence UniversalControl

variable (U : UniversalRegisterProgram)

abbrev R := U.bound + 1
abbrev Q := Label U.program.length

def inputReg : Fin U.R := ⟨0, by (try dsimp only [R] at *); omega⟩
def indexReg : Fin U.R := ⟨1, by have := U.bound_gt; (try dsimp only [R] at *); omega⟩
def outputReg : Fin U.R := ⟨2, by have := U.bound_gt; (try dsimp only [R] at *); omega⟩
def tmpReg : Fin U.R := Fin.last U.bound

def reg (r : ℕ) : Fin U.R := ⟨r % U.R, Nat.mod_lt _ (by (try dsimp only [R] at *); omega)⟩
def pc (q : ℕ) : Fin (U.program.length + 1) :=
  ⟨q % (U.program.length + 1), Nat.mod_lt _ (by (try dsimp only [R] at *); omega)⟩

def machine : U.Q → RegisterControl.Op U.R U.Q
  | .input => .read (.run (U.pc 0)) (.inputCopy false) (.inputCopy true)
  | .inputCopy b => .copy U.inputReg U.tmpReg (.inputClear b)
  | .inputClear b => .clear U.inputReg (.inputLoop b)
  | .inputLoop b => .dec U.tmpReg (.inputDone b) (.inputAdd₁ b)
  | .inputAdd₁ b => .inc U.inputReg (.inputAdd₂ b)
  | .inputAdd₂ b => .inc U.inputReg (.inputLoop b)
  | .inputDone b => if b then .inc U.inputReg .input else .jump .input
  | .run q => match Register.fetch U.program q.val with
    | none => .jump .output
    | some (.zero r) => .clear (U.reg r) (.run (U.pc (q.val + 1)))
    | some (.succ r) => .inc (U.reg r) (.run (U.pc (q.val + 1)))
    | some (.copy src dst) => .copy (U.reg src) (U.reg dst) (.run (U.pc (q.val + 1)))
    | some (.jumpEq r s target) => .test (U.reg r) (U.reg s) (.run (U.pc target))
        (.run (U.pc (q.val + 1)))
  | .output => .dec U.outputReg .halt .outputRestore
  | .outputRestore => .inc U.outputReg .outputClear
  | .outputClear => .clear U.tmpReg .outputLoop
  | .outputLoop => .dec U.outputReg .outputEvenDone .outputOdd
  | .outputOdd => .dec U.outputReg .outputOddDone .outputAdd
  | .outputAdd => .inc U.tmpReg .outputLoop
  | .outputEvenDone => .emit false .outputTransfer
  | .outputOddDone => .emit true .outputTransfer
  | .outputTransfer => .copy U.tmpReg U.outputReg .output
  | .halt => .halt

def restrict (regs : Register.Registers) : Fin U.R → ℕ := fun r => regs r.val

def runConfig (c : Register.Config) (hc : c.pc ≤ U.program.length) :
    RegisterControl.Config U.R U.Q :=
  ⟨some (.run ⟨c.pc, Nat.lt_succ_of_le hc⟩), U.restrict c.regs, []⟩

@[simp]
theorem reg_val_of_lt (r : ℕ) (hr : r < U.R) : (U.reg r).val = r := Nat.mod_eq_of_lt hr

@[simp]
theorem pc_val_of_le (q : ℕ) (hq : q ≤ U.program.length) : (U.pc q).val = q :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hq)

@[simp]
theorem restrict_reg (regs : Register.Registers) (r : ℕ) (hr : r < U.R) :
    U.restrict regs (U.reg r) = regs r := by simp [restrict, hr]

theorem restrict_write (regs : Register.Registers) (r v : ℕ) (hr : r < U.R) :
    U.restrict (Register.write regs r v) = Function.update (U.restrict regs) (U.reg r) v := by
  ext i
  simp only [restrict, Register.write, Function.update_apply]
  have he : i = U.reg r ↔ i.val = r := by
    rw [Fin.ext_iff, U.reg_val_of_lt r hr]
  simp only [he]

theorem input_correct (regs : Fin U.R → ℕ) (n : ℕ) (h₀ : regs U.inputReg = 0)
    (ht : regs U.tmpReg = 0) :
    RegisterControl.Reaches U.machine ⟨some .input, regs, n.bits⟩
      ⟨some (.run (U.pc 0)), Function.update regs U.inputReg n, []⟩ := by
  have hn : U.inputReg ≠ U.tmpReg := by
    intro h
    have := congrArg Fin.val h
    have := U.bound_gt
    simp [inputReg, tmpReg] at *
    (try dsimp only [R] at *); omega
  simpa only [h₀, BinaryIO.accumulate_bits] using
    BinaryIO.input_correct U.machine .input (.run (U.pc 0)) .inputCopy .inputClear
      .inputLoop .inputAdd₁ .inputAdd₂ .inputDone U.inputReg U.tmpReg hn
      rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) regs n.bits ht

theorem output_correct (regs : Fin U.R → ℕ) (word : List Bool) :
    ∃ out, RegisterControl.Reaches U.machine ⟨some .output, regs, word⟩
      ⟨none, out, word ++ (regs U.outputReg).bits⟩ := by
  have hn : U.outputReg ≠ U.tmpReg := by
    intro h
    have := congrArg Fin.val h
    have := U.bound_gt
    simp [outputReg, tmpReg] at *
    (try dsimp only [R] at *); omega
  exact BinaryIO.output_correct U.machine .output .outputRestore .outputClear .outputLoop
    .outputOdd .outputAdd .outputEvenDone .outputOddDone .outputTransfer .halt
    U.outputReg U.tmpReg hn rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl regs word


theorem source_step_correct (c d : Register.Config)
    (hc : c.pc ≤ U.program.length) (ht : c.regs U.bound = 0)
    (hs : Register.step U.program c = some d) :
    ∃ hd : d.pc ≤ U.program.length, d.regs U.bound = 0 ∧
      RegisterControl.step U.machine (U.runConfig c hc) = some (U.runConfig d hd) := by
  have hd := Register.pc_le_of_stepRel U.targets le_rfl hs
  cases hf : Register.fetch U.program c.pc with
  | none => simp [Register.step, hf] at hs
  | some instr =>
    have hi : instr ∈ U.program := by
      exact List.mem_of_getElem? ((Register.fetch_eq_getElem? U.program c.pc) ▸ hf)
    have hm := U.mentions instr hi
    have hlt : c.pc < U.program.length := by
      exact (List.getElem?_eq_some_iff.mp
        ((Register.fetch_eq_getElem? U.program c.pc) ▸ hf)).1
    have hnext : c.pc + 1 < U.program.length + 1 := by (try dsimp only [R] at *); omega
    have he : d = Register.execInstr instr c := by
      simpa [Register.step, hf] using hs.symm
    subst d
    cases instr with
    | zero r =>
      have hr : r < U.R := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      have hn : U.bound ≠ r := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      refine ⟨hd, ?_, ?_⟩
      · simp [Register.execInstr, Register.write, hn, ht]
      · simp [runConfig, RegisterControl.step, machine, hf, Register.execInstr,
          U.restrict_write c.regs r 0 hr, pc, Nat.mod_eq_of_lt hnext]
    | succ r =>
      have hr : r < U.R := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      have hn : U.bound ≠ r := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      refine ⟨hd, ?_, ?_⟩
      · simp [Register.execInstr, Register.write, hn, ht]
      · simp [runConfig, RegisterControl.step, machine, hf, Register.execInstr,
          U.restrict_write c.regs r (c.regs r + 1) hr, U.restrict_reg c.regs r hr,
          pc, Nat.mod_eq_of_lt hnext]
    | copy src dst =>
      have hsrc : src < U.R := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      have hdst : dst < U.R := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      have hn : U.bound ≠ dst := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      refine ⟨hd, ?_, ?_⟩
      · simp [Register.execInstr, Register.write, hn, ht]
      · simp [runConfig, RegisterControl.step, machine, hf, Register.execInstr,
          U.restrict_write c.regs dst (c.regs src) hdst, U.restrict_reg c.regs src hsrc,
          pc, Nat.mod_eq_of_lt hnext]
    | jumpEq r s target =>
      have hr : r < U.R := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      have hs' : s < U.R := by
        dsimp [Register.Instr.MentionsLT] at hm
        (try dsimp only [R] at *)
        omega
      have htarget : target < U.program.length + 1 := by
        have := U.targets (.jumpEq r s target) hi
        dsimp [Register.Instr.TargetsLE] at this
        (try dsimp only [R] at *); omega
      refine ⟨hd, ?_, ?_⟩
      · by_cases hv : c.regs r = c.regs s <;> simp [Register.execInstr, hv, ht]
      · by_cases hv : c.regs r = c.regs s <;>
          simp [runConfig, RegisterControl.step, machine, hf, Register.execInstr,
            U.restrict_reg c.regs r hr, U.restrict_reg c.regs s hs', hv,
            pc, Nat.mod_eq_of_lt hnext, Nat.mod_eq_of_lt htarget]

/-- The source interpreter and the binary controller are related at instruction boundaries. -/
def Rel : Register.Config ⊕ Register.Config → RegisterControl.Config U.R U.Q → Prop
  | .inl c, t => ∃ hc : c.pc ≤ U.program.length,
      c.regs U.bound = 0 ∧ U.runConfig c hc = t
  | .inr c, t => t.label = none ∧ t.word = (c.regs 2).bits

theorem respects :
    StateTransition.Respects (Execution.finishStep (Register.step U.program) id)
      (RegisterControl.step U.machine) U.Rel := by
  intro a b hab
  cases a with
  | inr c =>
    rcases b with ⟨q, regs, word⟩
    obtain ⟨hq, _⟩ := hab
    simp only at hq
    subst q
    rfl
  | inl c =>
    obtain ⟨hc, ht, rfl⟩ := hab
    cases hs : Register.step U.program c with
    | some d =>
      obtain ⟨hd, htd, hstep⟩ := U.source_step_correct c d hc ht hs
      simp only [Execution.finishStep, hs, Rel]
      refine ⟨U.runConfig d hd, ⟨hd, htd, rfl⟩, ?_⟩
      exact Relation.TransGen.single hstep
    | none =>
      have hf : Register.fetch U.program c.pc = none := by
        simpa [Register.step] using hs
      have hp : c.pc = U.program.length := by
        have hh : Register.Halted U.program c := hs
        have := Register.halted_iff_length_le.mp hh
        (try dsimp only [R] at *); omega
      have hstart : RegisterControl.step U.machine (U.runConfig c hc) =
          some ⟨some .output, U.restrict c.regs, []⟩ := by
        simp [runConfig, RegisterControl.step, machine, hf]
      obtain ⟨out, hout⟩ := U.output_correct (U.restrict c.regs) []
      simp only [Execution.finishStep, hs, Rel, id_eq]
      refine ⟨⟨none, out, (c.regs 2).bits⟩, ⟨rfl, rfl⟩, ?_⟩
      refine Relation.TransGen.head'_iff.mpr ⟨_, hstart, ?_⟩
      simpa only [RegisterControl.Reaches, StateTransition.Reaches, List.nil_append,
        restrict, outputReg] using hout


def preset (n e : ℕ) : Register.Registers := fun r => if r = 0 then n else if r = 1 then e else 0

def initial (e n : ℕ) : RegisterControl.Config U.R U.Q :=
  ⟨some .input, U.restrict (preset 0 e), n.bits⟩

theorem initial_reaches (e n : ℕ) :
    RegisterControl.Reaches U.machine (U.initial e n)
      (U.runConfig ⟨0, preset n e⟩ (Nat.zero_le _)) := by
  have h₀ : U.restrict (preset 0 e) U.inputReg = 0 := by simp [restrict, inputReg, preset]
  have ht : U.restrict (preset 0 e) U.tmpReg = 0 := by
    have hb := U.bound_gt
    simp [restrict, tmpReg, preset, show U.bound ≠ 0 by omega,
      show U.bound ≠ 1 by omega]
  have hh := U.input_correct (U.restrict (preset 0 e)) n h₀ ht
  have he : Function.update (U.restrict (preset 0 e)) U.inputReg n =
      U.restrict (preset n e) := by
    ext r
    by_cases hr : r.val = 0
    · have he : r = U.inputReg := Fin.ext hr
      simp [he, restrict, inputReg, preset]
    · have he : r ≠ U.inputReg := fun h => hr (congrArg Fin.val h)
      simp [Function.update_of_ne he, restrict, preset, hr]
  simpa only [initial, runConfig, he, pc, Nat.zero_mod] using hh

theorem mem_source_eval_iff (e n : ℕ) (out : Register.Config) :
    out ∈ StateTransition.eval (Register.step U.program) ⟨0, preset n e⟩ ↔
      out.pc = U.program.length ∧ Register.BlockTrans U.program (preset n e) out.regs := by
  rw [StateTransition.mem_eval]
  constructor
  · rintro ⟨hr, hh⟩
    have hr' : Register.Reaches U.program ⟨0, preset n e⟩ out := by
      exact Relation.ReflTransGen.mono (p := Register.StepRel U.program)
        (fun _ _ h => Option.mem_def.mp h) _ _ hr
    have hp := Register.halted_pc_eq U.targets (Nat.zero_le _) hr' hh
    refine ⟨hp, ?_⟩
    rcases out with ⟨q, regs⟩
    dsimp at hp
    subst q
    exact hr'
  · rintro ⟨hp, hr⟩
    rcases out with ⟨q, regs⟩
    dsimp at hp
    subst q
    refine ⟨?_, Register.halted_iff_length_le.mpr le_rfl⟩
    exact Relation.ReflTransGen.mono (r := Register.StepRel U.program)
      (fun _ _ h => Option.mem_def.mpr h) _ _ hr

/-- The complete partial output of the binary controller is reference universal application. -/
theorem eval_correct (e n : ℕ) :
    (RegisterControl.eval U.machine (U.initial e n)).map
      (fun c => decodeSymbols (Word.symbols c.word)) = Kleene.app e n := by
  have hrun := StateTransition.reaches_eval (U.initial_reaches e n)
  change StateTransition.eval (RegisterControl.step U.machine) (U.initial e n) = _ at hrun
  rw [RegisterControl.eval, hrun]
  have htmp : preset n e U.bound = 0 := by
    have hb := U.bound_gt
    simp [preset, show U.bound ≠ 0 by omega,
      show U.bound ≠ 1 by omega]
  have hrel : U.Rel (.inl ⟨0, preset n e⟩)
      (U.runConfig ⟨0, preset n e⟩ (Nat.zero_le _)) := ⟨Nat.zero_le _, htmp, rfl⟩
  have hspec := U.spec n e (preset n e) (by simp [preset]) (by simp [preset])
    (fun j hj _ => by simp [preset, show j ≠ 0 by omega,
      show j ≠ 1 by omega])
  apply Part.ext
  intro y
  constructor
  · intro hy
    obtain ⟨final, hf, hv⟩ := (Part.mem_map_iff _).mp hy
    obtain ⟨src, hsrc, hs⟩ := StateTransition.tr_eval_rev U.respects hrel hf
    rw [Execution.finish_eval] at hs
    obtain ⟨out, hout, heq⟩ := (Part.mem_map_iff _).mp hs
    change Sum.inr out = src at heq
    subst src
    have hword : final.word = (out.regs 2).bits := hsrc.2
    have hvalue : out.regs 2 = y := by
      rw [hword] at hv
      exact (decodeSymbols_encodeNat (out.regs 2)).symm.trans hv
    exact (hspec y).mpr ⟨out.regs, ((U.mem_source_eval_iff e n out).mp hout).2, hvalue⟩
  · intro hy
    obtain ⟨regs, hr, hv⟩ := (hspec y).mp hy
    let out : Register.Config := ⟨U.program.length, regs⟩
    have hout : out ∈ StateTransition.eval (Register.step U.program) ⟨0, preset n e⟩ :=
      (U.mem_source_eval_iff e n out).mpr ⟨rfl, hr⟩
    have hs : Sum.inr out ∈ StateTransition.eval
        (Execution.finishStep (Register.step U.program) id) (Sum.inl ⟨0, preset n e⟩) := by
      rw [Execution.finish_eval]
      exact (Part.mem_map_iff _).mpr ⟨out, hout, rfl⟩
    obtain ⟨final, hfinal, hf⟩ := StateTransition.tr_eval U.respects hrel hs
    refine (Part.mem_map_iff _).mpr ⟨final, hf, ?_⟩
    rw [hfinal.2]
    exact (decodeSymbols_encodeNat (out.regs 2)).trans hv

end EffectiveTopos.Computability.TuringMachine.Compiler.UniversalRegisterProgram
