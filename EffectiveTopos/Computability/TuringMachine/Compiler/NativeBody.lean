module

public import EffectiveTopos.Computability.TuringMachine.Compiler.UniversalControl
public import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterToCounter
public import EffectiveTopos.Computability.TuringMachine.Compiler.CounterToTM
public import EffectiveTopos.Computability.TuringMachine.Compiler.Boot
public import EffectiveTopos.Computability.TuringMachine.Compiler.Loader

/-!
# Packing the universal controller into a native finite table

The counter compiler, the tape interpreter, the boot routine, and the finite
control packing all preserve complete partial evaluation. This module composes
those verified translations on the actual three-symbol tape representation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.TuringMachine.Compiler

open Turing

/-- The finite-support compiler preserves output from every initial tape. -/
theorem exists_program_of_tm1_tapes {Λ σ : Type*} [Inhabited Λ] [Inhabited σ] [Fintype σ]
    (M : Λ → TM1.Stmt Symbol Λ σ) (S : Finset Λ) (hS : TM1.Supports M S) :
    ∃ p : Program, ∀ tape,
      (StateTransition.eval p.step ⟨0, tape⟩).map (fun c => readTapeNat c.Tape) =
        (StateTransition.eval (TM1.step M) ⟨some default, default, tape⟩).map
          (fun c => readTapeNat c.Tape) := by
  classical
  let ctrl := Control.ofSupport (TM1to0.trStmts M S) (TM1to0.tr_supports M hS)
  refine ⟨ctrl.program, fun tape => ?_⟩
  rw [ctrl.eval_tape_correct]
  have htr := StateTransition.tr_eval' _ _ _ (TM1to0.tr_respects M)
    (⟨some default, default, tape⟩ : TM1.Cfg Symbol Λ σ)
  change StateTransition.eval (TM0.step (TM1to0.tr M))
    (⟨default, tape⟩ : TM0.Cfg Symbol (TM1to0.Λ' M)) = _ at htr
  rw [htr]
  simp only [Part.map_eq_map, Part.map_map]
  rfl

namespace UniversalRegisterProgram

variable (U : UniversalRegisterProgram)

def nativeMachine := Boot.machine (CounterToTM.machine (RegisterToCounter.machine U.machine))

def nativeConfig (c : RegisterControl.Config U.R U.Q) :=
  Boot.renameCfg some (CounterToTM.encode (RegisterToCounter.encode c))

theorem native_eval (c : RegisterControl.Config U.R U.Q) :
    StateTransition.eval (TM1.step U.nativeMachine) (U.nativeConfig c) =
      (RegisterControl.eval U.machine c).map U.nativeConfig := by
  rw [nativeConfig, nativeMachine, Boot.eval_correct, CounterToTM.eval_correct,
    RegisterToCounter.eval_correct, Part.map_map, Part.map_map]
  rfl

theorem native_output (c : RegisterControl.Config U.R U.Q) (hc : c.label = none) :
    readTapeNat (U.nativeConfig c).Tape = decodeSymbols (Word.symbols c.word) := by
  rcases c with ⟨q, regs, word⟩
  dsimp at hc
  subst q
  simp only [nativeConfig, Boot.renameCfg, RegisterToCounter.encode, CounterToTM.encode,
    Option.map_none, CounterTape.tape]
  rw [Unary.right_tape, Unary.right_tape]
  simp only [readTapeNat, Unary.tape, Tape.mk₂, Tape.mk'_right₀, readHalfNat_mk]

theorem native_eval_output (c : RegisterControl.Config U.R U.Q) :
    (StateTransition.eval (TM1.step U.nativeMachine) (U.nativeConfig c)).map
        (fun s => readTapeNat s.Tape) =
      (RegisterControl.eval U.machine c).map
        (fun s => decodeSymbols (Word.symbols s.word)) := by
  rw [U.native_eval, Part.map_map]
  apply Part.ext
  intro y
  simp only [Part.mem_map_iff]
  constructor <;> rintro ⟨s, hs, hy⟩
  · refine ⟨s, hs, ?_⟩
    simpa only [Function.comp_apply, U.native_output s
      (RegisterControl.terminal_of_mem_eval hs)] using hy
  · refine ⟨s, hs, ?_⟩
    simpa only [Function.comp_apply, U.native_output s
      (RegisterControl.terminal_of_mem_eval hs)] using hy

@[simp]
theorem cells_replicate_zero (n : ℕ) :
    CounterTape.cells (List.replicate n 0) = List.replicate n Symbol.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem loaded_cells (e : ℕ) :
    CounterTape.cells (List.ofFn (RegisterToCounter.extend (U.restrict (preset 0 e)))) =
      Loader.cells U.bound e := by
  have hregs : List.ofFn (RegisterToCounter.extend (U.restrict (preset 0 e))) =
      0 :: e :: List.replicate U.bound 0 := by
    have htail : (fun r : Fin U.bound =>
        RegisterToCounter.extend (U.restrict (preset 0 e)) r.succ.succ) = fun _ => 0 := by
      funext r
      simp only [RegisterToCounter.extend]
      split
      · simp [restrict, preset, show r.val + 1 + 1 ≠ 0 by omega,
          show r.val + 1 + 1 ≠ 1 by omega]
      · rfl
    change List.ofFn (fun r : Fin (U.bound + 1 + 1) =>
      RegisterToCounter.extend (U.restrict (preset 0 e)) r) = _
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [htail, List.ofFn_const]
    have h₀ : (0 : Fin (U.bound + 1 + 1)) = U.inputReg.castSucc := rfl
    have h₁ : (0 : Fin (U.bound + 1)).succ = U.indexReg.castSucc := rfl
    rw [h₀, h₁, RegisterToCounter.extend_reg, RegisterToCounter.extend_reg]
    simp [restrict, preset, inputReg, indexReg]
  rw [hregs]
  simp [Loader.cells, List.replicate_succ, List.append_assoc]

theorem boot_reaches (e n : ℕ) :
    Unary.Reaches U.nativeMachine
      (Unary.cfg none .blank []
        ((Loader.cells U.bound e).reverse ++ .zero :: .blank :: encodeNat n))
      (U.nativeConfig (U.initial e n)) := by
  have h := Boot.starts (CounterToTM.machine (RegisterToCounter.machine U.machine))
    (Loader.cells U.bound e) (encodeNat n) (Loader.cells_nonblank _ _)
  have hdefault : (default : CounterToTM.Label (U.R + 1) (RegisterToCounter.Label U.Q)) =
      .dispatch (UniversalControl.Label.input, RegisterToCounter.Phase.dispatch) := rfl
  simpa only [hdefault, nativeMachine, nativeConfig, initial, RegisterToCounter.encode,
    CounterToTM.encode, Boot.renameCfg, Unary.cfg, Option.map_some, CounterTape.tape,
    U.loaded_cells, Word.symbols, encodeNat] using h

/-- A single fixed native table computes reference application after the index loader. -/
theorem exists_native_body : ∃ p : Program, ∀ e n,
    (StateTransition.eval p.step
      ⟨0, Prefix.perform (Loader.actions U.bound e) (Tape.mk₁ (encodeNat n))⟩).map
        (fun s => readTapeNat s.Tape) = Kleene.app e n := by
  obtain ⟨p, hp⟩ := exists_program_of_tm1_tapes U.nativeMachine Finset.univ
    (Boot.supports _)
  refine ⟨p, fun e n => ?_⟩
  rw [hp, Loader.perform_actions]
  have hr := StateTransition.reaches_eval (U.boot_reaches e n)
  change StateTransition.eval (TM1.step U.nativeMachine)
    (⟨some default, default, Unary.tape []
      ((Loader.cells U.bound e).reverse ++ .zero :: .blank :: encodeNat n)⟩ :
      Unary.Cfg _) = _ at hr
  rw [hr, U.native_eval_output, U.eval_correct]

end UniversalRegisterProgram

end EffectiveTopos.Computability.TuringMachine.Compiler
