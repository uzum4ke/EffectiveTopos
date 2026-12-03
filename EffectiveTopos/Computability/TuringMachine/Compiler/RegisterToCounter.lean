module

public import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl
public import EffectiveTopos.Computability.TuringMachine.Compiler.CounterMacros
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# Register control lowered to increment and decrement

One extra register is reserved as scratch space. Copy and equality routines
restore every source register and clear the scratch register before returning.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.TuringMachine.Compiler.RegisterToCounter

inductive Phase where
  | dispatch | clear | copyClear | copyDrain | copyAddDst | copyAddTmp
  | copyRestore | copyRestoreInc
  | compare | zeroA | tryB | save | fixA | fixB
  | restoreEq | addAE | addBE | restoreNe | addAN | addBN
  deriving DecidableEq, Repr, Fintype

instance : Inhabited Phase := ⟨.dispatch⟩

abbrev Label (Λ : Type*) := Λ × Phase

def extend {R : ℕ} (regs : Fin R → ℕ) (i : Fin (R + 1)) : ℕ :=
  if h : i.val < R then regs ⟨i.val, h⟩ else 0

@[simp]
theorem extend_reg {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    extend regs r.castSucc = regs r := by simp [extend, r.isLt]

@[simp]
theorem extend_tmp {R : ℕ} (regs : Fin R → ℕ) : extend regs (Fin.last R) = 0 := by
  simp [extend]

@[simp]
theorem reg_ne_tmp {R : ℕ} (r : Fin R) : r.castSucc ≠ Fin.last R := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

@[simp]
theorem extend_update {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) (v : ℕ) :
    extend (Function.update regs r v) = Function.update (extend regs) r.castSucc v := by
  ext i
  by_cases hi : i.val < R
  · simp [extend, hi, Function.update_apply, Fin.ext_iff]
  · have hn : i ≠ r.castSucc := by intro h; subst i; exact hi r.isLt
    simp [extend, hi, Function.update_of_ne hn]

def encode {R : ℕ} {Λ : Type*} (c : RegisterControl.Config R Λ) :
    Counter.Config (R + 1) (Label Λ) :=
  ⟨c.label.map (fun q => (q, .dispatch)), extend c.regs, c.word⟩

def machine {R : ℕ} {Λ : Type*} (M : Λ → RegisterControl.Op R Λ) :
    Label Λ → Counter.Op (R + 1) (Label Λ)
  | (q, phase) =>
    let t := Fin.last R
    let entry := fun q => (q, Phase.dispatch)
    match phase, M q with
    | .dispatch, .jump next => .jump (entry next)
    | .dispatch, .inc r next => .inc r.castSucc (entry next)
    | .dispatch, .dec r zero positive => .dec r.castSucc (entry zero) (entry positive)
    | .dispatch, .clear _ _ => .jump (q, .clear)
    | .clear, .clear r next => .dec r.castSucc (entry next) (q, .clear)
    | .dispatch, .copy src dst next =>
      .jump (if src = dst then entry next else (q, .copyClear))
    | .dispatch, .test r s equal _ =>
      .jump (if r = s then entry equal else (q, .compare))
    | .dispatch, .read empty zero one => .read (entry empty) (entry zero) (entry one)
    | .dispatch, .emit bit next => .emit bit (entry next)
    | .copyClear, .copy _ dst _ => .dec dst.castSucc (q, .copyDrain) (q, .copyClear)
    | .copyDrain, .copy src _ _ => .dec src.castSucc (q, .copyRestore) (q, .copyAddDst)
    | .copyAddDst, .copy _ dst _ => .inc dst.castSucc (q, .copyAddTmp)
    | .copyAddTmp, .copy .. => .inc t (q, .copyDrain)
    | .copyRestore, .copy _ _ next => .dec t (entry next) (q, .copyRestoreInc)
    | .copyRestoreInc, .copy src _ _ => .inc src.castSucc (q, .copyRestore)
    | .compare, .test a _ _ _ => .dec a.castSucc (q, .zeroA) (q, .tryB)
    | .zeroA, .test _ b _ _ => .dec b.castSucc (q, .restoreEq) (q, .fixB)
    | .tryB, .test _ b _ _ => .dec b.castSucc (q, .fixA) (q, .save)
    | .save, .test .. => .inc t (q, .compare)
    | .fixA, .test a _ _ _ => .inc a.castSucc (q, .restoreNe)
    | .fixB, .test _ b _ _ => .inc b.castSucc (q, .restoreNe)
    | .restoreEq, .test _ _ equal _ => .dec t (entry equal) (q, .addAE)
    | .addAE, .test a _ _ _ => .inc a.castSucc (q, .addBE)
    | .addBE, .test _ b _ _ => .inc b.castSucc (q, .restoreEq)
    | .restoreNe, .test _ _ _ different => .dec t (entry different) (q, .addAN)
    | .addAN, .test a _ _ _ => .inc a.castSucc (q, .addBN)
    | .addBN, .test _ b _ _ => .inc b.castSucc (q, .restoreNe)
    | _, _ => .halt


theorem clear_correct {R : ℕ} {Λ : Type*} (M : Λ → RegisterControl.Op R Λ)
    (q next : Λ) (r : Fin R) (hm : M q = .clear r next)
    (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (Counter.step (machine M)) (encode ⟨some q, regs, word⟩)
      (encode ⟨some next, Function.update regs r 0, word⟩) := by
  have hd : Counter.step (machine M) (encode ⟨some q, regs, word⟩) =
      some ⟨some (q, Phase.clear), extend regs, word⟩ := by
    simp [Counter.step, machine, encode, hm]
  have hc := Counter.clear_correct (machine M) (q, .clear) (next, .dispatch) r.castSucc
    (by simp [machine, hm]) (extend regs) word
  refine Relation.TransGen.head'_iff.mpr ⟨_, hd, ?_⟩
  simpa only [Counter.Reaches, StateTransition.Reaches, encode, Option.map_some,
    extend_update] using hc

theorem copy_correct {R : ℕ} {Λ : Type*} (M : Λ → RegisterControl.Op R Λ)
    (q next : Λ) (src dst : Fin R) (hm : M q = .copy src dst next)
    (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (Counter.step (machine M)) (encode ⟨some q, regs, word⟩)
      (encode ⟨some next, Function.update regs dst (regs src), word⟩) := by
  by_cases hsd : src = dst
  · subst dst
    apply Relation.TransGen.single
    simp [Counter.step, machine, encode, hm]
  have hd : Counter.step (machine M) (encode ⟨some q, regs, word⟩) =
      some ⟨some (q, Phase.copyClear), extend regs, word⟩ := by
    simp [Counter.step, machine, encode, hm, hsd]
  have hsd' : src.castSucc ≠ dst.castSucc := by simpa using hsd
  have hc := Counter.copy_correct (machine M) (q, .copyClear) (q, .copyDrain)
    (q, .copyAddDst) (q, .copyAddTmp) (q, .copyRestore) (q, .copyRestoreInc)
    (next, .dispatch) src.castSucc dst.castSucc (Fin.last R) hsd'
    (reg_ne_tmp src) (reg_ne_tmp dst) (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (extend regs) word (extend_tmp regs)
  refine Relation.TransGen.head'_iff.mpr ⟨_, hd, ?_⟩
  simpa only [Counter.Reaches, StateTransition.Reaches, encode, Option.map_some,
    extend_update, extend_reg] using hc

theorem test_correct {R : ℕ} {Λ : Type*} (M : Λ → RegisterControl.Op R Λ)
    (q equal different : Λ) (a b : Fin R) (hm : M q = .test a b equal different)
    (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (Counter.step (machine M)) (encode ⟨some q, regs, word⟩)
      (encode ⟨some (if regs a = regs b then equal else different), regs, word⟩) := by
  by_cases hab : a = b
  · subst b
    apply Relation.TransGen.single
    simp [Counter.step, machine, encode, hm]
  have hd : Counter.step (machine M) (encode ⟨some q, regs, word⟩) =
      some ⟨some (q, Phase.compare), extend regs, word⟩ := by
    simp [Counter.step, machine, encode, hm, hab]
  have hab' : a.castSucc ≠ b.castSucc := by simpa using hab
  have hc := Counter.compare_correct (machine M) (q, .compare) (q, .zeroA) (q, .tryB)
    (q, .save) (q, .fixA) (q, .fixB) (q, .restoreEq) (q, .addAE) (q, .addBE)
    (equal, .dispatch) (q, .restoreNe) (q, .addAN) (q, .addBN) (different, .dispatch)
    a.castSucc b.castSucc (Fin.last R) hab' (reg_ne_tmp a) (reg_ne_tmp b)
    (by simp [machine, hm]) (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (by simp [machine, hm]) (by simp [machine, hm])
    (extend regs) word
  have he : Function.update (Function.update (Function.update (extend regs) (Fin.last R) 0)
      a.castSucc (extend regs a.castSucc + extend regs (Fin.last R)))
      b.castSucc (extend regs b.castSucc + extend regs (Fin.last R)) = extend regs := by
    have ht : Function.update (extend regs) (Fin.last R) 0 = extend regs := by
      simpa only [extend_tmp] using Function.update_eq_self (Fin.last R) (extend regs)
    rw [ht]
    simp only [extend_tmp, Nat.add_zero, Function.update_eq_self]
  rw [he] at hc
  simp only [extend_reg] at hc
  refine Relation.TransGen.head'_iff.mpr ⟨_, hd, ?_⟩
  by_cases hv : regs a = regs b <;>
    simpa only [Counter.Reaches, StateTransition.Reaches, encode, Option.map_some,
      hv, ite_true, ite_false] using hc

theorem respects {R : ℕ} {Λ : Type*} (M : Λ → RegisterControl.Op R Λ) :
    StateTransition.Respects (RegisterControl.step M) (Counter.step (machine M))
      (fun a b => encode a = b) := by
  apply StateTransition.fun_respects.mpr
  rintro ⟨q, regs, word⟩
  cases q with
  | none => rfl
  | some q =>
    cases hm : M q with
    | clear r next =>
      simpa only [RegisterControl.step, hm, StateTransition.FRespects] using
        clear_correct M q next r hm regs word
    | copy src dst next =>
      simpa only [RegisterControl.step, hm, StateTransition.FRespects] using
        copy_correct M q next src dst hm regs word
    | test a b equal different =>
      simpa only [RegisterControl.step, hm, StateTransition.FRespects] using
        test_correct M q equal different a b hm regs word
    | dec r zero positive =>
      by_cases hr : regs r = 0 <;>
        simp only [RegisterControl.step, hm, hr, ite_true, ite_false, StateTransition.FRespects] <;>
        apply Relation.TransGen.single <;>
        simp [Counter.step, machine, encode, hm, hr]
    | read empty zero one =>
      simp only [RegisterControl.step, hm, StateTransition.FRespects]
      apply Relation.TransGen.single
      cases hw : word.getLast? with
      | none => simp [Counter.step, machine, encode, hm, hw]
      | some bit => cases bit <;> simp [Counter.step, machine, encode, hm, hw]
    | jump next | inc r next | emit bit next | halt =>
      simp only [RegisterControl.step, hm, StateTransition.FRespects]
      apply Relation.TransGen.single
      simp [Counter.step, machine, encode, hm]

theorem eval_correct {R : ℕ} {Λ : Type*} (M : Λ → RegisterControl.Op R Λ)
    (c : RegisterControl.Config R Λ) :
    Counter.eval (machine M) (encode c) = (RegisterControl.eval M c).map encode :=
  StateTransition.tr_eval' _ _ _ (respects M) c

end EffectiveTopos.Computability.TuringMachine.Compiler.RegisterToCounter
