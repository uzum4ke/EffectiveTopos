module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Counter
public import EffectiveTopos.Computability.TuringMachine.Compiler.CounterTape
public import EffectiveTopos.Computability.TuringMachine.Compiler.Word
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

/-!
# Compiling finite counter control to the native tape

All target procedures use the native three-symbol alphabet and a single finite
scratch symbol. Each source instruction has finitely many microcode locations;
register addressing counts down through a finite initial segment.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.TuringMachine.Compiler.CounterToTM

open Turing

inductive Label (R : ℕ) (Λ : Type*) where
  | dispatch (q : Λ)
  | seek (q : Λ) (remaining : Fin (R + 1))
  | scan (q : Λ) (remaining : Fin (R + 1))
  | operate (q : Λ)
  | insert (q : Λ)
  | homeInc (q : Λ)
  | delete (q : Λ)
  | homeZero (q : Λ)
  | homePos (q : Λ)
  | wordScan (q : Λ)
  | readEnd (q : Λ)
  | returnZero (q : Λ)
  | returnOne (q : Λ)
  | emitEnd (q : Λ)
  | emitReturn (q : Λ)
  deriving DecidableEq, Repr, Fintype

instance {R : ℕ} {Λ : Type*} [Inhabited Λ] : Inhabited (Label R Λ) := ⟨.dispatch default⟩

def machine {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ) :
    Label R Λ → Unary.Stmt (Label R Λ)
  | .dispatch q => match M q with
    | .jump next => Unary.go (.dispatch next)
    | .inc r _ | .dec r _ _ => Unary.go (.seek q ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
    | .read .. | .emit .. => .move .right (.move .right (Unary.go (.wordScan q)))
    | .halt => .move .right (.move .right .halt)
  | .seek q i => if i.val = 0 then Unary.go (.operate q)
    else Unary.seekStmt (.scan q ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
  | .scan q i => Unary.leftScanStmt (.scan q i) (.seek q i)
  | .operate q => match M q with
    | .inc .. => Unary.incrementStmt (.insert q)
    | .dec .. => Unary.decrementStmt (.delete q) (.homeZero q)
    | _ => .halt
  | .insert q => Unary.insertStmt (.insert q) (.homeInc q)
  | .homeInc q => match M q with
    | .inc _ next => Unary.homeStmt (.homeInc q) (.dispatch next)
    | _ => .halt
  | .delete q => Unary.deleteStmt (.delete q) (.homePos q)
  | .homeZero q => match M q with
    | .dec _ zero _ => Unary.homeStmt (.homeZero q) (.dispatch zero)
    | _ => .halt
  | .homePos q => match M q with
    | .dec _ _ positive => Unary.homeStmt (.homePos q) (.dispatch positive)
    | _ => .halt
  | .wordScan q => match M q with
    | .read .. => Word.rightStmt (.wordScan q) (.readEnd q)
    | .emit .. => Word.rightStmt (.wordScan q) (.emitEnd q)
    | _ => .halt
  | .readEnd q => match M q with
    | .read empty _ _ => Word.readStmt (.dispatch empty) (.returnZero q) (.returnOne q)
    | _ => .halt
  | .returnZero q => match M q with
    | .read _ zero _ => Word.returnStmt (.returnZero q) (.dispatch zero)
    | _ => .halt
  | .returnOne q => match M q with
    | .read _ _ one => Word.returnStmt (.returnOne q) (.dispatch one)
    | _ => .halt
  | .emitEnd q => match M q with
    | .emit bit _ => Word.emitStmt (.emitReturn q) bit
    | _ => .halt
  | .emitReturn q => match M q with
    | .emit _ next => Word.returnStmt (.emitReturn q) (.dispatch next)
    | _ => .halt

def encode {R : ℕ} {Λ : Type*} (c : Counter.Config R Λ) :
    TM1.Cfg Symbol (Label R Λ) Symbol where
  l := c.label.map Label.dispatch
  var := .blank
  Tape := match c.label with
    | some _ => CounterTape.tape c.regs (Word.symbols c.word)
    | none => ((CounterTape.tape c.regs (Word.symbols c.word)).move .right).move .right

theorem seek_cells {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ) (q : Λ)
    (i : ℕ) (hi : i < R + 1) (regs : List ℕ) (hr : i ≤ regs.length)
    (right : List Symbol) (v : Symbol) :
    Unary.Reaches (machine M)
      (Unary.cfg (.seek q ⟨i, hi⟩) v (CounterTape.cells regs) (.zero :: right))
      (Unary.cfg (.operate q) v (CounterTape.cells (regs.drop i))
        ((CounterTape.cells (regs.take i)).reverse ++ .zero :: right)) := by
  induction i generalizing regs right with
  | zero =>
    apply Unary.reaches_step (machine M)
    simp [Unary.cfg, TM1.step, machine, Unary.go, TM1.stepAux]
  | succ i ih =>
    cases regs with
    | nil => simp at hr
    | cons n regs =>
      have hi' : i < R + 1 := by omega
      have hs := Unary.seek_correct (machine M)
        (.seek q ⟨i + 1, hi⟩) (.scan q ⟨i, hi'⟩) (.seek q ⟨i, hi'⟩)
        (by simp [machine]) (by rfl) n (CounterTape.cells regs) right .zero v
      have ht := ih hi' regs (by simpa using Nat.le_of_succ_le_succ hr)
        (List.replicate n .one ++ .zero :: right)
      have hs' : Unary.Reaches (machine M)
          (Unary.cfg (.seek q ⟨i + 1, hi⟩) v (CounterTape.cells (n :: regs)) (.zero :: right))
          (Unary.cfg (.seek q ⟨i, hi'⟩) v (CounterTape.cells regs)
            (.zero :: (List.replicate n .one ++ .zero :: right))) := by
        exact Relation.TransGen.to_reflTransGen hs
      refine hs'.trans ?_
      simpa only [Unary.Reaches, StateTransition.Reaches, List.drop_succ_cons,
        List.take_succ_cons, CounterTape.cells_cons, List.reverse_append,
        List.reverse_cons, List.reverse_replicate, List.append_assoc,
        List.cons_append, List.nil_append] using ht

theorem supports {R : ℕ} {Λ : Type*} [Inhabited Λ] [Fintype Λ]
    (M : Λ → Counter.Op R Λ) : TM1.Supports (machine M) Finset.univ := by
  have hall (s : Unary.Stmt (Label R Λ)) : TM1.SupportsStmt Finset.univ s := by
    induction s <;> simp_all [TM1.SupportsStmt]
  exact ⟨Finset.mem_univ _, fun q _ => hall _⟩

theorem inc_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q next : Λ) (r : Fin R) (hm : M q = .inc r next)
    (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word⟩)
      (encode ⟨some next, Function.update regs r (regs r + 1), word⟩) := by
  have hd : TM1.step (machine M) (encode ⟨some q, regs, word⟩) =
      some (Unary.cfg (.seek q ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) .blank
        (CounterTape.cells (List.ofFn regs)) (.zero :: .blank :: Word.symbols word)) := by
    simp [encode, CounterTape.tape, Unary.cfg, TM1.step, machine, hm, TM1.stepAux, Unary.go]
  have hs := seek_cells M q r.val (Nat.lt_succ_of_lt r.isLt) (List.ofFn regs)
    (by simp) (.blank :: Word.symbols word) .blank
  have hl : Unary.nonblank (CounterTape.cells ((List.ofFn regs).drop r.val)) := by simp
  have hr : Unary.nonblank (CounterTape.registerPrefix regs r).reverse := by
    simpa only [Unary.nonblank, List.mem_reverse]
      using CounterTape.prefix_nonblank regs r
  have hi := Unary.increment_correct (machine M) (.operate q) (.insert q) (.homeInc q)
    (.dispatch next) (by simp [machine, hm]) rfl (by simp [machine, hm])
    (CounterTape.cells ((List.ofFn regs).drop r.val))
    (CounterTape.registerPrefix regs r).reverse (Word.symbols word) hl hr
  have hi' : Unary.Reaches (machine M)
      (Unary.cfg (.operate q) .blank (CounterTape.cells ((List.ofFn regs).drop r.val))
        ((CounterTape.registerPrefix regs r).reverse ++ .zero :: .blank :: Word.symbols word))
      (encode ⟨some next, Function.update regs r (regs r + 1), word⟩) := by
    simpa only [Unary.Reaches, StateTransition.Reaches, encode, Option.map_some,
      CounterTape.tape, CounterTape.cells_ofFn_inc, List.reverse_reverse, Unary.cfg]
      using Relation.TransGen.to_reflTransGen hi
  exact Relation.TransGen.head'_iff.mpr ⟨_, hd, hs.trans hi'⟩

theorem dec_zero_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q zero positive : Λ) (r : Fin R) (hm : M q = .dec r zero positive)
    (regs : Fin R → ℕ) (word : List Bool) (hz : regs r = 0) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word⟩) (encode ⟨some zero, regs, word⟩) := by
  have hd : TM1.step (machine M) (encode ⟨some q, regs, word⟩) =
      some (Unary.cfg (.seek q ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) .blank
        (CounterTape.cells (List.ofFn regs)) (.zero :: .blank :: Word.symbols word)) := by
    simp [encode, CounterTape.tape, Unary.cfg, TM1.step, machine, hm, TM1.stepAux, Unary.go]
  have hs := seek_cells M q r.val (Nat.lt_succ_of_lt r.isLt) (List.ofFn regs)
    (by simp) (.blank :: Word.symbols word) .blank
  have hr : Unary.nonblank (CounterTape.registerPrefix regs r).reverse := by
    simpa only [Unary.nonblank, List.mem_reverse]
      using CounterTape.prefix_nonblank regs r
  have hi := Unary.decrement_zero_correct (machine M) (.operate q) (.delete q) (.homeZero q)
    (.dispatch zero) (by simp [machine, hm]) (by simp [machine, hm])
    (CounterTape.registerSuffix regs r) (CounterTape.registerPrefix regs r).reverse
    (Word.symbols word) hr
  have hi' : Unary.Reaches (machine M)
      (Unary.cfg (.operate q) .blank (CounterTape.cells ((List.ofFn regs).drop r.val))
        ((CounterTape.registerPrefix regs r).reverse ++ .zero :: .blank :: Word.symbols word))
      (encode ⟨some zero, regs, word⟩) := by
    simpa [Unary.Reaches, StateTransition.Reaches, encode, CounterTape.tape,
      CounterTape.cells_ofFn_drop, CounterTape.cells_ofFn_split regs r, hz, Unary.cfg]
      using Relation.TransGen.to_reflTransGen hi
  exact Relation.TransGen.head'_iff.mpr ⟨_, hd, hs.trans hi'⟩

theorem dec_pos_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q zero positive : Λ) (r : Fin R) (hm : M q = .dec r zero positive)
    (regs : Fin R → ℕ) (word : List Bool) (hz : regs r ≠ 0) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word⟩)
      (encode ⟨some positive, Function.update regs r (regs r - 1), word⟩) := by
  have hd : TM1.step (machine M) (encode ⟨some q, regs, word⟩) =
      some (Unary.cfg (.seek q ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) .blank
        (CounterTape.cells (List.ofFn regs)) (.zero :: .blank :: Word.symbols word)) := by
    simp [encode, CounterTape.tape, Unary.cfg, TM1.step, machine, hm, TM1.stepAux, Unary.go]
  have hs := seek_cells M q r.val (Nat.lt_succ_of_lt r.isLt) (List.ofFn regs)
    (by simp) (.blank :: Word.symbols word) .blank
  obtain ⟨n, hv⟩ : ∃ n, regs r = n + 1 := ⟨regs r - 1, by omega⟩
  let left := List.replicate n Symbol.one ++ .zero :: CounterTape.registerSuffix regs r
  have hsn : Symbol.blank ∉ CounterTape.registerSuffix regs r :=
    CounterTape.suffix_nonblank regs r
  have hl : Unary.nonblank left := by simp [left, Unary.nonblank, hsn]
  have hr : Unary.nonblank (CounterTape.registerPrefix regs r).reverse := by
    simpa only [Unary.nonblank, List.mem_reverse]
      using CounterTape.prefix_nonblank regs r
  have hi := Unary.decrement_succ_correct (machine M) (.operate q) (.delete q)
    (.homeZero q) (.homePos q) (.dispatch positive)
    (by simp [machine, hm]) rfl (by simp [machine, hm])
    left (CounterTape.registerPrefix regs r).reverse (Word.symbols word) hl hr
  have hi' : Unary.Reaches (machine M)
      (Unary.cfg (.operate q) .blank (CounterTape.cells ((List.ofFn regs).drop r.val))
        ((CounterTape.registerPrefix regs r).reverse ++ .zero :: .blank :: Word.symbols word))
      (encode ⟨some positive, Function.update regs r (regs r - 1), word⟩) := by
    simpa [Unary.Reaches, StateTransition.Reaches, encode, CounterTape.tape,
      CounterTape.cells_ofFn_drop, CounterTape.cells_ofFn_update, hv, left,
      List.replicate_succ, List.append_assoc, Unary.cfg] using Relation.TransGen.to_reflTransGen hi
  exact Relation.TransGen.head'_iff.mpr ⟨_, hd, hs.trans hi'⟩


theorem emit_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q next : Λ) (bit : Bool) (hm : M q = .emit bit next)
    (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word⟩) (encode ⟨some next, regs, word ++ [bit]⟩) := by
  have hd : TM1.step (machine M) (encode ⟨some q, regs, word⟩) =
      some (Unary.cfg (.wordScan q) .blank
        (.blank :: .zero :: CounterTape.cells (List.ofFn regs)) (Word.symbols word)) := by
    simp [encode, CounterTape.tape, Unary.cfg, TM1.step, machine, hm,
      TM1.stepAux, Unary.go, Unary.right_tape]
  have hw := Word.emit_correct (machine M) (.wordScan q) (.emitEnd q) (.emitReturn q)
    (.dispatch next) bit (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (CounterTape.cells (List.ofFn regs)) word
  refine Relation.TransGen.head'_iff.mpr ⟨_, hd, ?_⟩
  simpa only [Unary.Reaches, StateTransition.Reaches, encode, Option.map_some,
    CounterTape.tape, Unary.cfg] using hw

theorem read_empty_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q empty zero one : Λ) (hm : M q = .read empty zero one) (regs : Fin R → ℕ) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, []⟩) (encode ⟨some empty, regs, []⟩) := by
  have hd : TM1.step (machine M) (encode ⟨some q, regs, []⟩) =
      some (Unary.cfg (.wordScan q) .blank
        (.blank :: .zero :: CounterTape.cells (List.ofFn regs)) []) := by
    simp [encode, CounterTape.tape, Unary.cfg, TM1.step, machine, hm,
      TM1.stepAux, Unary.go, Unary.right_tape]
  have hw := Word.read_empty_correct (machine M) (.wordScan q) (.readEnd q)
    (.dispatch empty) (.returnZero q) (.returnOne q) (by simp [machine, hm])
    (by simp [machine, hm]) (CounterTape.cells (List.ofFn regs))
  refine Relation.TransGen.head'_iff.mpr ⟨_, hd, ?_⟩
  simpa only [Unary.Reaches, StateTransition.Reaches, encode, Option.map_some,
    CounterTape.tape, Unary.cfg, Word.symbols_nil] using hw

theorem read_snoc_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q empty zero one : Λ) (bit : Bool) (hm : M q = .read empty zero one)
    (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word ++ [bit]⟩)
      (encode ⟨some (if bit then one else zero), regs, word⟩) := by
  have hd : TM1.step (machine M) (encode ⟨some q, regs, word ++ [bit]⟩) =
      some (Unary.cfg (.wordScan q) .blank
        (.blank :: .zero :: CounterTape.cells (List.ofFn regs))
        (Word.symbols (word ++ [bit]))) := by
    simp [encode, CounterTape.tape, Unary.cfg, TM1.step, machine, hm,
      TM1.stepAux, Unary.go, Unary.right_tape]
  have hw := Word.read_snoc_correct (machine M) (.wordScan q) (.readEnd q)
    (.dispatch empty) (.returnZero q) (.returnOne q) (.dispatch zero) (.dispatch one)
    bit (by simp [machine, hm]) (by simp [machine, hm]) (by simp [machine, hm])
    (by simp [machine, hm]) (CounterTape.cells (List.ofFn regs)) word
  refine Relation.TransGen.head'_iff.mpr ⟨_, hd, ?_⟩
  cases bit <;>
    simpa only [Unary.Reaches, StateTransition.Reaches, encode, Option.map_some,
      CounterTape.tape, Unary.cfg, Bool.false_eq_true, ite_false, ite_true] using hw

theorem halt_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q : Λ) (hm : M q = .halt) (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word⟩) (encode ⟨none, regs, word⟩) := by
  apply Relation.TransGen.single
  simp [encode, TM1.step, machine, hm, TM1.stepAux]


theorem jump_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (q next : Λ) (hm : M q = .jump next) (regs : Fin R → ℕ) (word : List Bool) :
    StateTransition.Reaches₁ (TM1.step (machine M))
      (encode ⟨some q, regs, word⟩) (encode ⟨some next, regs, word⟩) := by
  apply Relation.TransGen.single
  simp [encode, TM1.step, machine, hm, TM1.stepAux, Unary.go]

theorem respects {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ) :
    StateTransition.Respects (Counter.step M) (TM1.step (machine M))
      (fun a b => encode a = b) := by
  apply StateTransition.fun_respects.mpr
  rintro ⟨q, regs, word⟩
  cases q with
  | none => simp [Counter.step, encode, StateTransition.FRespects, TM1.step]
  | some q =>
    cases hm : M q with
    | jump next =>
      simpa [Counter.step, StateTransition.FRespects, hm] using jump_correct M q next hm regs word
    | inc r next =>
      simpa [Counter.step, StateTransition.FRespects, hm] using inc_correct M q next r hm regs word
    | dec r zero positive =>
      by_cases hz : regs r = 0
      · simpa [Counter.step, StateTransition.FRespects, hm, hz] using
        dec_zero_correct M q zero positive r hm regs word hz
      · simpa [Counter.step, StateTransition.FRespects, hm, hz] using
        dec_pos_correct M q zero positive r hm regs word hz
    | read empty zero one =>
      induction word using List.reverseRecOn with
      | nil => simpa [Counter.step, StateTransition.FRespects, hm] using
        read_empty_correct M q empty zero one hm regs
      | append_singleton word bit _ =>
        have hw := read_snoc_correct M q empty zero one bit hm regs word
        cases bit <;>
          simpa only [Counter.step, hm, StateTransition.FRespects, List.getLast?_concat,
            List.dropLast_concat, Bool.false_eq_true, ite_false, ite_true] using hw
    | emit bit next =>
      simpa [Counter.step, StateTransition.FRespects, hm] using
        emit_correct M q next bit hm regs word
    | halt => simpa [Counter.step, StateTransition.FRespects, hm] using
      halt_correct M q hm regs word

theorem eval_correct {R : ℕ} {Λ : Type*} (M : Λ → Counter.Op R Λ)
    (c : Counter.Config R Λ) :
    StateTransition.eval (TM1.step (machine M)) (encode c) =
      (Counter.eval M c).map encode :=
  StateTransition.tr_eval' _ _ _ (respects M) c

end EffectiveTopos.Computability.TuringMachine.Compiler.CounterToTM
