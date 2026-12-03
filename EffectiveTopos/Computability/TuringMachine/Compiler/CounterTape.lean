module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Unary
public import Mathlib.Data.List.OfFn

/-!
# Encoding a finite register file on the native tape

The tape head rests on the rightmost zero delimiter. The cells to its left
contain unary registers in increasing register order, each followed by a zero.
The blank to its right separates that register file from a binary word.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.CounterTape

open Turing

def cells : List ℕ → List Symbol
  | [] => []
  | n :: ns => List.replicate n .one ++ .zero :: cells ns

@[simp]
theorem cells_nil : cells [] = [] := rfl

@[simp]
theorem cells_cons (n : ℕ) (ns : List ℕ) :
    cells (n :: ns) = List.replicate n .one ++ .zero :: cells ns := rfl

@[simp]
theorem cells_append (xs ys : List ℕ) : cells (xs ++ ys) = cells xs ++ cells ys := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp [ih, List.append_assoc]

@[simp]
theorem cells_nonblank (xs : List ℕ) : Unary.nonblank (cells xs) := by
  induction xs with
  | nil => simp [Unary.nonblank]
  | cons n xs ih => simp_all [Unary.nonblank]

theorem cells_split (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    cells xs = cells (xs.take i) ++
      List.replicate xs[i] .one ++ .zero :: cells (xs.drop (i + 1)) := by
  calc
    cells xs = cells (xs.take i ++ xs.drop i) :=
      congrArg cells (List.take_append_drop i xs).symm
    _ = _ := by rw [cells_append, List.drop_eq_getElem_cons hi, cells_cons, List.append_assoc]

theorem cells_set (xs : List ℕ) (i v : ℕ) (hi : i < xs.length) :
    cells (xs.set i v) = cells (xs.take i) ++
      List.replicate v .one ++ .zero :: cells (xs.drop (i + 1)) := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hi, List.append_assoc]

theorem ofFn_update {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) (v : ℕ) :
    List.ofFn (Function.update regs r v) = (List.ofFn regs).set r.val v := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases he : i = r.val
    · have hf : (⟨i, hi⟩ : Fin R) = r := Fin.ext he
      simp [he]
    · have hf : (⟨i, hi⟩ : Fin R) ≠ r := fun h => he (congrArg Fin.val h)
      simp [hf, Ne.symm he]

def registerPrefix {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) : List Symbol :=
  cells ((List.ofFn regs).take r.val)

def registerSuffix {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) : List Symbol :=
  cells ((List.ofFn regs).drop (r.val + 1))

@[simp]
theorem prefix_nonblank {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    Unary.nonblank (registerPrefix regs r) := cells_nonblank _

@[simp]
theorem suffix_nonblank {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    Unary.nonblank (registerSuffix regs r) := cells_nonblank _

theorem cells_ofFn_split {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    cells (List.ofFn regs) = registerPrefix regs r ++
      List.replicate (regs r) .one ++ .zero :: registerSuffix regs r := by
  simpa [registerPrefix, registerSuffix] using cells_split (List.ofFn regs) r.val (by simp)

theorem cells_ofFn_update {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) (v : ℕ) :
    cells (List.ofFn (Function.update regs r v)) = registerPrefix regs r ++
      List.replicate v .one ++ .zero :: registerSuffix regs r := by
  rw [ofFn_update]
  exact cells_set _ _ _ (by simp)

theorem cells_ofFn_drop {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    cells ((List.ofFn regs).drop r.val) =
      List.replicate (regs r) .one ++ .zero :: registerSuffix regs r := by
  rw [List.drop_eq_getElem_cons (by simp : r.val < (List.ofFn regs).length), cells_cons]
  simp only [List.getElem_ofFn, registerSuffix]

theorem cells_ofFn_inc {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) :
    cells (List.ofFn (Function.update regs r (regs r + 1))) =
      registerPrefix regs r ++ .one :: cells ((List.ofFn regs).drop r.val) := by
  rw [cells_ofFn_update, cells_ofFn_drop]
  simp [List.replicate_succ, List.append_assoc]

def tape {R : ℕ} (regs : Fin R → ℕ) (tail : List Symbol) : Tape Symbol :=
  Unary.tape (cells (List.ofFn regs)) (.zero :: .blank :: tail)

end EffectiveTopos.Computability.TuringMachine.Compiler.CounterTape
