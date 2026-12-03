module

public import EffectiveTopos.Computability.TuringMachine

/-!
# Native tape operations for the counter-machine compiler

Unary registers are separated by zero symbols. Their tape region contains no
blanks and grows to the left. The blank immediately to its right separates
registers from binary input or output. Inserting or deleting a unary digit
therefore leaves that binary word untouched.

The statements below are actual TM1 programs over the fixed native alphabet.
Their correctness is proved as finite executions, so they can be embedded in
a larger machine by supplying equations for the corresponding labels.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Unary

open Turing

@[simp]
theorem default_symbol : (default : Symbol) = .blank := rfl

abbrev Stmt (Λ : Type*) := TM1.Stmt Symbol Λ Symbol
abbrev Cfg (Λ : Type*) := TM1.Cfg Symbol Λ Symbol

def tape (left right : List Symbol) : Tape Symbol := Tape.mk₂ left right

@[simp]
theorem head_tape (left : List Symbol) (a : Symbol) (right : List Symbol) :
    (tape left (a :: right)).head = a := rfl

@[simp]
theorem write_tape (left : List Symbol) (a b : Symbol) (right : List Symbol) :
    (tape left (a :: right)).write b = tape left (b :: right) := rfl

theorem left_tape (left : List Symbol) (a : Symbol) (right : List Symbol) :
    (tape left (a :: right)).move .left =
      tape left.tail (left.headI :: a :: right) := by
  cases left <;> simp [tape, Tape.mk₂, Tape.mk', Tape.move]

theorem right_tape (left : List Symbol) (a : Symbol) (right : List Symbol) :
    (tape left (a :: right)).move .right = tape (a :: left) right := by
  simp [tape, Tape.mk₂, Tape.mk', Tape.move]

@[simp]
theorem tape_blank_left (right : List Symbol) : tape [.blank] right = tape [] right := by
  change Tape.mk' (ListBlank.mk [Symbol.blank]) _ = Tape.mk' (ListBlank.mk []) _
  congr 1
  exact Quotient.sound (Or.inr ⟨1, rfl⟩)

def cfg {Λ : Type*} (q : Λ) (v : Symbol) (left right : List Symbol) : Cfg Λ :=
  ⟨some q, v, tape left right⟩

def go {Λ : Type*} (q : Λ) : Stmt Λ := .goto fun _ _ => q

def nonblank (xs : List Symbol) : Prop := Symbol.blank ∉ xs

/-- Return to the rightmost register boundary and reset the finite scratch variable. -/
def homeStmt {Λ : Type*} (home done : Λ) : Stmt Λ :=
  .branch (fun a _ => decide (a = .blank))
    (.move .left (.load (fun _ _ => .blank) (go done)))
    (.move .right (go home))

/-- Shift the register prefix one cell left, carrying the displaced symbol. -/
def insertStmt {Λ : Type*} (insert home : Λ) : Stmt Λ :=
  .branch (fun a _ => decide (a = .blank))
    (.write (fun _ v => v) (go home))
    (.branch (fun a _ => decide (a = .zero))
      (.write (fun _ v => v) (.move .left (.load (fun _ _ => .zero) (go insert))))
      (.write (fun _ v => v) (.move .left (.load (fun _ _ => .one) (go insert)))))

def incrementStmt {Λ : Type*} (insert : Λ) : Stmt Λ :=
  .load (fun _ _ => .one) (.move .left (go insert))

/-- Delete the current cell by moving the finite register prefix one cell right. -/
def deleteStmt {Λ : Type*} (read home : Λ) : Stmt Λ :=
  .move .left
    (.branch (fun a _ => decide (a = .blank))
      (.move .right (.write (fun _ _ => .blank) (.move .right (go home))))
      (.branch (fun a _ => decide (a = .zero))
        (.move .right (.write (fun _ _ => .zero) (.move .left (go read))))
        (.move .right (.write (fun _ _ => .one) (.move .left (go read))))))

/-- Test the adjacent register, deleting one digit on the positive branch. -/
def decrementStmt {Λ : Type*} (read homeZero : Λ) : Stmt Λ :=
  .move .left (.branch (fun a _ => decide (a = .zero))
    (.move .right (go homeZero)) (go read))

def leftScanStmt {Λ : Type*} (scan next : Λ) : Stmt Λ :=
  .branch (fun a _ => decide (a = .zero)) (go next) (.move .left (go scan))

def seekStmt {Λ : Type*} (scan : Λ) : Stmt Λ := .move .left (go scan)

variable {Λ : Type*} (M : Λ → Stmt Λ)

abbrev Reaches (a b : Cfg Λ) : Prop := StateTransition.Reaches (TM1.step M) a b

theorem reaches_step {a b : Cfg Λ} (h : TM1.step M a = some b) : Reaches M a b :=
  Relation.ReflTransGen.single (show b ∈ TM1.step M a from h)

theorem home_scan (home done : Λ) (hm : M home = homeStmt home done)
    (xs : List Symbol) (hx : nonblank xs) (left tail : List Symbol) (v : Symbol) :
    Reaches M (cfg home v left (xs ++ .blank :: tail))
      (cfg home v (xs.reverse ++ left) (.blank :: tail)) := by
  induction xs generalizing left with
  | nil => exact .refl
  | cons a xs ih =>
    have ha : a ≠ .blank := fun h => hx (by simp [h])
    have hxs : nonblank xs := fun h => hx (List.mem_cons_of_mem _ h)
    have hs : TM1.step M (cfg home v left ((a :: xs) ++ .blank :: tail)) =
        some (cfg home v (a :: left) (xs ++ .blank :: tail)) := by
      simp [cfg, TM1.step, hm, homeStmt, TM1.stepAux, go, ha, right_tape]
    have ht : Reaches M (cfg home v (a :: left) (xs ++ .blank :: tail))
        (cfg home v ((a :: xs).reverse ++ left) (.blank :: tail)) := by
      simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        using ih hxs (a :: left)
    exact (reaches_step M hs).trans ht

theorem home_correct (home done : Λ) (hm : M home = homeStmt home done)
    (xs : List Symbol) (hx : nonblank xs) (left tail : List Symbol) (v : Symbol) :
    StateTransition.Reaches₁ (TM1.step M)
      (cfg home v left (xs ++ .zero :: .blank :: tail))
      (cfg done .blank (xs.reverse ++ left) (.zero :: .blank :: tail)) := by
  have hw : nonblank (xs ++ [.zero]) := by simpa [nonblank] using hx
  have hp := home_scan M home done hm (xs ++ [.zero]) hw left tail v
  have hs : TM1.step M (cfg home v ((xs ++ [Symbol.zero]).reverse ++ left) (.blank :: tail)) =
      some (cfg done .blank (xs.reverse ++ left) (.zero :: .blank :: tail)) := by
    simp [cfg, TM1.step, hm, homeStmt, TM1.stepAux, go, left_tape,
      List.reverse_append]
  have h := StateTransition.Reaches₀.tail' (StateTransition.Reaches.to₀ hp) hs
  simpa [List.append_assoc] using h

theorem insert_reaches_home (insert home : Λ) (hm : M insert = insertStmt insert home)
    (xs : List Symbol) (hx : nonblank xs) (c : Symbol) (right : List Symbol) :
    ∃ v, Reaches M (cfg insert c xs.tail (xs.headI :: right))
      (cfg home v [] (xs.reverse ++ c :: right)) := by
  induction xs generalizing c right with
  | nil =>
    refine ⟨c, reaches_step M ?_⟩
    simp [cfg, TM1.step, hm, insertStmt, TM1.stepAux, go]
  | cons a xs ih =>
    have ha : a ≠ .blank := fun h => hx (by simp [h])
    have hxs : nonblank xs := fun h => hx (List.mem_cons_of_mem _ h)
    obtain ⟨v, hv⟩ := ih hxs a (c :: right)
    have hs : TM1.step M (cfg insert c xs (a :: right)) =
          some (cfg insert a xs.tail (xs.headI :: c :: right)) := by
      cases a <;> simp_all [cfg, TM1.step, insertStmt, TM1.stepAux, go, left_tape]
    refine ⟨v, (reaches_step M hs).trans ?_⟩
    simpa only [Reaches, StateTransition.Reaches, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] using hv

/-- Increment the register immediately to the left of the current delimiter.
The delimiter suffix determines the return position. The entire binary tail is preserved. -/
theorem increment_correct (start insert home done : Λ)
    (hstart : M start = incrementStmt insert)
    (hinsert : M insert = insertStmt insert home)
    (hhome : M home = homeStmt home done)
    (left right tail : List Symbol) (hl : nonblank left) (hr : nonblank right) :
    StateTransition.Reaches₁ (TM1.step M)
      (cfg start .blank left (right ++ .zero :: .blank :: tail))
      (cfg done .blank (right.reverse ++ .one :: left) (.zero :: .blank :: tail)) := by
  have hs : TM1.step M (cfg start .blank left (right ++ .zero :: .blank :: tail)) =
      some (cfg insert .one left.tail (left.headI :: (right ++ .zero :: .blank :: tail))) := by
    cases right <;>
      simp [cfg, TM1.step, hstart, incrementStmt, TM1.stepAux, go, left_tape]
  obtain ⟨v, hv⟩ := insert_reaches_home M insert home hinsert left hl .one
    (right ++ .zero :: .blank :: tail)
  let word := left.reverse ++ .one :: (right ++ [.zero])
  have hw : nonblank word := by simp_all [nonblank, word]
  have hscan := home_scan M home done hhome word hw [] tail v
  have hstop : TM1.step M (cfg home v (word.reverse ++ []) (.blank :: tail)) =
      some (cfg done .blank (right.reverse ++ .one :: left) (.zero :: .blank :: tail)) := by
    simp [cfg, TM1.step, hhome, homeStmt, TM1.stepAux, go, left_tape,
      word, List.reverse_append, List.reverse_cons, List.append_assoc]
  have hi : Reaches M
      (cfg insert .one left.tail (left.headI :: (right ++ .zero :: .blank :: tail)))
      (cfg home v [] (word ++ .blank :: tail)) := by
    simpa [word, List.append_assoc] using hv
  apply Relation.TransGen.head'_iff.mpr
  exact ⟨_, hs, hi.trans (hscan.trans (reaches_step M hstop))⟩

theorem delete_reaches_home (read home : Λ) (hm : M read = deleteStmt read home)
    (xs : List Symbol) (hx : nonblank xs) (a v : Symbol) (right : List Symbol) :
    Reaches M (cfg read v xs (a :: right))
      (cfg home v [] (xs.reverse ++ right)) := by
  induction xs generalizing a right with
  | nil =>
    apply reaches_step M
    simp [cfg, TM1.step, hm, deleteStmt, TM1.stepAux, go, left_tape, right_tape]
  | cons b xs ih =>
    have hb : b ≠ .blank := fun h => hx (by simp [h])
    have hxs : nonblank xs := fun h => hx (List.mem_cons_of_mem _ h)
    have hs : TM1.step M (cfg read v (b :: xs) (a :: right)) =
        some (cfg read v xs (b :: b :: right)) := by
      cases b <;> simp_all [cfg, TM1.step, deleteStmt, TM1.stepAux, go, left_tape, right_tape]
    refine (reaches_step M hs).trans ?_
    simpa only [Reaches, StateTransition.Reaches, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append] using ih hxs b (b :: right)

theorem decrement_zero_correct (start read home done : Λ)
    (hstart : M start = decrementStmt read home)
    (hhome : M home = homeStmt home done)
    (left right tail : List Symbol) (hr : nonblank right) :
    StateTransition.Reaches₁ (TM1.step M)
      (cfg start .blank (.zero :: left) (right ++ .zero :: .blank :: tail))
      (cfg done .blank (right.reverse ++ .zero :: left) (.zero :: .blank :: tail)) := by
  have hs : TM1.step M
      (cfg start .blank (.zero :: left) (right ++ .zero :: .blank :: tail)) =
      some (cfg home .blank (.zero :: left) (right ++ .zero :: .blank :: tail)) := by
    cases right <;>
      simp [cfg, TM1.step, hstart, decrementStmt, TM1.stepAux, go, left_tape, right_tape]
  have ht := home_correct M home done hhome right hr (.zero :: left) tail .blank
  exact Relation.TransGen.head hs ht

theorem decrement_succ_correct (start read homeZero homePos done : Λ)
    (hstart : M start = decrementStmt read homeZero)
    (hread : M read = deleteStmt read homePos)
    (hhome : M homePos = homeStmt homePos done)
    (left right tail : List Symbol) (hl : nonblank left) (hr : nonblank right) :
    StateTransition.Reaches₁ (TM1.step M)
      (cfg start .blank (.one :: left) (right ++ .zero :: .blank :: tail))
      (cfg done .blank (right.reverse ++ left) (.zero :: .blank :: tail)) := by
  have hs : TM1.step M
      (cfg start .blank (.one :: left) (right ++ .zero :: .blank :: tail)) =
      some (cfg read .blank left (.one :: (right ++ .zero :: .blank :: tail))) := by
    cases right <;>
      simp [cfg, TM1.step, hstart, decrementStmt, TM1.stepAux, go, left_tape]
  have hd := delete_reaches_home M read homePos hread left hl .one .blank
    (right ++ .zero :: .blank :: tail)
  have hw : nonblank (left.reverse ++ right) := by simp_all [nonblank]
  have ht := home_correct M homePos done hhome (left.reverse ++ right) hw [] tail .blank
  have hrest : Reaches M
      (cfg read .blank left (.one :: (right ++ .zero :: .blank :: tail)))
      (cfg done .blank (right.reverse ++ left) (.zero :: .blank :: tail)) := by
    have ht' : Reaches M
        (cfg homePos .blank [] (left.reverse ++ (right ++ .zero :: .blank :: tail)))
        (cfg done .blank (right.reverse ++ left) (.zero :: .blank :: tail)) := by
      simpa [Reaches, StateTransition.Reaches, List.append_assoc]
        using Relation.TransGen.to_reflTransGen ht
    exact hd.trans ht'
  exact Relation.TransGen.head'_iff.mpr ⟨_, hs, hrest⟩

/-- Scan a unary register to its next delimiter, preserving every cell. -/
theorem leftScan_correct (scan next : Λ) (hm : M scan = leftScanStmt scan next)
    (n : ℕ) (left right : List Symbol) (v : Symbol) :
    Reaches M
      (cfg scan v (List.replicate n Symbol.one ++ .zero :: left).tail
        ((List.replicate n Symbol.one ++ .zero :: left).headI :: right))
      (cfg next v left (.zero :: (List.replicate n Symbol.one ++ right))) := by
  induction n generalizing right with
  | zero =>
    apply reaches_step M
    simp [cfg, TM1.step, hm, leftScanStmt, TM1.stepAux, go]
  | succ n ih =>
    have hs : TM1.step M
        (cfg scan v (List.replicate (n + 1) Symbol.one ++ .zero :: left).tail
          ((List.replicate (n + 1) Symbol.one ++ .zero :: left).headI :: right)) =
        some (cfg scan v (List.replicate n Symbol.one ++ .zero :: left).tail
          ((List.replicate n Symbol.one ++ .zero :: left).headI :: .one :: right)) := by
      simp [cfg, TM1.step, hm, leftScanStmt, TM1.stepAux, go,
        List.replicate_succ, left_tape]
    refine (reaches_step M hs).trans ?_
    simpa only [Reaches, StateTransition.Reaches, List.replicate_succ',
      List.append_assoc, List.cons_append, List.nil_append] using ih (.one :: right)

theorem seek_correct (start scan next : Λ)
    (hstart : M start = seekStmt scan) (hscan : M scan = leftScanStmt scan next)
    (n : ℕ) (left right : List Symbol) (a v : Symbol) :
    StateTransition.Reaches₁ (TM1.step M)
      (cfg start v (List.replicate n Symbol.one ++ .zero :: left) (a :: right))
      (cfg next v left (.zero :: (List.replicate n Symbol.one ++ a :: right))) := by
  have hs : TM1.step M
      (cfg start v (List.replicate n Symbol.one ++ .zero :: left) (a :: right)) =
      some (cfg scan v (List.replicate n Symbol.one ++ .zero :: left).tail
        ((List.replicate n Symbol.one ++ .zero :: left).headI :: a :: right)) := by
    simp [cfg, TM1.step, hstart, seekStmt, TM1.stepAux, go, left_tape]
  exact Relation.TransGen.head'_iff.mpr
    ⟨_, hs, leftScan_correct M scan next hscan n left (a :: right) v⟩

end EffectiveTopos.Computability.TuringMachine.Compiler.Unary
