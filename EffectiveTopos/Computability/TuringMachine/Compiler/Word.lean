module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Unary

/-!
# Binary-word operations on the native register tape

These TM1 routines read and remove the rightmost input bit or append one output
bit. The unary register file stays to the left of its blank separator. Each
routine returns to the register boundary and resets the finite scratch value.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Word

open Turing Unary

def symbols (word : List Bool) : List Symbol := word.map Symbol.ofBool

@[simp]
theorem symbols_nil : symbols [] = [] := rfl

@[simp]
theorem symbols_append (xs ys : List Bool) : symbols (xs ++ ys) = symbols xs ++ symbols ys :=
  List.map_append

@[simp]
theorem symbols_singleton (b : Bool) : symbols [b] = [Symbol.ofBool b] := rfl

@[simp]
theorem symbols_nonblank (word : List Bool) : nonblank (symbols word) := by
  intro h
  obtain ⟨b, _, hb⟩ := List.mem_map.mp h
  cases b <;> simp [Symbol.ofBool] at hb

@[simp]
theorem tape_append_blank (left right : List Symbol) :
    tape left (right ++ [.blank]) = tape left right := by
  change Tape.mk' _ (ListBlank.mk (right ++ [Symbol.blank])) = Tape.mk' _ (ListBlank.mk right)
  congr 1
  exact Quotient.sound (Or.inr ⟨1, rfl⟩)

@[simp]
theorem write_empty (left : List Symbol) (a : Symbol) :
    (tape left []).write a = tape left [a] := rfl

theorem left_empty (left : List Symbol) :
    (tape left []).move .left = tape left.tail [left.headI] := by
  rw [← tape_append_blank left []]
  change (tape left [Symbol.blank]).move .left = _
  rw [left_tape]
  exact tape_append_blank left.tail [left.headI]

def rightStmt {Λ : Type*} (scan finish : Λ) : Stmt Λ :=
  .branch (fun a _ => decide (a = .blank)) (go finish) (.move .right (go scan))

def returnStmt {Λ : Type*} (scan done : Λ) : Stmt Λ :=
  .branch (fun a _ => decide (a = .blank))
    (.move .left (.load (fun _ _ => .blank) (go done))) (.move .left (go scan))

def emitStmt {Λ : Type*} (back : Λ) (bit : Bool) : Stmt Λ :=
  .write (fun _ _ => Symbol.ofBool bit) (.move .left (go back))

def readStmt {Λ : Type*} (empty backZero backOne : Λ) : Stmt Λ :=
  .move .left (.branch (fun a _ => decide (a = .blank))
    (.move .left (.load (fun _ _ => .blank) (go empty)))
    (.branch (fun a _ => decide (a = .zero))
      (.write (fun _ _ => .blank) (.move .left (go backZero)))
      (.write (fun _ _ => .blank) (.move .left (go backOne)))))

variable {Λ : Type*} (M : Λ → Stmt Λ)

theorem right_correct (scan finish : Λ) (hm : M scan = rightStmt scan finish)
    (xs : List Symbol) (hx : nonblank xs) (left : List Symbol) (v : Symbol) :
    Reaches M (cfg scan v left xs) (cfg finish v (xs.reverse ++ left) []) := by
  induction xs generalizing left with
  | nil =>
    apply reaches_step M
    simp [cfg, TM1.step, hm, rightStmt, TM1.stepAux, go, tape, Tape.mk₂, Tape.mk']
  | cons a xs ih =>
    have ha : a ≠ .blank := fun h => hx (by simp [h])
    have ht : nonblank xs := fun h => hx (List.mem_cons_of_mem _ h)
    have hs : TM1.step M (cfg scan v left (a :: xs)) =
        some (cfg scan v (a :: left) xs) := by
      simp [cfg, TM1.step, hm, rightStmt, TM1.stepAux, go, ha, right_tape]
    refine (reaches_step M hs).trans ?_
    simpa only [Reaches, StateTransition.Reaches, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append] using ih ht (a :: left)

theorem return_correct (scan done : Λ) (hm : M scan = returnStmt scan done)
    (xs : List Symbol) (hx : nonblank xs) (left right : List Symbol) (v : Symbol) :
    Reaches M
      (cfg scan v (xs ++ .blank :: left).tail ((xs ++ .blank :: left).headI :: right))
      (cfg done .blank left.tail (left.headI :: .blank :: (xs.reverse ++ right))) := by
  induction xs generalizing right with
  | nil =>
    apply reaches_step M
    simp [cfg, TM1.step, hm, returnStmt, TM1.stepAux, go, left_tape]
  | cons a xs ih =>
    have ha : a ≠ .blank := fun h => hx (by simp [h])
    have ht : nonblank xs := fun h => hx (List.mem_cons_of_mem _ h)
    have hs : TM1.step M
        (cfg scan v ((a :: xs) ++ .blank :: left).tail
          (((a :: xs) ++ .blank :: left).headI :: right)) =
        some (cfg scan v (xs ++ .blank :: left).tail
          ((xs ++ .blank :: left).headI :: a :: right)) := by
      simp [cfg, TM1.step, hm, returnStmt, TM1.stepAux, go, ha, left_tape]
    refine (reaches_step M hs).trans ?_
    simpa only [Reaches, StateTransition.Reaches, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append] using ih ht (a :: right)

theorem emit_correct (scan emit back done : Λ) (bit : Bool)
    (hscan : M scan = rightStmt scan emit) (hemit : M emit = emitStmt back bit)
    (hback : M back = returnStmt back done) (regs : List Symbol) (word : List Bool) :
    Reaches M (cfg scan .blank (.blank :: .zero :: regs) (symbols word))
      (cfg done .blank regs (.zero :: .blank :: symbols (word ++ [bit]))) := by
  have hs := right_correct M scan emit hscan (symbols word) (symbols_nonblank word)
    (.blank :: .zero :: regs) .blank
  have he : TM1.step M
      (cfg emit .blank ((symbols word).reverse ++ .blank :: .zero :: regs) []) =
      some (cfg back .blank ((symbols word).reverse ++ .blank :: .zero :: regs).tail
        [((symbols word).reverse ++ .blank :: .zero :: regs).headI, Symbol.ofBool bit]) := by
    simp [cfg, TM1.step, hemit, emitStmt, TM1.stepAux, go, left_tape]
  have hn : nonblank (symbols word).reverse := by simpa [nonblank] using symbols_nonblank word
  have hr := return_correct M back done hback (symbols word).reverse hn
    (.zero :: regs) [Symbol.ofBool bit] .blank
  have hr' : Reaches M
      (cfg back .blank ((symbols word).reverse ++ .blank :: .zero :: regs).tail
        [((symbols word).reverse ++ .blank :: .zero :: regs).headI, Symbol.ofBool bit])
      (cfg done .blank regs (.zero :: .blank :: symbols (word ++ [bit]))) := by
    simpa [symbols_append] using hr
  exact hs.trans ((reaches_step M he).trans hr')

theorem read_empty_correct (scan read empty backZero backOne : Λ)
    (hscan : M scan = rightStmt scan read)
    (hread : M read = readStmt empty backZero backOne) (regs : List Symbol) :
    Reaches M (cfg scan .blank (.blank :: .zero :: regs) [])
      (cfg empty .blank regs [.zero, .blank]) := by
  have hs := right_correct M scan read hscan [] (by simp [nonblank])
    (.blank :: .zero :: regs) .blank
  have he : TM1.step M (cfg read .blank (.blank :: .zero :: regs) []) =
      some (cfg empty .blank regs [.zero, .blank]) := by
    simp [cfg, TM1.step, hread, readStmt, TM1.stepAux, go, left_empty, left_tape]
  exact hs.trans (reaches_step M he)

theorem read_snoc_correct (scan read empty backZero backOne zero one : Λ) (bit : Bool)
    (hscan : M scan = rightStmt scan read)
    (hread : M read = readStmt empty backZero backOne)
    (hzero : M backZero = returnStmt backZero zero)
    (hone : M backOne = returnStmt backOne one) (regs : List Symbol) (word : List Bool) :
    Reaches M (cfg scan .blank (.blank :: .zero :: regs) (symbols (word ++ [bit])))
      (cfg (if bit then one else zero) .blank regs (.zero :: .blank :: symbols word)) := by
  have hs := right_correct M scan read hscan (symbols (word ++ [bit]))
    (symbols_nonblank _) (.blank :: .zero :: regs) .blank
  let back := if bit then backOne else backZero
  have he : TM1.step M
      (cfg read .blank ((symbols (word ++ [bit])).reverse ++ .blank :: .zero :: regs) []) =
      some (cfg back .blank ((symbols word).reverse ++ .blank :: .zero :: regs).tail
        [((symbols word).reverse ++ .blank :: .zero :: regs).headI]) := by
    cases bit <;>
      simp [cfg, TM1.step, hread, readStmt, TM1.stepAux, go, left_empty,
        left_tape, Symbol.ofBool, symbols_append, List.reverse_append, back] <;>
      exact tape_append_blank _ [_]
  have hb : M back = returnStmt back (if bit then one else zero) := by
    cases bit <;> assumption
  have hn : nonblank (symbols word).reverse := by simpa [nonblank] using symbols_nonblank word
  have hr := return_correct M back (if bit then one else zero) hb
    (symbols word).reverse hn (.zero :: regs) [] .blank
  have hr' : Reaches M
      (cfg back .blank ((symbols word).reverse ++ .blank :: .zero :: regs).tail
        [((symbols word).reverse ++ .blank :: .zero :: regs).headI])
      (cfg (if bit then one else zero) .blank regs (.zero :: .blank :: symbols word)) := by
    simpa using hr
  exact hs.trans ((reaches_step M he).trans hr')

end EffectiveTopos.Computability.TuringMachine.Compiler.Word
