module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Prefix
public import EffectiveTopos.Computability.TuringMachine.Compiler.Word

/-!
# A computable unary index loader

The loader creates the home delimiter and a unary register file to its left.
Register zero is empty, register one contains the reference index, and all
remaining registers are empty. The binary input word is preserved to the right
of its blank separator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Loader

open Turing

def cells (remaining e : ℕ) : List Symbol :=
  .zero :: (List.replicate e Symbol.one ++ List.replicate (remaining + 1) Symbol.zero)

def writeLeft (xs : List Symbol) : List Action := xs.flatMap (fun a => [.left, .write a])

def actions (remaining e : ℕ) : List Action :=
  [.left, .left, .write .zero] ++ writeLeft (cells remaining e)

theorem perform_writeLeft (xs right : List Symbol) :
    Prefix.perform (writeLeft xs) (Unary.tape [] right) =
      Unary.tape [] (xs.reverse ++ right) := by
  induction xs generalizing right with
  | nil => rfl
  | cons a xs ih =>
    have hs : Prefix.perform [.left, .write a] (Unary.tape [] right) =
        Unary.tape [] (a :: right) := by
      cases right <;> simp [Prefix.perform, Prefix.actionTape, Unary.left_tape,
        Unary.write_tape, Word.left_empty, Word.write_empty]
    change Prefix.perform ([.left, .write a] ++ writeLeft xs) (Unary.tape [] right) = _
    rw [Prefix.perform_append, hs, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem perform_actions (remaining e : ℕ) (word : List Symbol) :
    Prefix.perform (actions remaining e) (Tape.mk₁ word) =
      Unary.tape [] ((cells remaining e).reverse ++ .zero :: .blank :: word) := by
  have hs : Prefix.perform [.left, .left, .write .zero] (Tape.mk₁ word) =
      Unary.tape [] (.zero :: .blank :: word) := by
    cases word <;> simp [Prefix.perform, Prefix.actionTape, Tape.mk₁, Unary.tape,
      Tape.mk₂, Tape.mk', Tape.move, Tape.write, ListBlank.head_cons, ListBlank.tail_cons]
    exact Quotient.sound (Or.inr ⟨1, rfl⟩)
  rw [actions, Prefix.perform_append, hs, perform_writeLeft]

@[simp]
theorem cells_nonblank (remaining e : ℕ) : Unary.nonblank (cells remaining e) := by
  simp [cells, Unary.nonblank]

theorem writeLeft_primrec : Primrec writeLeft := by
  have hg : Primrec fun s : List Symbol × Symbol =>
      ([Action.left, Action.write s.2] : List Action) :=
    Primrec.list_cons.comp (Primrec.const Action.left)
      (Primrec.list_cons.comp ((Symbol.primrec Action.write).comp Primrec.snd)
        (Primrec.const []))
  exact Primrec.list_flatMap Primrec.id hg.to₂

theorem actions_primrec (remaining : ℕ) : Primrec (actions remaining) := by
  have hr : Primrec fun e : ℕ => List.replicate e Symbol.one :=
    by
      have h := Primrec.nat_iterate (Primrec.id : Primrec (id : ℕ → ℕ))
        (Primrec.const ([] : List Symbol))
        (Primrec.list_cons.comp (Primrec.const Symbol.one) Primrec.snd).to₂
      refine h.of_eq fun e => ?_
      induction e with
      | zero => rfl
      | succ e ih =>
        simpa only [id_eq, Function.iterate_succ_apply', List.replicate_succ] using
          congrArg (Symbol.one :: ·) ih
  have hc : Primrec (cells remaining) :=
    Primrec.list_cons.comp (Primrec.const Symbol.zero)
      (Primrec.list_append.comp hr (Primrec.const (List.replicate (remaining + 1) Symbol.zero)))
  exact Primrec.list_append.comp (Primrec.const ([Action.left, .left, .write .zero] : List Action))
    (writeLeft_primrec.comp hc)

end EffectiveTopos.Computability.TuringMachine.Compiler.Loader
