module

public import EffectiveTopos.Computability.TuringMachine.FiniteControl
public import EffectiveTopos.Computability.TuringMachine.Description
public import EffectiveTopos.Computability.TuringMachine.Compiler.Unary

/-!
# Literal action prefixes for finite transition tables

A finite straight-line loader is prepended to a stored native transition table.
All body targets are shifted by the loader length. Descriptions are used
explicitly, so the numerical code of the resulting table can be generated
computably without enumerating an arbitrary finite type.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Prefix

open Turing

def row (next : ℕ) (action : Action) : DescriptionRow :=
  (some (next, action), some (next, action), some (next, action))

def rows (actions : List Action) : List DescriptionRow :=
  (List.range actions.length).map (fun i => row (i + 1) (actions.getD i .left))

def shiftRow (k : ℕ) (r : DescriptionRow) : DescriptionRow :=
  let shift := fun i : ℕ × Action => (k + i.1, i.2)
  (r.1.map shift, r.2.1.map shift, r.2.2.map shift)

def description (p : Program) (actions : List Action) : Description :=
  (actions.length + p.extraStates,
    rows actions ++ p.description.2.map (shiftRow actions.length))

def program (p : Program) (actions : List Action) : Program :=
  (description p actions).toProgram

@[simp]
theorem rows_length (actions : List Action) : (rows actions).length = actions.length := by
  simp [rows]

@[simp]
theorem row_lookup (next : ℕ) (a : Action) (b : Symbol) :
    (row next a).lookup b = some (next, a) := by cases b <;> rfl

@[simp]
theorem shiftRow_lookup (k : ℕ) (r : DescriptionRow) (b : Symbol) :
    (shiftRow k r).lookup b = (r.lookup b).map (fun i => (k + i.1, i.2)) := by
  cases b <;> rfl

@[simp]
theorem toDescription_lookup {n : ℕ} (r : Row n) (b : Symbol) :
    r.toDescription.lookup b = (r.lookup b).map (fun i => (i.next.val, i.action)) := by
  cases b <;> rfl

def shiftState (p : Program) (actions : List Action) (q : p.State) :
    (program p actions).State :=
  ⟨actions.length + q.val, by have := q.isLt; dsimp [program, description, Description.toProgram]; omega⟩

def shiftConfig (p : Program) (actions : List Action) (c : p.Config) :
    (program p actions).Config := ⟨shiftState p actions c.q, c.Tape⟩

def actionTape (a : Action) (t : Tape Symbol) : Tape Symbol :=
  match a with
  | .left => t.move .left
  | .right => t.move .right
  | .write b => t.write b

def perform (actions : List Action) (t : Tape Symbol) : Tape Symbol :=
  actions.foldl (fun t a => actionTape a t) t

@[simp]
theorem perform_nil (t : Tape Symbol) : perform [] t = t := rfl

@[simp]
theorem perform_cons (a : Action) (as : List Action) (t : Tape Symbol) :
    perform (a :: as) t = perform as (actionTape a t) := rfl

@[simp]
theorem perform_append (as bs : List Action) (t : Tape Symbol) :
    perform (as ++ bs) t = perform bs (perform as t) := List.foldl_append

theorem prefix_lookup (p : Program) (actions : List Action) (q : (program p actions).State)
    (hq : q.val < actions.length) (b : Symbol) :
    ((program p actions).table.get q).lookup b =
      some ⟨⟨q.val + 1, by dsimp [program, description, Description.toProgram]; omega⟩, actions[q.val]⟩ := by
  dsimp only [program]
  rw [Description.table_get, DescriptionRow.toRow_lookup]
  have hrows : (description p actions).2.getD q.val DescriptionRow.empty =
      row (q.val + 1) actions[q.val] := by
    change (rows actions ++ _).getD q.val _ = _
    rw [List.getD_append _ _ _ _ (by simpa only [rows_length] using hq)]
    rw [List.getD_eq_getElem _ _ (by simpa only [rows_length] using hq)]
    simp only [rows, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hq]
  rw [hrows, row_lookup]
  simp only [Option.map_some]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt (by dsimp [description]; omega))

theorem body_lookup (p : Program) (actions : List Action) (q : p.State) (b : Symbol) :
    ((program p actions).table.get (shiftState p actions q)).lookup b =
      ((p.table.get q).lookup b).map
        (fun i => (⟨⟨actions.length + i.next.val,
          by have := i.next.isLt; dsimp [program, description, Description.toProgram]; omega⟩, i.action⟩ :
          Instruction ((program p actions).extraStates + 1))) := by
  dsimp only [program]
  rw [Description.table_get, DescriptionRow.toRow_lookup]
  have hrows : (description p actions).2.getD (actions.length + q.val)
      DescriptionRow.empty = shiftRow actions.length (p.table.get q).toDescription := by
    change (rows actions ++ _).getD (actions.length + q.val) _ = _
    rw [List.getD_append_right _ _ _ _ (by simp only [rows_length]; omega)]
    simp only [rows_length, Nat.add_sub_cancel_left]
    change ((List.ofFn fun q : p.State => (p.table.get q).toDescription).map
      (shiftRow actions.length)).getD q.val _ = _
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_ofFn]
      using q.isLt)]
    simp only [List.getElem_map, List.getElem_ofFn]
  change Option.map _ (((description p actions).2.getD (actions.length + q.val) _).lookup b) = _
  rw [hrows, shiftRow_lookup, toDescription_lookup, Option.map_map, Option.map_map]
  congr 1
  funext i
  have hi : actions.length + i.next.val < actions.length + p.extraStates + 1 := by
    have := i.next.isLt
    omega
  simp only [Function.comp_def, description, Nat.mod_eq_of_lt hi]


theorem body_step (p : Program) (actions : List Action) (c : p.Config) :
    (program p actions).step (shiftConfig p actions c) =
      (p.step c).map (shiftConfig p actions) := by
  rcases c with ⟨q, tape⟩
  simp only [Program.step, Program.toTM0, TM0.step, shiftConfig]
  rw [body_lookup]
  cases hi : (p.table.get q).lookup tape.head with
  | none => rfl
  | some i =>
    cases i.action <;> rfl

theorem body_eval (p : Program) (actions : List Action) (c : p.Config) :
    StateTransition.eval (program p actions).step (shiftConfig p actions c) =
      (StateTransition.eval p.step c).map (shiftConfig p actions) :=
  Execution.eval_map _ _ (body_step p actions) c


theorem prefix_step (p : Program) (actions : List Action)
    (q : (program p actions).State) (hq : q.val < actions.length) (t : Tape Symbol) :
    (program p actions).step ⟨q, t⟩ =
      some ⟨⟨q.val + 1, by dsimp [program, description, Description.toProgram]; omega⟩,
        actionTape actions[q.val] t⟩ := by
  simp only [Program.step, Program.toTM0, TM0.step, prefix_lookup p actions q hq,
    Option.map_some]
  cases actions[q.val] <;> rfl

theorem prefix_aux (p : Program) (actions before after : List Action)
    (heq : actions = before ++ after) (t : Tape Symbol) :
    StateTransition.Reaches (program p actions).step
      ⟨⟨before.length, by
        have hlen := congrArg List.length heq
        simp only [List.length_append] at hlen
        change before.length < actions.length + p.extraStates + 1
        omega⟩, t⟩
      (shiftConfig p actions ⟨0, perform after t⟩) := by
  induction after generalizing before t with
  | nil =>
    have hlen : before.length = actions.length := by simp [heq]
    have he : (⟨⟨before.length, by
        change before.length < actions.length + p.extraStates + 1
        omega⟩, t⟩ : (program p actions).Config) =
        shiftConfig p actions ⟨0, perform [] t⟩ := by
      apply congrArg (fun q => (⟨q, t⟩ : (program p actions).Config))
      exact Fin.ext (by simp [shiftState, hlen])
    rw [he]
    exact .refl
  | cons a after ih =>
    have hq : before.length < actions.length := by simp [heq]
    have hs := prefix_step p actions
      ⟨before.length, by change before.length < actions.length + p.extraStates + 1; omega⟩ hq t
    have ha : actions[before.length] = a := by
      rw [← List.getD_eq_getElem actions Action.left hq, heq]
      simp
    rw [ha] at hs
    have heq' : actions = (before ++ [a]) ++ after := by
      rw [heq]
      simp only [List.append_assoc, List.singleton_append]
    have ht := ih (before ++ [a]) heq' (actionTape a t)
    simp only [List.length_append, List.length_singleton] at ht
    have hs' : StateTransition.Reaches (program p actions).step
        ⟨⟨before.length, by change before.length < actions.length + p.extraStates + 1; omega⟩, t⟩
        ⟨⟨before.length + 1, by change before.length + 1 < actions.length + p.extraStates + 1; omega⟩,
          actionTape a t⟩ := Relation.ReflTransGen.single hs
    simpa only [perform_cons, StateTransition.Reaches] using hs'.trans ht

theorem prefix_reaches (p : Program) (actions : List Action) (t : Tape Symbol) :
    StateTransition.Reaches (program p actions).step ⟨0, t⟩
      (shiftConfig p actions ⟨0, perform actions t⟩) := by
  have h := prefix_aux p actions [] actions (by simp) t
  simpa only [List.nil_append, List.length_nil, Fin.zero_eta] using h

theorem eval_prefix (p : Program) (actions : List Action) (n : ℕ) :
    (program p actions).eval n =
      (StateTransition.eval p.step ⟨0, perform actions (Tape.mk₁ (encodeNat n))⟩).map
        (fun c => readTapeNat c.Tape) := by
  have hr := StateTransition.reaches_eval
    (prefix_reaches p actions (Tape.mk₁ (encodeNat n)))
  change (StateTransition.eval (program p actions).step ⟨0, Tape.mk₁ (encodeNat n)⟩).map
    (fun c => readTapeNat c.Tape) = _
  rw [hr, body_eval, Part.map_map]
  rfl

theorem rows_primrec : Primrec rows := by
  have hg : Primrec fun s : List Action × ℕ =>
      row (s.2 + 1) (s.1.getD s.2 .left) := by
    have hi := (Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd : List Action × ℕ → ℕ))).pair
      ((Primrec.list_getD Action.left).comp Primrec.fst Primrec.snd)
    exact (Primrec.option_some.comp hi).pair
      ((Primrec.option_some.comp hi).pair (Primrec.option_some.comp hi))
  exact Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hg.to₂

theorem shiftRow_primrec : Primrec₂ shiftRow := by
  have hs : Primrec fun s : (ℕ × DescriptionRow) × (ℕ × Action) =>
      (s.1.1 + s.2.1, s.2.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.option_map (Primrec.fst.comp Primrec.snd) hs.to₂).pair
    ((Primrec.option_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hs.to₂).pair
      (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hs.to₂))

theorem description_primrec (p : Program) : Primrec (description p) := by
  have hb : Primrec fun as : List Action => p.description.2.map (shiftRow as.length) :=
    Primrec.list_map (Primrec.const p.description.2)
      (shiftRow_primrec.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.nat_add.comp Primrec.list_length (Primrec.const p.extraStates)).pair
    (Primrec.list_append.comp rows_primrec hb)

/-- The literal table code of a prepended loader is uniformly primitive recursive. -/
theorem code_primrec (p : Program) :
    Primrec (fun actions => Encodable.encode (description p actions)) :=
  Primrec.encode.comp (description_primrec p)

@[simp]
theorem decode_code (p : Program) (actions : List Action) :
    Program.ofCode (Encodable.encode (description p actions)) = some (program p actions) := by
  rw [Program.ofCode_eq_description, Encodable.encodek]
  rfl

end EffectiveTopos.Computability.TuringMachine.Compiler.Prefix
