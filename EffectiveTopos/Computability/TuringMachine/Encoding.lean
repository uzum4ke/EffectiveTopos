module

public import EffectiveTopos.Computability.TuringMachine
public import Mathlib.Logic.Encodable.Pi

/-!
# Executable encodings of finite programs and configurations

Program encodings use lists of rows and natural-number state targets. Decoding
normalizes missing or excess rows and reduces targets modulo the state count;
every canonical stored table is recovered exactly. Sums and products encode the
other finite data without choosing an enumeration of an arbitrary finite type.
Tape representatives are normalized by removing trailing blanks before encoding.
Object-level computability of the interpreter is proved in `Description.lean`;
its representability by a finite transition table is a separate obligation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine

/-- A concrete representation of the three symbols. -/
def Symbol.equivOptionBool : Symbol ≃ Option Bool where
  toFun
    | .blank => none
    | .zero => some false
    | .one => some true
  invFun
    | none => .blank
    | some false => .zero
    | some true => .one
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a with | none => rfl | some a => cases a <;> rfl

instance : Encodable Symbol := Encodable.ofEquiv _ Symbol.equivOptionBool

/-- Moving directions and writes have disjoint, finite descriptions. -/
def Action.equivSum : Action ≃ Bool ⊕ Symbol where
  toFun
    | .left => .inl false
    | .right => .inl true
    | .write a => .inr a
  invFun
    | .inl false => .left
    | .inl true => .right
    | .inr a => .write a
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a with | inl a => cases a <;> rfl | inr a => rfl

instance : Encodable Action := Encodable.ofEquiv _ Action.equivSum

def Instruction.equivProd (states : ℕ) : Instruction states ≃ Fin states × Action where
  toFun i := (i.next, i.action)
  invFun i := ⟨i.1, i.2⟩
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

instance {states : ℕ} : Encodable (Instruction states) :=
  Encodable.ofEquiv _ (Instruction.equivProd states)

def Row.equivProd (states : ℕ) :
    Row states ≃ Option (Instruction states) × Option (Instruction states) ×
      Option (Instruction states) where
  toFun row := (row.onBlank, row.onZero, row.onOne)
  invFun row := ⟨row.1, row.2.1, row.2.2⟩
  left_inv row := by cases row; rfl
  right_inv row := by rcases row with ⟨a, b, c⟩; rfl

instance {states : ℕ} : Encodable (Row states) :=
  Encodable.ofEquiv _ (Row.equivProd states)

/-- A finite table can be represented by its length and finite-indexed entries. -/
def Program.equivSigma : Program ≃ (Σ n : ℕ, Fin (n + 1) → Row (n + 1)) where
  toFun p := ⟨p.extraStates, p.table.get⟩
  invFun p := ⟨p.1, Vector.ofFn p.2⟩
  left_inv p := by
    cases p with
    | mk n table =>
      change Program.mk n (Vector.ofFn table.get) = Program.mk n table
      congr 1
      exact Vector.ofFn_getElem
  right_inv p := by
    rcases p with ⟨n, table⟩
    change (⟨n, (Vector.ofFn table).get⟩ : Σ n : ℕ, Fin (n + 1) → Row (n + 1)) = ⟨n, table⟩
    congr 1
    funext i
    change (Vector.ofFn table)[i.val] = table i
    simp

abbrev DescriptionRow := Option (ℕ × Action) × Option (ℕ × Action) × Option (ℕ × Action)

abbrev Description := ℕ × List DescriptionRow

def DescriptionRow.lookup (row : DescriptionRow) : Symbol → Option (ℕ × Action)
  | .blank => row.1
  | .zero => row.2.1
  | .one => row.2.2

def DescriptionRow.empty : DescriptionRow := (none, none, none)

def DescriptionRow.toRow (n : ℕ) (row : DescriptionRow) : Row (n + 1) :=
  let convert := fun i : ℕ × Action =>
    (⟨⟨i.1 % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, i.2⟩ : Instruction (n + 1))
  ⟨row.1.map convert, row.2.1.map convert, row.2.2.map convert⟩

def Description.toProgram (d : Description) : Program :=
  ⟨d.1, Vector.ofFn fun q =>
    (d.2.getD q.val DescriptionRow.empty).toRow d.1⟩

theorem Description.table_get (d : Description) (q : d.toProgram.State) :
    d.toProgram.table.get q = (d.2.getD q.val DescriptionRow.empty).toRow d.1 := by
  change (Vector.ofFn fun q : Fin (d.1 + 1) =>
    (d.2.getD q.val DescriptionRow.empty).toRow d.1)[q.val] = _
  simp only [Vector.getElem_ofFn]

def Row.toDescription {n : ℕ} (row : Row n) : DescriptionRow :=
  let convert := fun i : Instruction n => (i.next.val, i.action)
  (row.onBlank.map convert, row.onZero.map convert, row.onOne.map convert)

def Program.description (p : Program) : Description :=
  (p.extraStates, List.ofFn fun q => (p.table.get q).toDescription)

@[simp]
theorem DescriptionRow.toRow_lookup (n : ℕ) (row : DescriptionRow) (a : Symbol) :
    (row.toRow n).lookup a = (row.lookup a).map (fun i =>
      ⟨⟨i.1 % (n + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, i.2⟩) := by
  cases a <;> rfl

@[simp]
theorem Row.toDescription_toRow {n : ℕ} (row : Row (n + 1)) :
    row.toDescription.toRow n = row := by
  rcases row with ⟨b, z, o⟩
  cases b <;> cases z <;> cases o <;>
    simp [Row.toDescription, DescriptionRow.toRow, Nat.mod_eq_of_lt]

@[simp]
theorem Program.description_toProgram (p : Program) : p.description.toProgram = p := by
  cases p with
  | mk n table =>
    change Program.mk n _ = Program.mk n table
    congr 1
    apply Vector.ext
    intro i hi
    change i < n + 1 at hi
    change (Vector.ofFn fun q : Fin (n + 1) =>
      ((List.ofFn fun q => (table.get q).toDescription).getD q.val
        DescriptionRow.empty).toRow n)[i] = table[i]
    rw [Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact Row.toDescription_toRow _

/-- Encode finite tables through explicit lists of natural-number state targets.
Decoding normalizes redundant descriptions; every stored table round trips exactly. -/
instance : Encodable Program :=
  Encodable.ofLeftInverse Program.description Description.toProgram Program.description_toProgram

/-- Remove only trailing blanks, preserving internal blanks and zero bits. -/
def trimBlanks : List Symbol → List Symbol
  | [] => []
  | a :: xs =>
    let ys := trimBlanks xs
    if a = .blank ∧ ys = [] then [] else a :: ys

theorem trimBlanks_append_blanks (xs : List Symbol) (n : ℕ) :
    trimBlanks (xs ++ List.replicate n .blank) = trimBlanks xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append, trimBlanks]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, trimBlanks, ih]
  | cons a xs ih => simp [trimBlanks, ih]

theorem mk_trimBlanks (xs : List Symbol) :
    Turing.ListBlank.mk (trimBlanks xs) = Turing.ListBlank.mk xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Turing.ListBlank.mk (trimBlanks (a :: xs)) =
      (Turing.ListBlank.mk xs).cons a
    rw [← ih]
    simp only [trimBlanks]
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      rw [h, Turing.ListBlank.cons_mk]
      exact Quotient.sound (Or.inl ⟨1, rfl⟩)
    · rfl

/-- The canonical finite representative of a half-tape. -/
def halfSymbols (xs : Turing.ListBlank Symbol) : List Symbol :=
  xs.liftOn trimBlanks fun a _ ⟨n, h⟩ => by
    subst h
    exact (trimBlanks_append_blanks a n).symm

@[simp]
theorem halfSymbols_mk (xs : List Symbol) :
    halfSymbols (Turing.ListBlank.mk xs) = trimBlanks xs := rfl

@[simp]
theorem mk_halfSymbols (xs : Turing.ListBlank Symbol) :
    Turing.ListBlank.mk (halfSymbols xs) = xs := by
  induction xs using Turing.ListBlank.induction_on with
  | h xs => exact mk_trimBlanks xs

instance : Encodable (Turing.ListBlank Symbol) :=
  Encodable.ofLeftInverse halfSymbols Turing.ListBlank.mk mk_halfSymbols

/-- All tape data, including both sides of the current head, have finite codes. -/
def tapeToData (t : Turing.Tape Symbol) :
    Symbol × Turing.ListBlank Symbol × Turing.ListBlank Symbol := (t.head, t.left, t.right)

def tapeFromData (t : Symbol × Turing.ListBlank Symbol × Turing.ListBlank Symbol) :
    Turing.Tape Symbol := ⟨t.1, t.2.1, t.2.2⟩

instance : Encodable (Turing.Tape Symbol) :=
  Encodable.ofLeftInverse tapeToData tapeFromData (fun t => by cases t; rfl)

namespace Program

def configToData (p : Program) (c : p.Config) : p.State × Turing.Tape Symbol :=
  (c.q, c.Tape)

def configFromData (p : Program) (c : p.State × Turing.Tape Symbol) : p.Config :=
  ⟨c.1, c.2⟩

instance (p : Program) : Encodable p.Config :=
  Encodable.ofLeftInverse (configToData p) (configFromData p) (fun c => by cases c; rfl)

/-- The natural-number code of a finite program. -/
def code (p : Program) : ℕ := Encodable.encode p

/-- Decode a program; numbers outside the chosen encoding are rejected. -/
def ofCode (e : ℕ) : Option Program := Encodable.decode e

theorem ofCode_eq_description (e : ℕ) :
    ofCode e = (Encodable.decode (α := Description) e).map Description.toProgram := by
  change (Encodable.decode e).bind (fun d : Description => some d.toProgram) = _
  cases Encodable.decode (α := Description) e <;> rfl

/-- The code of every program decodes to that exact program, not just an equivalent one. -/
@[simp]
theorem ofCode_code (p : Program) : ofCode p.code = some p := Encodable.encodek p

theorem code_injective : Function.Injective code := Encodable.encode_injective

/-- Every configuration can be recovered from its code. -/
@[simp]
theorem decode_encode_config (p : Program) (c : p.Config) :
    Encodable.decode (Encodable.encode c) = some c := Encodable.encodek c

end Program

end EffectiveTopos.Computability.TuringMachine
