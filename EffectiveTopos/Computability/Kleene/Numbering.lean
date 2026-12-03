module

public import Mathlib.Computability.PartrecCode

/-!
# The standard partial-recursive numbering

This is the reference numbering used for comparison with the finite-table
Turing-machine numbering. Programs remain explicit `Nat.Partrec.Code` data.
The specializer is an executable code transformation, with a proof of primitive
recursiveness as well as the full partial-function s-m-n equation.

Connecting this numbering to `TuringMachine.Program` requires a verified
machine compiler and the reverse simulation; the numbering is not identified
with the machine interpreter merely by definition.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Kleene

open Nat.Partrec

@[simp]
theorem eval_comp (c d : Code) (n : ℕ) :
    (Code.comp c d).eval n = (d.eval n).bind (fun k => c.eval k) := rfl

@[simp]
theorem eval_pair (c d : Code) (n : ℕ) :
    (Code.pair c d).eval n = (c.eval n).bind (fun a => (d.eval n).map (Nat.pair a)) := by
  simp only [Code.eval, Seq.seq]
  rfl

@[simp]
theorem eval_left (n : ℕ) : Code.left.eval n = Part.some n.unpair.1 := rfl

@[simp]
theorem eval_right (n : ℕ) : Code.right.eval n = Part.some n.unpair.2 := rfl

@[simp]
theorem eval_succ (n : ℕ) : Code.succ.eval n = Part.some (n + 1) := rfl

/-- A code's natural-number index in mathlib's explicit Gödel numbering. -/
def index (c : Code) : ℕ := Encodable.encode c

/-- Every natural number describes a partial-recursive program in the reference numbering. -/
def program (e : ℕ) : Code := Denumerable.ofNat Code e

@[simp]
theorem program_index (c : Code) : program (index c) = c := by
  simp [program, index]

@[simp]
theorem index_program (e : ℕ) : index (program e) = e := by
  simp [program, index]

/-- Reference universal application, as a partial function. -/
def app (e n : ℕ) : Part ℕ := (program e).eval n

@[simp]
theorem app_index (c : Code) (n : ℕ) : app (index c) n = c.eval n := by
  simp [app]

/-- Uniform partial recursiveness of reference universal evaluation. -/
theorem app_partrec : Partrec₂ app :=
  Code.eval_part.comp₂ ((Computable.ofNat Code).comp Computable.fst) Computable.snd

/-- Explicit specialization: insert `a` as the first component of the input pair. -/
def specialize (e a : ℕ) : ℕ := index (Code.curry (program e) a)

/-- The specializer is primitive recursive in both the program index and its fixed input. -/
theorem specialize_primrec : Primrec₂ specialize := by
  exact Primrec.encode.comp (Code.primrec₂_curry.comp
    ((Primrec.ofNat Code).comp Primrec.fst) Primrec.snd)

/-- The s-m-n equation is equality of partial values, so it also preserves divergence. -/
@[simp]
theorem smn (e a b : ℕ) : app (specialize e a) b = app e (Nat.pair a b) := by
  simp [specialize, app, Code.eval_curry]

/-- The corresponding partial-function equality. -/
theorem smn_fun (e a : ℕ) : app (specialize e a) = fun b => app e (Nat.pair a b) :=
  funext (smn e a)

/-- Every partial-recursive function is represented by an index of the reference numbering. -/
theorem exists_index {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ e, app e = f := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  refine ⟨index c, funext fun n => ?_⟩
  simpa using congrFun hc n

/-- Total computable functions have indices with the stated numerical output. -/
theorem exists_total_index {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e, ∀ n, app e n = Part.some (f n) := by
  obtain ⟨e, he⟩ := exists_index hf
  refine ⟨e, fun n => ?_⟩
  rw [he]
  simp

end EffectiveTopos.Computability.Kleene
