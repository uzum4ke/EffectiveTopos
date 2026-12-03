module

public import EffectiveTopos.Computability.Kleene.SCode
public import EffectiveTopos.Computability.Kleene.UniversalCode
public import EffectiveTopos.Computability.PartialCombinatoryAlgebra

/-!
# The reference first Kleene algebra

This file proves the full PCA laws for the standard partial-recursive numbering.
The specialization transformation and the K/S program generators are explicit.
The S index is fixed by the generated syntax. Its `noncomputable` annotation
suppresses eager materialization of enormous closed Gödel indices when importing
the module; the generator and its complete partial-evaluation laws are provided
in `SCode.lean`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.Kleene

open Nat.Partrec

/-- The program index for a constant function, computed directly from its syntax. -/
def constant (a : ℕ) : ℕ := index (Code.const a)

@[simp]
theorem constant_app (a b : ℕ) : app (constant a) b = Part.some a := by
  simp [constant]

theorem constant_primrec : Primrec constant := Primrec.encode.comp Code.primrec_const

/-- A reference program implementing the constant-program generator exists. -/
theorem exists_k : ∃ k, ∀ a, app k a = Part.some (constant a) := by
  exact exists_total_index constant_primrec.to_comp

/-- The partial operation represented by the last stage of S, on three arguments. -/
def sBody (p : ℕ × ℕ × ℕ) : Part ℕ :=
  (app p.1 p.2.2).bind fun ac => (app p.2.1 p.2.2).bind fun bc => app ac bc

theorem sBody_partrec : Partrec sBody := by
  apply Partrec.bind
    (app_partrec.comp Computable.fst (Computable.snd.comp Computable.snd))
  change Partrec (fun p : (ℕ × ℕ × ℕ) × ℕ =>
    (app p.1.2.1 p.1.2.2).bind fun bc => app p.2 bc)
  apply Partrec.bind
    (app_partrec.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  change Partrec (fun p : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => app p.1.2 p.2)
  exact app_partrec.comp (Computable.snd.comp Computable.fst) Computable.snd

/-- A program for the body of S on a naturally encoded triple exists. -/
theorem exists_sBody : ∃ d, ∀ a b c,
    app d (Nat.pair a (Nat.pair b c)) = sBody (a, b, c) := by
  exact ⟨index (sBodyCode appCode), fun a b c => by
    simpa only [app_index, sBody] using sBodyCode_eval appCode appCode_eval a b c⟩

/-- The staged S programs exist with total first and second applications. -/
theorem exists_s : ∃ s, (∀ a, (app s a).Dom) ∧
    (∀ a b, ((app s a).bind fun sa => app sa b).Dom) ∧
    ∀ a b c, ((app s a).bind fun sa => app sa b).bind (fun sab => app sab c) =
      (app a c).bind (fun ac => (app b c).bind fun bc => app ac bc) :=
  ⟨index (sCode appCode), sCode_spec appCode appCode_eval⟩

/-- The explicit index of the program that generates constant programs. -/
def k : ℕ := index constantIndexCode

theorem k_spec (a : ℕ) : app k a = Part.some (constant a) := by simp [k, constant]

/-- The exact index of the generated S program.
The annotation prevents eager creation of its very large numerical code. -/
noncomputable def s : ℕ := index (sCode appCode)

@[simp]
theorem s_eq_code : s = index (sCode appCode) := rfl

/-- Kleene's first algebra for mathlib's standard numbering.
The machine-to-numbering comparison is not assumed by this definition. -/
noncomputable def algebra : PartialCombinatoryAlgebra ℕ where
  app := app
  k := k
  s := s
  k_total a := by rw [k_spec]; trivial
  s_total₁ := (sCode_spec appCode appCode_eval).1
  s_total₂ := (sCode_spec appCode appCode_eval).2.1
  k_rule a b := by rw [k_spec, Part.bind_some, constant_app]
  s_rule := (sCode_spec appCode appCode_eval).2.2

/-- An explicit identity index. -/
def identity : ℕ := index Code.id

@[simp]
theorem identity_app (a : ℕ) : app identity a = Part.some a := by simp [identity]

/-- The explicit numerical pairing program. -/
def pairing : ℕ := index (Code.pair Code.left Code.right)

@[simp]
theorem pairing_app (a b : ℕ) : app pairing (Nat.pair a b) = Part.some (Nat.pair a b) := by
  simp [pairing]

def first : ℕ := index Code.left

def second : ℕ := index Code.right

@[simp]
theorem first_app (a b : ℕ) : app first (Nat.pair a b) = Part.some a := by
  simp [first, Code.eval]

@[simp]
theorem second_app (a b : ℕ) : app second (Nat.pair a b) = Part.some b := by
  simp [second, Code.eval]

end EffectiveTopos.Computability.Kleene
