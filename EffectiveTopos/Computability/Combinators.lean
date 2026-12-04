module

public import EffectiveTopos.Computability.PartialCombinatoryAlgebra
public import Mathlib.Logic.Function.Basic

/-!
# Programming in a partial combinatory algebra

Totality of the initial K and S stages supplies actual elements, without an
additional choice axiom. From these we derive identity, composition, Boolean
selection, pairing and projections, and bracket abstraction for expressions.
-/

@[expose] public section

namespace EffectiveTopos.Computability.PartialCombinatoryAlgebra

variable {A : Type*} (p : PartialCombinatoryAlgebra A)

/-- The total first application of K. -/
def kApply (a : A) : A := (p.app p.k a).get (p.k_total a)

theorem kApply_spec (a : A) : p.app p.k a = Part.some (p.kApply a) :=
  (Part.some_get (p.k_total a)).symm

@[simp]
theorem app_kApply (a b : A) : p.app (p.kApply a) b = Part.some a := by
  have h := p.k_rule a b
  rw [p.kApply_spec, Part.bind_some] at h
  exact h

/-- The total first two applications of S. -/
def sApply (a b : A) : A :=
  ((p.app p.s a).bind fun sa => p.app sa b).get (p.s_total₂ a b)

theorem sApply_spec (a b : A) :
    (p.app p.s a).bind (fun sa => p.app sa b) = Part.some (p.sApply a b) :=
  (Part.some_get (p.s_total₂ a b)).symm

theorem app_sApply (a b c : A) : p.app (p.sApply a b) c =
    (p.app a c).bind (fun ac => (p.app b c).bind fun bc => p.app ac bc) := by
  have h := p.s_rule a b c
  rw [p.sApply_spec, Part.bind_some] at h
  exact h

/-- The identity combinator S K K. -/
def identity : A := p.sApply p.k p.k

@[simp]
theorem app_identity (a : A) : p.app p.identity a = Part.some a := by
  simp [identity, p.app_sApply, p.kApply_spec]

/-- A realizer of composition, built uniformly from the two given realizers. -/
def compose (a b : A) : A := p.sApply (p.kApply a) b

@[simp]
theorem app_compose (a b c : A) :
    p.app (p.compose a b) c = (p.app b c).bind (p.app a) := by
  simp [compose, p.app_sApply]

/-- The false Boolean, K I; the true Boolean is K itself. -/
def falsehood : A := p.kApply p.identity

@[simp]
theorem falsehood_rule (a b : A) :
    (p.app p.falsehood a).bind (fun fa => p.app fa b) = Part.some b := by
  simp [falsehood]

/-- A pair passes its two components to a consumer. -/
def pair (a b : A) : A := p.sApply (p.sApply p.identity (p.kApply a)) (p.kApply b)

theorem app_pair (a b consumer : A) :
    p.app (p.pair a b) consumer =
      (p.app consumer a).bind (fun ca => p.app ca b) := by
  simp [pair, p.app_sApply]

/-- Apply a pair to the true Boolean. -/
def first : A := p.sApply p.identity (p.kApply p.k)

/-- Apply a pair to the false Boolean. -/
def second : A := p.sApply p.identity (p.kApply p.falsehood)

@[simp]
theorem first_pair (a b : A) : p.app p.first (p.pair a b) = Part.some a := by
  simpa [first, p.app_sApply, p.app_pair] using p.k_rule a b

@[simp]
theorem second_pair (a b : A) : p.app p.second (p.pair a b) = Part.some b := by
  simp [second, p.app_sApply, p.app_pair]

/-- Expressions with constants, variables and application. -/
inductive Term (A V : Type*)
  | atom (a : A)
  | var (x : V)
  | app (f x : Term A V)

variable {V : Type*}

/-- Strict partial evaluation of an expression at a valuation. -/
def evaluate (p : PartialCombinatoryAlgebra A) (env : V → A) : Term A V → Part A
  | .atom a => .some a
  | .var x => .some (env x)
  | .app f x => (p.evaluate env f).bind fun f => (p.evaluate env x).bind (p.app f)

/-- Bracket abstraction interpreted as an actual element of the PCA. -/
def abstract (p : PartialCombinatoryAlgebra A) [DecidableEq V] (x : V) (env : V → A) : Term A V → A
  | .atom a => p.kApply a
  | .var y => if y = x then p.identity else p.kApply (env y)
  | .app f a => p.sApply (p.abstract x env f) (p.abstract x env a)

/-- Combinatory completeness: abstraction represents substitution, including divergence. -/
theorem app_abstract [DecidableEq V] (x : V) (env : V → A) (t : Term A V) (a : A) :
    p.app (p.abstract x env t) a = p.evaluate (Function.update env x a) t := by
  induction t with
  | atom c => simp [abstract, evaluate]
  | var y =>
    by_cases h : y = x
    · subst y; simp [abstract, evaluate]
    · simp [abstract, evaluate, h]
  | app f t ihf iht => simp [abstract, evaluate, p.app_sApply, ihf, iht]

/-- The total first application of S. -/
def sFirst (a : A) : A := (p.app p.s a).get (p.s_total₁ a)

theorem sFirst_spec (a : A) : p.app p.s a = Part.some (p.sFirst a) :=
  (Part.some_get (p.s_total₁ a)).symm

@[simp]
theorem app_sFirst (a b : A) : p.app (p.sFirst a) b = Part.some (p.sApply a b) := by
  have h := p.sApply_spec a b
  rwa [p.sFirst_spec, Part.bind_some] at h

/-- Apply two programs to the same input and pair their results. -/
def fanout (a b : A) : A :=
  let x : Term A Unit := .var ()
  let ka : Term A Unit := .app (.atom p.k) (.app (.atom a) x)
  let kb : Term A Unit := .app (.atom p.k) (.app (.atom b) x)
  p.abstract () (fun _ => p.k)
    (.app (.app (.atom p.s) (.app (.app (.atom p.s) (.atom p.identity)) ka)) kb)

theorem app_fanout (a b c : A) :
    p.app (p.fanout a b) c =
      (p.app a c).bind (fun x => (p.app b c).map (p.pair x)) := by
  rw [fanout, p.app_abstract]
  simp [evaluate, p.sFirst_spec, p.kApply_spec, Part.bind_assoc]
  simp only [← Part.bind_some_eq_map]
  rfl

end EffectiveTopos.Computability.PartialCombinatoryAlgebra
