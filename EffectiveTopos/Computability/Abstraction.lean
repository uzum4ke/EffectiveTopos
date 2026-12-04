module

public import EffectiveTopos.Computability.Combinators

/-!
# Nested bracket abstraction

Syntactic abstraction constructs a program without evaluating its body.
Consequently nested abstractions have total initial stages even when the
body is partial. This supplies the parameterized programs used below.
-/

@[expose] public section

namespace EffectiveTopos.Computability.PartialCombinatoryAlgebra

variable {A V : Type*} (p : PartialCombinatoryAlgebra A)

def abstractTerm (p : PartialCombinatoryAlgebra A) [DecidableEq V] (x : V) : Term A V → Term A V
  | .atom a => .app (.atom p.k) (.atom a)
  | .var y => if y = x then .atom p.identity else .app (.atom p.k) (.var y)
  | .app f a => .app (.app (.atom p.s) (p.abstractTerm x f)) (p.abstractTerm x a)

@[simp] theorem evaluate_abstractTerm [DecidableEq V] (x : V) (env : V → A)
    (t : Term A V) : p.evaluate env (p.abstractTerm x t) = Part.some (p.abstract x env t) := by
  induction t with
  | atom a => simp [abstractTerm, evaluate, abstract, p.kApply_spec]
  | var y => by_cases h : y = x <;> simp [abstractTerm, abstract, evaluate, h, p.kApply_spec]
  | app f a hf ha => simp [abstractTerm, abstract, evaluate, hf, ha, p.sFirst_spec]

def lambda₂ (t : Term A (Fin 2)) : A :=
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 t)

def lambda₂At (t : Term A (Fin 2)) (a : A) : A :=
  p.abstract 1 (Function.update (fun _ => p.k) 0 a) t

@[simp] theorem app_lambda₂ (t : Term A (Fin 2)) (a : A) :
    p.app (p.lambda₂ t) a = Part.some (p.lambda₂At t a) := by
  simp [lambda₂, lambda₂At, p.app_abstract]

theorem app_lambda₂At (t : Term A (Fin 2)) (a b : A) :
    p.app (p.lambda₂At t a) b =
      p.evaluate (Function.update (Function.update (fun _ => p.k) 0 a) 1 b) t :=
  p.app_abstract _ _ _ _

/-- A code for `fun a b => r (pair a b)`, with a total first stage. -/
def curryPair (r : A) : A :=
  let x : Term A (Fin 2) := .var 0
  let y : Term A (Fin 2) := .var 1
  let pairTerm : Term A (Fin 2) :=
    .app (.app (.atom p.s) (.app (.app (.atom p.s) (.atom p.identity))
      (.app (.atom p.k) x))) (.app (.atom p.k) y)
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (.app (.atom r) pairTerm))

def curryPairAt (r a : A) : A :=
  let x : Term A (Fin 2) := .var 0
  let y : Term A (Fin 2) := .var 1
  let pairTerm : Term A (Fin 2) :=
    .app (.app (.atom p.s) (.app (.app (.atom p.s) (.atom p.identity))
      (.app (.atom p.k) x))) (.app (.atom p.k) y)
  p.abstract 1 (Function.update (fun _ => p.k) 0 a) (.app (.atom r) pairTerm)

@[simp] theorem app_curryPair (r a : A) :
    p.app (p.curryPair r) a = Part.some (p.curryPairAt r a) := by
  simp only [curryPair, p.app_abstract, p.evaluate_abstractTerm, curryPairAt]

@[simp] theorem app_curryPairAt (r a b : A) :
    p.app (p.curryPairAt r a) b = p.app r (p.pair a b) := by
  simp [curryPairAt, p.app_abstract, evaluate, p.kApply_spec, p.sFirst_spec, pair]

def Term.pair (t s : Term A V) : Term A V :=
  .app (.app (.atom (p.curryPair p.identity)) t) s

@[simp] theorem evaluate_pair (env : V → A) (t s : Term A V) :
    p.evaluate env (Term.pair p t s) =
      (p.evaluate env t).bind (fun a => (p.evaluate env s).map (p.pair a)) := by
  have hfun (a : A) : p.app (p.curryPairAt p.identity a) =
      fun b => Part.some (p.pair a b) := funext fun b => by simp
  simp only [Term.pair, evaluate, Part.bind_some, Part.bind_assoc, p.app_curryPair,
    hfun, Part.bind_some_eq_map]

/-- Uniform construction of a composition program from a pair of codes. -/
def composeCode : A :=
  let x : Term A Unit := .var ()
  p.abstract () (fun _ => p.k) (.app
    (.app (.atom p.s) (.app (.atom p.k) (.app (.atom p.first) x)))
    (.app (.atom p.second) x))

@[simp] theorem app_composeCode (f g : A) :
    p.app p.composeCode (p.pair f g) = Part.some (p.compose f g) := by
  simp [composeCode, p.app_abstract, evaluate, p.kApply_spec, p.sFirst_spec, compose]

end EffectiveTopos.Computability.PartialCombinatoryAlgebra
