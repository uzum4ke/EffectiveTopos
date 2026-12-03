module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Unary
public import Mathlib.Data.Fintype.Option

/-!
# Starting a tape controller after a straight-line loader

The loader writes its register file while moving left. This finite boot routine
returns to the right-hand register boundary before entering the controller.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Boot

open Turing Unary

variable {Λ Δ : Type*}

def renameStmt (f : Λ → Δ) : Stmt Λ → Stmt Δ
  | .move d s => .move d (renameStmt f s)
  | .write a s => .write a (renameStmt f s)
  | .load a s => .load a (renameStmt f s)
  | .branch p s t => .branch p (renameStmt f s) (renameStmt f t)
  | .goto q => .goto (fun a v => f (q a v))
  | .halt => .halt

def renameCfg (f : Λ → Δ) (c : Cfg Λ) : Cfg Δ := ⟨c.l.map f, c.var, c.Tape⟩

theorem rename_aux (f : Λ → Δ) (s : Stmt Λ) (v : Symbol) (t : Tape Symbol) :
    TM1.stepAux (renameStmt f s) v t = renameCfg f (TM1.stepAux s v t) := by
  induction s generalizing v t with
  | branch p s₁ s₂ ih₁ ih₂ =>
    cases h : p t.head v <;> simp [renameStmt, TM1.stepAux, h, ih₁, ih₂]
  | move d s ih | write a s ih | load a s ih => simp [renameStmt, TM1.stepAux, ih]
  | goto q | halt => rfl

def machine [Inhabited Λ] (M : Λ → Stmt Λ) : Option Λ → Stmt (Option Λ)
  | none => homeStmt none (some default)
  | some q => renameStmt some (M q)

theorem step_correct [Inhabited Λ] (M : Λ → Stmt Λ) (c : Cfg Λ) :
    TM1.step (machine M) (renameCfg some c) = (TM1.step M c).map (renameCfg some) := by
  rcases c with ⟨q, v, tape⟩
  cases q with
  | none => rfl
  | some q => simp [renameCfg, TM1.step, machine, rename_aux]

theorem eval_correct [Inhabited Λ] (M : Λ → Stmt Λ) (c : Cfg Λ) :
    StateTransition.eval (TM1.step (machine M)) (renameCfg some c) =
      (StateTransition.eval (TM1.step M) c).map (renameCfg some) :=
  Execution.eval_map _ _ (step_correct M) c

theorem starts [Inhabited Λ] (M : Λ → Stmt Λ)
    (left tail : List Symbol) (hl : nonblank left) :
    Reaches (machine M) (cfg none .blank [] (left.reverse ++ .zero :: .blank :: tail))
      (renameCfg some (cfg default .blank left (.zero :: .blank :: tail))) := by
  have hr : nonblank left.reverse := by simpa only [nonblank, List.mem_reverse] using hl
  simpa [Reaches, StateTransition.Reaches, renameCfg, cfg] using
    Relation.TransGen.to_reflTransGen
      (home_correct (machine M) none (some default) rfl left.reverse hr [] tail .blank)

theorem supports [Inhabited Λ] [Fintype Λ] (M : Λ → Stmt Λ) :
    TM1.Supports (machine M) Finset.univ := by
  have hall (s : Stmt (Option Λ)) : TM1.SupportsStmt Finset.univ s := by
    induction s <;> simp_all [TM1.SupportsStmt]
  exact ⟨Finset.mem_univ _, fun q _ => hall _⟩

end EffectiveTopos.Computability.TuringMachine.Compiler.Boot
