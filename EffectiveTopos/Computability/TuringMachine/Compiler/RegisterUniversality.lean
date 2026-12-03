module

public import EffectiveTopos.Computability.Kleene.Numbering
public import EffectiveTopos.Vendor.Register.ComputabilityEquivalence.Models.RegisterCompile
import Mathlib.Tactic.FinCases

/-!
# A finite register program for reference universal application

The imported register compiler is proved by induction on the partial-recursive
basis. This file specializes it once: register zero receives the numerical
input, register one the reference program index, and register two the answer.
Both convergence and divergence are covered by the program specification.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler

open ComputabilityEquivalence

/-- A bounded finite register program implementing the universal reference function. -/
structure UniversalRegisterProgram where
  program : Register.Program
  bound : ℕ
  bound_gt : 2 < bound
  targets : Register.TargetsLE program.length program
  mentions : Register.MentionsLT bound program
  spec : ∀ (n e : ℕ) (regs : Register.Registers), regs 0 = n → regs 1 = e →
    (∀ j, 2 ≤ j → j < bound → regs j = 0) →
    ∀ y, y ∈ Kleene.app e n ↔
      ∃ out, Register.BlockTrans program regs out ∧ out 2 = y

theorem exists_universal_register_program : Nonempty UniversalRegisterProgram := by
  have hf : Partrec₂ fun n e => Kleene.app e n :=
    Kleene.app_partrec.comp Computable.snd Computable.fst
  have hv : Nat.Partrec' (fun v : List.Vector ℕ 2 => Kleene.app v.tail.head v.head) :=
    Nat.Partrec'.part_iff₂.mpr hf
  obtain ⟨p, bound, hb, ht, hm, hs⟩ := (Register.compiled_of_partrec' hv).exists_block'
  refine ⟨⟨p, bound, hb, ht, hm, ?_⟩⟩
  intro n e regs h0 h1 hz y
  let v : List.Vector ℕ 2 := List.Vector.cons n (List.Vector.cons e List.Vector.nil)
  have hi : ∀ i : Fin 2, regs i = v.get i := by
    intro i
    fin_cases i <;> simp [v, h0, h1]
    rfl
  have hp := hs v regs hi hz
  change (∀ y, y ∈ Kleene.app e n →
    ∃ out, Register.BlockTrans p regs out ∧ out 2 = y) ∧
    (∀ out, Register.BlockTrans p regs out → (Kleene.app e n).Dom) at hp
  constructor
  · exact hp.1 y
  · rintro ⟨out, hout, hy⟩
    have hd := hp.2 out hout
    obtain ⟨computed, hcomputed, hvalue⟩ := hp.1 _ (Part.get_mem hd)
    have heq := Register.blockTrans_unique hout hcomputed
    have hv' : y = (Kleene.app e n).get hd :=
      hy.symm.trans ((congrArg (fun r : Register.Registers => r 2) heq).trans hvalue)
    exact hv'.symm ▸ Part.get_mem hd

end EffectiveTopos.Computability.TuringMachine.Compiler
