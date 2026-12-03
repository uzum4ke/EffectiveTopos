module

public import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl
public import Mathlib.Logic.Function.Basic

/-!
# Register arithmetic subroutines

These finite-control loops implement the register operations used by the
binary adapter. Their specifications include all untouched registers
and the binary word, so they can be used in any surrounding control graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl

abbrev Reaches {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ) :=
  StateTransition.Reaches (step M)

variable {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ)

theorem edge {a b : Config R Λ} (h : step M a = some b) : Reaches M a b :=
  Relation.ReflTransGen.single h

theorem jump_reaches (q next : Λ) (h : M q = .jump next)
    (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some q, regs, word⟩ ⟨some next, regs, word⟩ :=
  edge M (by simp [step, h])

theorem inc_reaches (q next : Λ) (r : Fin R) (h : M q = .inc r next)
    (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some q, regs, word⟩
      ⟨some next, Function.update regs r (regs r + 1), word⟩ :=
  edge M (by simp [step, h])

theorem dec_zero_reaches (q zero positive : Λ) (r : Fin R)
    (h : M q = .dec r zero positive) (regs : Registers R) (word : List Bool)
    (hz : regs r = 0) :
    Reaches M ⟨some q, regs, word⟩ ⟨some zero, regs, word⟩ :=
  edge M (by simp [step, h, hz])

theorem dec_pos_reaches (q zero positive : Λ) (r : Fin R)
    (h : M q = .dec r zero positive) (regs : Registers R) (word : List Bool)
    (hz : regs r ≠ 0) :
    Reaches M ⟨some q, regs, word⟩
      ⟨some positive, Function.update regs r (regs r - 1), word⟩ :=
  edge M (by simp [step, h, hz])

theorem double_move_correct (loop add₁ add₂ done : Λ) (src dst : Fin R)
    (hne : src ≠ dst) (hl : M loop = .dec src done add₁)
    (h₁ : M add₁ = .inc dst add₂) (h₂ : M add₂ = .inc dst loop)
    (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some loop, regs, word⟩
      ⟨some done, Function.update (Function.update regs src 0)
        dst (regs dst + 2 * regs src), word⟩ := by
  suffices ∀ n (regs : Registers R), regs src = n →
      Reaches M ⟨some loop, regs, word⟩
        ⟨some done, Function.update (Function.update regs src 0)
          dst (regs dst + 2 * n), word⟩ from this (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr
    have he : Function.update (Function.update regs src 0) dst (regs dst + 2 * 0) = regs := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = dst <;> simp_all [Function.update_apply]
    rw [he]
    exact dec_zero_reaches M loop done add₁ src hl regs word hr
  | succ n ih =>
    intro regs hr
    have hs := dec_pos_reaches M loop done add₁ src hl regs word (by omega)
    simp only [hr, Nat.add_sub_cancel] at hs
    have ha := inc_reaches M add₁ add₂ dst h₁ (Function.update regs src n) word
    simp only [Function.update_of_ne hne.symm] at ha
    have hb := inc_reaches M add₂ loop dst h₂
      (Function.update (Function.update regs src n) dst (regs dst + 1)) word
    simp only [Function.update_self, Function.update_idem] at hb
    let rs := Function.update (Function.update regs src n) dst (regs dst + 1 + 1)
    have ht := ih rs (by simp [rs, hne])
    have he : Function.update (Function.update rs src 0) dst (rs dst + 2 * n) =
        Function.update (Function.update regs src 0) dst (regs dst + 2 * (n + 1)) := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = dst <;>
        simp_all [rs, Function.update_apply] <;> omega
    rw [he] at ht
    exact hs.trans (ha.trans (hb.trans ht))

theorem half_correct (loop odd add evenDone oddDone : Λ) (src tmp : Fin R)
    (hne : src ≠ tmp) (hl : M loop = .dec src evenDone odd)
    (ho : M odd = .dec src oddDone add) (ha : M add = .inc tmp loop)
    (k : ℕ) (bit : Bool) (regs : Registers R) (word : List Bool)
    (hr : regs src = 2 * k + bit.toNat) :
    Reaches M ⟨some loop, regs, word⟩
      ⟨some (if bit then oddDone else evenDone),
        Function.update (Function.update regs src 0) tmp (regs tmp + k), word⟩ := by
  induction k generalizing regs with
  | zero =>
    cases bit with
    | false =>
      have hz : regs src = 0 := by simpa using hr
      have he : Function.update (Function.update regs src 0) tmp (regs tmp + 0) = regs := by
        ext i
        by_cases hi : i = src <;> by_cases hj : i = tmp <;> simp_all [Function.update_apply]
      simpa only [Bool.false_eq_true, ite_false, he] using
        dec_zero_reaches M loop evenDone odd src hl regs word hz
    | true =>
      have hz : regs src = 1 := by simpa using hr
      have hs := dec_pos_reaches M loop evenDone odd src hl regs word (by omega)
      have ht := dec_zero_reaches M odd oddDone add src ho (Function.update regs src 0)
        word (by simp)
      simp only [hz, Nat.sub_self] at hs
      have he : Function.update (Function.update regs src 0) tmp (regs tmp + 0) =
          Function.update regs src 0 := by simp [Function.update_of_ne hne.symm]
      simpa only [Reaches, StateTransition.Reaches, ite_true, he]
        using hs.trans ht
  | succ k ih =>
    have hz : regs src ≠ 0 := by omega
    have hs := dec_pos_reaches M loop evenDone odd src hl regs word hz
    let rs₁ := Function.update regs src (regs src - 1)
    have hpos : rs₁ src ≠ 0 := by simp only [rs₁, Function.update_self]; omega
    have ht := dec_pos_reaches M odd oddDone add src ho rs₁ word hpos
    let rs₂ := Function.update regs src (regs src - 2)
    have he₂ : Function.update rs₁ src (rs₁ src - 1) = rs₂ := by
      simp [rs₁, rs₂, Nat.sub_sub]
    rw [he₂] at ht
    have hu := inc_reaches M add loop tmp ha rs₂ word
    simp only [rs₂, Function.update_of_ne hne.symm] at hu
    let rs₃ := Function.update rs₂ tmp (regs tmp + 1)
    have hv := ih rs₃ (by simp only [rs₃, rs₂, Function.update_of_ne hne,
      Function.update_self]; omega)
    have he : Function.update (Function.update rs₃ src 0) tmp (rs₃ tmp + k) =
        Function.update (Function.update regs src 0) tmp (regs tmp + (k + 1)) := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = tmp <;>
        simp_all [rs₃, rs₂, Function.update_apply] <;> omega
    rw [he] at hv
    exact hs.trans (ht.trans (hu.trans hv))

end EffectiveTopos.Computability.TuringMachine.Compiler.RegisterControl
