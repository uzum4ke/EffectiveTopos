module

public import EffectiveTopos.Computability.TuringMachine.Compiler.RegisterMacros
public import EffectiveTopos.Computability.TuringMachine.Compiler.Word
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

/-!
# Binary input and output for register control

Input is read most significant bit first by removing the rightmost bit of the
native word. Output is emitted least significant bit first by successive
verified divisions by two.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.BinaryIO

open RegisterControl

/-- Horner evaluation, with an initial accumulator, from the right of a binary word. -/
def accumulate (word : List Bool) (acc : ℕ) : ℕ :=
  word.reverse.foldl (fun n b => 2 * n + b.toNat) acc

@[simp]
theorem accumulate_nil (acc : ℕ) : accumulate [] acc = acc := rfl

@[simp]
theorem accumulate_snoc (word : List Bool) (bit : Bool) (acc : ℕ) :
    accumulate (word ++ [bit]) acc = accumulate word (2 * acc + bit.toNat) := by
  simp [accumulate, List.reverse_append]

theorem accumulate_eq (word : List Bool) (acc : ℕ) :
    accumulate word acc = 2 ^ word.length * acc + decodeSymbols (Word.symbols word) := by
  induction word with
  | nil => simp [accumulate, decodeSymbols]
  | cons b word ih =>
    simp only [accumulate, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at *
    rw [ih]
    cases b <;> simp [Word.symbols, Symbol.ofBool, decodeSymbols, Nat.pow_succ] <;> ring

@[simp]
theorem accumulate_bits (n : ℕ) : accumulate n.bits 0 = n := by
  rw [accumulate_eq]
  simp only [Nat.mul_zero, Nat.zero_add]
  exact decodeSymbols_encodeNat n

variable {R : ℕ} {Λ : Type*} (M : Λ → Op R Λ)

theorem input_correct (input run : Λ) (copy clear loop add₁ add₂ done : Bool → Λ)
    (r tmp : Fin R) (hne : r ≠ tmp)
    (hinput : M input = .read run (copy false) (copy true))
    (hcopy : ∀ b, M (copy b) = .copy r tmp (clear b))
    (hclear : ∀ b, M (clear b) = .clear r (loop b))
    (hloop : ∀ b, M (loop b) = .dec tmp (done b) (add₁ b))
    (hadd₁ : ∀ b, M (add₁ b) = .inc r (add₂ b))
    (hadd₂ : ∀ b, M (add₂ b) = .inc r (loop b))
    (hdone : ∀ b, M (done b) = if b then .inc r input else .jump input)
    (regs : Registers R) (word : List Bool) (hz : regs tmp = 0) :
    Reaches M ⟨some input, regs, word⟩
      ⟨some run, Function.update regs r (accumulate word (regs r)), []⟩ := by
  induction word using List.reverseRecOn generalizing regs with
  | nil =>
    simpa only [accumulate_nil, Function.update_eq_self] using
      edge M (show step M ⟨some input, regs, []⟩ = some ⟨some run, regs, []⟩ by
        simp [step, hinput])
  | append_singleton word b ih =>
    have hread : step M ⟨some input, regs, word ++ [b]⟩ =
        some ⟨some (copy b), regs, word⟩ := by
      cases b <;> simp [step, hinput]
    have hc : step M ⟨some (copy b), regs, word⟩ =
        some ⟨some (clear b), Function.update regs tmp (regs r), word⟩ := by
      simp [step, hcopy]
    let rs₁ := Function.update regs tmp (regs r)
    have hz' : step M ⟨some (clear b), rs₁, word⟩ =
        some ⟨some (loop b), Function.update rs₁ r 0, word⟩ := by
      simp [step, hclear]
    let rs₂ := Function.update rs₁ r 0
    have hd := double_move_correct M (loop b) (add₁ b) (add₂ b) (done b) tmp r hne.symm
      (hloop b) (hadd₁ b) (hadd₂ b) rs₂ word
    let rs₃ := Function.update regs r (2 * regs r)
    have hdouble : Function.update (Function.update rs₂ tmp 0) r
        (rs₂ r + 2 * rs₂ tmp) = rs₃ := by
      ext i
      by_cases hi : i = r <;> by_cases ht : i = tmp <;>
        simp_all [rs₃, rs₂, rs₁, Function.update_apply, Ne.symm hne]
    rw [hdouble] at hd
    let rs₄ := Function.update regs r (2 * regs r + b.toNat)
    have hb : step M ⟨some (done b), rs₃, word⟩ =
        some ⟨some input, rs₄, word⟩ := by
      cases b <;> simp [step, hdone, rs₃, rs₄, Function.update_idem]
    have ht := ih rs₄ (by simp [rs₄, hne.symm, hz])
    have he : Function.update rs₄ r (accumulate word (rs₄ r)) =
        Function.update regs r (accumulate (word ++ [b]) (regs r)) := by
      simp [rs₄, Function.update_idem]
    rw [he] at ht
    exact (edge M hread).trans ((edge M hc).trans ((edge M hz').trans
      (hd.trans ((edge M hb).trans ht))))


theorem output_correct (start restore clear loop odd add evenDone oddDone transfer halt : Λ)
    (r tmp : Fin R) (hne : r ≠ tmp)
    (hstart : M start = .dec r halt restore) (hrestore : M restore = .inc r clear)
    (hclear : M clear = .clear tmp loop) (hloop : M loop = .dec r evenDone odd)
    (hodd : M odd = .dec r oddDone add) (hadd : M add = .inc tmp loop)
    (heven : M evenDone = .emit false transfer) (hoddDone : M oddDone = .emit true transfer)
    (htransfer : M transfer = .copy tmp r start) (hhalt : M halt = .halt)
    (regs : Registers R) (word : List Bool) :
    ∃ out, Reaches M ⟨some start, regs, word⟩
      ⟨none, out, word ++ (regs r).bits⟩ := by
  suffices ∀ n (regs : Registers R), regs r = n → ∀ word,
      ∃ out, Reaches M ⟨some start, regs, word⟩ ⟨none, out, word ++ n.bits⟩ from
    this (regs r) regs rfl word
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro regs hr word
    by_cases hn : n = 0
    · have hs := dec_zero_reaches M start halt restore r hstart regs word (by omega)
      have ht : step M ⟨some halt, regs, word⟩ = some ⟨none, regs, word⟩ := by
        simp [step, hhalt]
      exact ⟨regs, by simpa [Reaches, StateTransition.Reaches, hn] using hs.trans (edge M ht)⟩
    · have hs := dec_pos_reaches M start halt restore r hstart regs word (by omega)
      simp only [hr] at hs
      let rs₁ := Function.update regs r (n - 1)
      have ht := inc_reaches M restore clear r hrestore rs₁ word
      have hback : Function.update rs₁ r (rs₁ r + 1) = regs := by
        have hv : n - 1 + 1 = regs r := by omega
        simp only [rs₁, Function.update_self, hv, Function.update_idem,
          Function.update_eq_self]
      rw [hback] at ht
      have hc : step M ⟨some clear, regs, word⟩ =
          some ⟨some loop, Function.update regs tmp 0, word⟩ := by
        simp [step, hclear]
      let rs₂ := Function.update regs tmp 0
      have hrepr : rs₂ r = 2 * n.div2 + n.bodd.toNat := by
        simp only [rs₂, Function.update_of_ne hne, hr]
        have := Nat.bodd_add_div2 n
        omega
      have hh := half_correct M loop odd add evenDone oddDone r tmp hne hloop hodd hadd
        n.div2 n.bodd rs₂ word hrepr
      let rs₃ := Function.update (Function.update rs₂ r 0) tmp (rs₂ tmp + n.div2)
      have he : step M ⟨some (if n.bodd then oddDone else evenDone), rs₃, word⟩ =
          some ⟨some transfer, rs₃, word ++ [n.bodd]⟩ := by
        cases hb : n.bodd <;> simp [step, hb, heven, hoddDone]
      let rs₄ := Function.update rs₃ r (rs₃ tmp)
      have hp : step M ⟨some transfer, rs₃, word ++ [n.bodd]⟩ =
          some ⟨some start, rs₄, word ++ [n.bodd]⟩ := by
        simp [step, htransfer, rs₄]
      have hquot : rs₄ r = n.div2 := by simp [rs₄, rs₃, rs₂]
      have hlt : n.div2 < n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨out, ho⟩ := ih n.div2 hlt rs₄ hquot (word ++ [n.bodd])
      have hb : n.div2 = 0 → n.bodd = true := by
        intro hq
        have hv := Nat.bodd_add_div2 n
        cases hbit : n.bodd <;> simp_all
      have hbits : n.bits = n.bodd :: n.div2.bits := by
        simpa only [Nat.bit_bodd_div2] using (Nat.bits_append_bit n.div2 n.bodd hb)
      refine ⟨out, ?_⟩
      have hpath := hs.trans (ht.trans ((edge M hc).trans
        (hh.trans ((edge M he).trans ((edge M hp).trans ho)))))
      simpa only [Reaches, StateTransition.Reaches, hr, List.append_assoc,
        List.singleton_append, ← hbits] using hpath

end EffectiveTopos.Computability.TuringMachine.Compiler.BinaryIO
