module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Counter
public import Mathlib.Logic.Function.Basic

/-!
# Verified counter subroutines

These finite-control loops implement the register operations used by the
partial-recursive compiler. Their specifications include all untouched registers
and the binary word, so they can be used in any surrounding control graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine.Compiler.Counter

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

theorem clear_correct (loop done : Λ) (r : Fin R) (h : M loop = .dec r done loop)
    (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some loop, regs, word⟩ ⟨some done, Function.update regs r 0, word⟩ := by
  suffices ∀ n (regs : Registers R), regs r = n →
      Reaches M ⟨some loop, regs, word⟩ ⟨some done, Function.update regs r 0, word⟩ from
    this (regs r) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr
    simpa [← hr] using dec_zero_reaches M loop done loop r h regs word hr
  | succ n ih =>
    intro regs hr
    have hs := dec_pos_reaches M loop done loop r h regs word (by omega)
    have ht := ih (Function.update regs r n) (by simp)
    simp only [hr, Nat.add_sub_cancel] at hs
    simpa only [Reaches, StateTransition.Reaches, Function.update_idem] using hs.trans ht

theorem move_correct (loop add done : Λ) (src dst : Fin R) (hne : src ≠ dst)
    (hl : M loop = .dec src done add) (ha : M add = .inc dst loop)
    (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some loop, regs, word⟩
      ⟨some done, Function.update (Function.update regs src 0)
        dst (regs dst + regs src), word⟩ := by
  suffices ∀ n (regs : Registers R), regs src = n →
      Reaches M ⟨some loop, regs, word⟩
        ⟨some done, Function.update (Function.update regs src 0) dst (regs dst + n), word⟩ from
    this (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr
    have he : Function.update (Function.update regs src 0) dst (regs dst + 0) = regs := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = dst <;>
        simp_all [Function.update_apply]
    rw [he]
    exact dec_zero_reaches M loop done add src hl regs word hr
  | succ n ih =>
    intro regs hr
    have hs := dec_pos_reaches M loop done add src hl regs word (by omega)
    have ha' := inc_reaches M add loop dst ha (Function.update regs src n) word
    have ht := ih (Function.update (Function.update regs src n) dst (regs dst + 1))
      (by simp [hne])
    have he : Function.update
        (Function.update (Function.update (Function.update regs src n) dst (regs dst + 1)) src 0)
        dst (regs dst + 1 + n) =
        Function.update (Function.update regs src 0) dst (regs dst + (n + 1)) := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = dst <;>
        simp_all [Function.update_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    simp only [hr, Nat.add_sub_cancel] at hs
    simp only [Function.update_of_ne hne.symm] at ha'
    simp only [Function.update_self] at ht
    rw [he] at ht
    exact hs.trans (ha'.trans ht)

theorem drain2_correct (loop addA addB done : Λ) (src a b : Fin R)
    (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (hl : M loop = .dec src done addA) (ha : M addA = .inc a addB)
    (hb : M addB = .inc b loop) (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some loop, regs, word⟩
      ⟨some done, Function.update (Function.update (Function.update regs src 0)
        a (regs a + regs src)) b (regs b + regs src), word⟩ := by
  suffices ∀ n (regs : Registers R), regs src = n →
      Reaches M ⟨some loop, regs, word⟩
        ⟨some done, Function.update (Function.update (Function.update regs src 0)
          a (regs a + n)) b (regs b + n), word⟩ from this (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs hr
    have he : Function.update (Function.update (Function.update regs src 0)
        a (regs a + 0)) b (regs b + 0) = regs := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = a <;> by_cases hk : i = b <;>
        simp_all [Function.update_apply]
    rw [he]
    exact dec_zero_reaches M loop done addA src hl regs word hr
  | succ n ih =>
    intro regs hr
    have hs := dec_pos_reaches M loop done addA src hl regs word (by omega)
    have ha' := inc_reaches M addA addB a ha (Function.update regs src n) word
    have hb' := inc_reaches M addB loop b hb
      (Function.update (Function.update regs src n) a (regs a + 1)) word
    let rs := Function.update (Function.update (Function.update regs src n)
      a (regs a + 1)) b (regs b + 1)
    have ht := ih rs (by simp [rs, hsa, hsb])
    have he : Function.update (Function.update (Function.update rs src 0)
        a (rs a + n)) b (rs b + n) =
        Function.update (Function.update (Function.update regs src 0)
          a (regs a + (n + 1))) b (regs b + (n + 1)) := by
      ext i
      by_cases hi : i = src <;> by_cases hj : i = a <;> by_cases hk : i = b <;>
        simp_all [rs, Function.update_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    simp only [hr, Nat.add_sub_cancel] at hs
    simp only [Function.update_of_ne hsa.symm] at ha'
    simp only [Function.update_of_ne hab.symm, Function.update_of_ne hsb.symm] at hb'
    rw [he] at ht
    exact hs.trans (ha'.trans (hb'.trans ht))


theorem copy_correct (clear drain addDst addTmp restore restoreInc done : Λ)
    (src dst tmp : Fin R) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (hc : M clear = .dec dst drain clear)
    (hd : M drain = .dec src restore addDst)
    (ha : M addDst = .inc dst addTmp) (hb : M addTmp = .inc tmp drain)
    (hr : M restore = .dec tmp done restoreInc) (hi : M restoreInc = .inc src restore)
    (regs : Registers R) (word : List Bool) (hz : regs tmp = 0) :
    Reaches M ⟨some clear, regs, word⟩
      ⟨some done, Function.update regs dst (regs src), word⟩ := by
  have hclear := clear_correct M clear drain dst hc regs word
  let rs₁ := Function.update regs dst 0
  have h₁ := drain2_correct M drain addDst addTmp restore src dst tmp hsd hst hdt
    hd ha hb rs₁ word
  let rs₂ := Function.update (Function.update (Function.update rs₁ src 0)
    dst (rs₁ dst + rs₁ src)) tmp (rs₁ tmp + rs₁ src)
  have h₂ := move_correct M restore restoreInc done tmp src hst.symm hr hi rs₂ word
  have he : Function.update (Function.update rs₂ tmp 0) src (rs₂ src + rs₂ tmp) =
      Function.update regs dst (regs src) := by
    ext i
    by_cases hi : i = src <;> by_cases hj : i = dst <;> by_cases hk : i = tmp <;>
      simp_all [rs₂, rs₁, Function.update_apply]
  rw [he] at h₂
  exact hclear.trans (h₁.trans h₂)


/-- Compare two registers, restoring them and clearing the accumulated scratch count. -/
theorem compare_correct (loop zeroA tryB save fixA fixB : Λ)
    (restoreEq addAE addBE equal restoreNe addAN addBN different : Λ)
    (a b tmp : Fin R) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (hl : M loop = .dec a zeroA tryB) (hz : M zeroA = .dec b restoreEq fixB)
    (hp : M tryB = .dec b fixA save) (hs : M save = .inc tmp loop)
    (hfA : M fixA = .inc a restoreNe) (hfB : M fixB = .inc b restoreNe)
    (he : M restoreEq = .dec tmp equal addAE) (hea : M addAE = .inc a addBE)
    (heb : M addBE = .inc b restoreEq)
    (hn : M restoreNe = .dec tmp different addAN) (hna : M addAN = .inc a addBN)
    (hnb : M addBN = .inc b restoreNe) (regs : Registers R) (word : List Bool) :
    Reaches M ⟨some loop, regs, word⟩
      ⟨some (if regs a = regs b then equal else different),
        Function.update (Function.update (Function.update regs tmp 0)
          a (regs a + regs tmp)) b (regs b + regs tmp), word⟩ := by
  suffices ∀ n (regs : Registers R), regs a = n →
      Reaches M ⟨some loop, regs, word⟩
        ⟨some (if regs a = regs b then equal else different),
          Function.update (Function.update (Function.update regs tmp 0)
            a (regs a + regs tmp)) b (regs b + regs tmp), word⟩ from
    this (regs a) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs ha
    have h₀ := dec_zero_reaches M loop zeroA tryB a hl regs word ha
    by_cases hb : regs b = 0
    · have h₁ := dec_zero_reaches M zeroA restoreEq fixB b hz regs word hb
      have h₂ := drain2_correct M restoreEq addAE addBE equal tmp a b hat.symm hbt.symm
        hab he hea heb regs word
      simpa [Reaches, StateTransition.Reaches, ha, hb] using h₀.trans (h₁.trans h₂)
    · have h₁ := dec_pos_reaches M zeroA restoreEq fixB b hz regs word hb
      have h₂ := inc_reaches M fixB restoreNe b hfB (Function.update regs b (regs b - 1)) word
      have hval : regs b - 1 + 1 = regs b := by omega
      simp only [Function.update_self, hval, Function.update_idem, Function.update_eq_self] at h₂
      have h₃ := drain2_correct M restoreNe addAN addBN different tmp a b hat.symm hbt.symm
        hab hn hna hnb regs word
      simpa [Reaches, StateTransition.Reaches, ha, hb, Ne.symm hb] using
        h₀.trans (h₁.trans (h₂.trans h₃))
  | succ n ih =>
    intro regs ha
    have h₀ := dec_pos_reaches M loop zeroA tryB a hl regs word (by omega)
    simp only [ha, Nat.add_sub_cancel] at h₀
    let rs₁ := Function.update regs a n
    by_cases hb : regs b = 0
    · have hb₁ : rs₁ b = 0 := by simp [rs₁, hab.symm, hb]
      have h₁ := dec_zero_reaches M tryB fixA save b hp rs₁ word hb₁
      have h₂ := inc_reaches M fixA restoreNe a hfA rs₁ word
      have hback : Function.update rs₁ a (rs₁ a + 1) = regs := by
        simp [rs₁, ← ha]
      rw [hback] at h₂
      have h₃ := drain2_correct M restoreNe addAN addBN different tmp a b hat.symm hbt.symm
        hab hn hna hnb regs word
      simpa [Reaches, StateTransition.Reaches, ha, hb] using h₀.trans (h₁.trans (h₂.trans h₃))
    · obtain ⟨k, hk⟩ : ∃ k, regs b = k + 1 := ⟨regs b - 1, by omega⟩
      have hb₁ : rs₁ b ≠ 0 := by simp [rs₁, hab.symm, hk]
      have h₁ := dec_pos_reaches M tryB fixA save b hp rs₁ word hb₁
      have hbval : rs₁ b - 1 = k := by simp [rs₁, hab.symm, hk]
      rw [hbval] at h₁
      let rs₂ := Function.update rs₁ b k
      have h₂ := inc_reaches M save loop tmp hs rs₂ word
      let rs₃ := Function.update rs₂ tmp (regs tmp + 1)
      have htval : rs₂ tmp = regs tmp := by simp [rs₂, rs₁, hat.symm, hbt.symm]
      rw [htval] at h₂
      have h₃ := ih rs₃ (by simp [rs₃, rs₂, rs₁, hat, hab])
      have hc : (rs₃ a = rs₃ b) ↔ (regs a = regs b) := by
        simp only [rs₃, rs₂, rs₁, Function.update_of_ne hat, Function.update_of_ne hbt,
          Function.update_of_ne hab, Function.update_self]
        omega
      have hregs : Function.update (Function.update (Function.update rs₃ tmp 0)
          a (rs₃ a + rs₃ tmp)) b (rs₃ b + rs₃ tmp) =
          Function.update (Function.update (Function.update regs tmp 0)
            a (regs a + regs tmp)) b (regs b + regs tmp) := by
        ext i
        by_cases hi : i = a <;> by_cases hj : i = b <;> by_cases ht : i = tmp <;>
          simp_all [rs₃, rs₂, rs₁, Function.update_apply,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      simp only [hc, hregs] at h₃
      exact h₀.trans (h₁.trans (h₂.trans h₃))

end EffectiveTopos.Computability.TuringMachine.Compiler.Counter
