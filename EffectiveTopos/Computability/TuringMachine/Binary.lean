module

public import EffectiveTopos.Computability.TuringMachine.RawMachine

/-!
# Primitive recursiveness of the binary input convention

The proof uses a bounded iteration that successively divides by two and
collects low bits. Its budget is the input number, a deliberately loose bound
that is enough to establish primitive recursiveness without a complexity claim.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

/-- One iteration in the construction of a binary word. -/
def collectBit (s : ℕ × List Bool) : ℕ × List Bool :=
  if s.1 = 0 then s else (s.1.div2, s.2 ++ [s.1.bodd])

def collectBits : ℕ → (ℕ × List Bool) → ℕ × List Bool
  | 0, s => s
  | fuel + 1, s => collectBits fuel (collectBit s)

theorem collectBits_eq_iterate (fuel : ℕ) (s : ℕ × List Bool) :
    collectBits fuel s = collectBit^[fuel] s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih => simpa [collectBits, Function.iterate_succ_apply] using ih (collectBit s)

theorem bits_cons_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n.bits = n.bodd :: n.div2.bits := by
  have h : n.div2 = 0 → n.bodd = true := by
    intro hd
    cases hb : n.bodd with
    | false =>
      exfalso
      apply hn
      simpa [hd, hb, Nat.bit_val] using (Nat.bit_bodd_div2 n).symm
    | true => rfl
  calc
    n.bits = (Nat.bit n.bodd n.div2).bits := congrArg Nat.bits (Nat.bit_bodd_div2 n).symm
    _ = _ := Nat.bits_append_bit _ _ h

/-- At most `n` divisions by two suffice to collect the bits of `n`. -/
theorem collectBits_spec {fuel n : ℕ} (hn : n ≤ fuel) (acc : List Bool) :
    collectBits fuel (n, acc) = (0, acc ++ n.bits) := by
  induction fuel generalizing n acc with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [collectBits]
  | succ fuel ih =>
    by_cases hz : n = 0
    · subst n
      simpa [collectBits, collectBit] using ih (Nat.zero_le fuel) acc
    · have hd : n.div2 ≤ fuel := by
        have := Nat.binaryRec_decreasing hz
        omega
      simpa [collectBits, collectBit, hz, bits_cons_of_ne_zero hz, List.append_assoc]
        using ih hd (acc ++ [n.bodd])

theorem collectBit_primrec : Primrec collectBit :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    ((Primrec.nat_div2.comp Primrec.fst).pair
      (Primrec.list_append.comp Primrec.snd
        (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) (Primrec.const []))))

/-- Binary expansion is primitive recursive under mathlib's numerical encodings. -/
theorem bits_primrec : Primrec Nat.bits := by
  have h : Primrec fun n : ℕ => (collectBit^[n] (n, [])).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
      (collectBit_primrec.comp Primrec.snd).to₂)
  refine h.of_eq fun n => ?_
  rw [← collectBits_eq_iterate, collectBits_spec le_rfl]
  simp

theorem encodeNat_primrec : Primrec encodeNat := by
  exact Primrec.list_map bits_primrec ((bool_primrec Symbol.ofBool).comp Primrec.snd).to₂

end EffectiveTopos.Computability.TuringMachine
