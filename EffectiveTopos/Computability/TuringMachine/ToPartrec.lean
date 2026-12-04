module

public import EffectiveTopos.Computability.TuringMachine.Binary
public import EffectiveTopos.Computability.Kleene.Numbering

/-!
# Finite-table Turing computations are partial recursive

This is the forward, machine-to-reference direction of the computation-model
comparison. The proof preserves the machine model's binary input and first-blank
output conventions, and uses an equality of partial evaluations rather than a
one-sided implication about terminating runs.

`exists_reference_index` is a proved existence statement for each fixed machine.
The joint interpreter and a uniform computable translation existence theorem
are proved in `Description.lean`. The literal reference interpreter is in
`ReferenceCode.lean`; `Compiler/Complete.lean` proves the reverse comparison.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

def digitWeight : Symbol → ℕ
  | .blank => 0
  | _ => 2

def digitValue : Symbol → ℕ
  | .one => 1
  | _ => 0

/-- The first-blank output decoder is primitive recursive. -/
theorem decodeSymbols_primrec : Primrec decodeSymbols := by
  have hs : Primrec fun x : List Symbol × (Symbol × ℕ) =>
      digitWeight x.2.1 * x.2.2 + digitValue x.2.1 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        ((Symbol.primrec digitWeight).comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      ((Symbol.primrec digitValue).comp (Primrec.fst.comp Primrec.snd))
  have h : Primrec fun xs : List Symbol =>
      xs.foldr (fun a n => digitWeight a * n + digitValue a) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) hs.to₂
  refine h.of_eq fun xs => ?_
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldr_cons, ih]
    cases a <;> simp [decodeSymbols, digitWeight, digitValue]

theorem rawOutput_primrec : Primrec rawOutput :=
  decodeSymbols_primrec.comp
    (Primrec.list_cons.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

/-- Initial finite tape representatives are generated primitive recursively from the input. -/
theorem rawInit_primrec (p : Program) : Primrec (rawInit p) :=
  (Primrec.const (0 : p.State)).pair
    ((Primrec.list_headI.comp encodeNat_primrec).pair
      ((Primrec.const []).pair (Primrec.list_tail.comp encodeNat_primrec)))

/-- Every machine in the chosen finite-table model computes a partial-recursive function. -/
theorem eval_partrec (p : Program) : Partrec p.eval := by
  have h := Partrec.map ((rawEval_partrec p).comp (rawInit_primrec p).to_comp)
    (rawOutput_primrec.comp (Primrec.snd.comp Primrec.snd)).to_comp.to₂
  exact h.of_eq fun n => (eval_eq_rawEval p n).symm

/-- The standard partial-recursive numbering represents every chosen finite-table machine. -/
theorem exists_reference_index (p : Program) : ∃ e, Kleene.app e = p.eval :=
  Kleene.exists_index (Partrec.nat_iff.mp (eval_partrec p))

end EffectiveTopos.Computability.TuringMachine
