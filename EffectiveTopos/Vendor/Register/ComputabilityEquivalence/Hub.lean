module

/-
Adapted from alexeyev/markov-normal-algorithms-lean, commit
46d619c05137df97f1f249c68753e7c14181f06d. Original source: ComputabilityEquivalence/Hub.lean.
The retained Beer-Ware license is in EffectiveTopos/Vendor/Register/LICENSE.
Adaptations: module declarations, import paths and Lean 4.37 compatibility.
-/

public import Mathlib.Computability.PartrecCode

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.show false
set_option backward.isDefEq.respectTransparency false

@[expose] public section


/-!
# The common semantic hub

The equivalence development uses `Nat.Partrec` as the common extensional
notion of partial computability. A concrete model becomes a `PartrecSpoke`
only after both implications to and from `Nat.Partrec` have actually been proved.
-/

namespace ComputabilityEquivalence

abbrev NatPFun := ℕ →. ℕ

/-- A Mathlib code computes a partial function extensionally. -/
def PartrecCodeComputes (c : Nat.Partrec.Code) (f : NatPFun) : Prop :=
  c.eval = f

/-- Mathlib's universal-code theorem, exposed under the vocabulary of this project. -/
theorem partrec_iff_codeComputes {f : NatPFun} :
    Nat.Partrec f ↔ ∃ c : Nat.Partrec.Code, PartrecCodeComputes c f := by
  simpa [PartrecCodeComputes] using (Nat.Partrec.Code.exists_code (f := f))

/-- A completed spoke in the Church--Turing equivalence graph. -/
structure PartrecSpoke (Computes : NatPFun → Prop) : Prop where
  iff_partrec : ∀ {f : NatPFun}, Computes f ↔ Nat.Partrec f

namespace PartrecSpoke

/-- Any two completed spokes compute exactly the same partial functions. -/
theorem equivalent
    {A B : NatPFun → Prop}
    (hA : PartrecSpoke A)
    (hB : PartrecSpoke B)
    {f : NatPFun} : A f ↔ B f :=
  hA.iff_partrec.trans hB.iff_partrec.symm

/-- Equivalence of completed spokes is symmetric. -/
theorem equivalent_symm
    {A B : NatPFun → Prop}
    (hA : PartrecSpoke A)
    (hB : PartrecSpoke B)
    {f : NatPFun} : B f ↔ A f :=
  equivalent hB hA

end PartrecSpoke
end ComputabilityEquivalence

