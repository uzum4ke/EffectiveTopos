module

public import EffectiveTopos.Computability.TuringMachine.Description
public import EffectiveTopos.Computability.Kleene.Reify
meta import EffectiveTopos.Computability.Kleene.Reify
import all EffectiveTopos.Computability.TuringMachine.Description
import all EffectiveTopos.Computability.TuringMachine.ToPartrec
import all EffectiveTopos.Computability.TuringMachine.RawMachine
import all EffectiveTopos.Computability.TuringMachine.Binary
import all EffectiveTopos.Computability.TuringMachine.Encoding
import all Init.Core
import all Mathlib.Computability.PartrecCode
import all Mathlib.Computability.Partrec
import all Mathlib.Computability.Primrec.Basic
import all Mathlib.Computability.Primrec.List

/-!
# A literal reference interpreter for native finite tables

The closed computability derivation is compiled to ordinary program syntax
with a kernel-checked semantic certificate. Specialization then gives a
primitive-recursive compiler from native indices to reference indices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.TuringMachine

open Nat.Partrec

theorem native_app_partrec : Nat.Partrec
    (fun n : ℕ => universal n.unpair.1 n.unpair.2) :=
  Partrec.nat_iff.mp (universal_partrec.comp
    (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))

set_option maxHeartbeats 10000000 in
-- Reification checks tens of thousands of components of the closed basis derivation.
def referenceInterpreterImplementation :
    {c : Code // c.eval = fun n => universal n.unpair.1 n.unpair.2} :=
  code_witness% native_app_partrec

def referenceInterpreterCode : Code := referenceInterpreterImplementation.val

@[simp]
theorem referenceInterpreterCode_eval (e n : ℕ) :
    referenceInterpreterCode.eval (Nat.pair e n) = universal e n := by
  simpa only [referenceInterpreterCode, Nat.unpair_pair] using
    congrFun referenceInterpreterImplementation.property (Nat.pair e n)

/-- Generate a reference index from an interpreter's syntax and a native index. -/
def referenceCompiler (interpreter : Code) (e : ℕ) : ℕ :=
  Kleene.specialize (Kleene.index interpreter) e

theorem referenceCompiler_primrec : Primrec₂ referenceCompiler :=
  Kleene.specialize_primrec.comp (Primrec.encode.comp Primrec.fst) Primrec.snd

/-- The fixed compiler. The annotation suppresses eager materialization of its
large interpreter index; the program generator above is executable. -/
noncomputable def referenceIndex : ℕ → ℕ := referenceCompiler referenceInterpreterCode

theorem referenceIndex_primrec : Primrec referenceIndex :=
  referenceCompiler_primrec.comp (Primrec.const referenceInterpreterCode) Primrec.id

@[simp]
theorem referenceIndex_spec (e n : ℕ) : Kleene.app (referenceIndex e) n = universal e n := by
  simp [referenceIndex, referenceCompiler]

end EffectiveTopos.Computability.TuringMachine
