module

public import EffectiveTopos.Computability.Kleene.Reify
meta import EffectiveTopos.Computability.Kleene.Reify
import all EffectiveTopos.Computability.Kleene.Numbering
import all Init.Core
import all Mathlib.Computability.PartrecCode
import all Mathlib.Computability.Partrec
import all Mathlib.Computability.Primrec.Basic
import all Mathlib.Computability.Primrec.List

/-!
# A literal reference universal evaluator

A closed computability derivation is elaborated into program syntax together
with its kernel-checked partial-evaluation certificate. The program itself is
ordinary executable `Code` data, rather than a witness selected by choice.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 32

namespace EffectiveTopos.Computability.Kleene

open Nat.Partrec

theorem evaluator_partrec : Nat.Partrec
    (fun n : ℕ => app n.unpair.1 n.unpair.2) :=
  Partrec.nat_iff.mp (app_partrec.comp
    (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))

set_option maxHeartbeats 10000000 in
-- Reification checks tens of thousands of components of the closed basis derivation.
def appImplementation : {c : Code // c.eval = fun n => app n.unpair.1 n.unpair.2} :=
  code_witness% evaluator_partrec

def appCode : Code := appImplementation.val

@[simp]
theorem appCode_eval (e n : ℕ) : appCode.eval (Nat.pair e n) = app e n := by
  simpa only [appCode, Nat.unpair_pair] using congrFun appImplementation.property (Nat.pair e n)

end EffectiveTopos.Computability.Kleene
