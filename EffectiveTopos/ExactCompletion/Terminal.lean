module

public import EffectiveTopos.ExactCompletion.Functions
public import EffectiveTopos.ExactCompletion.Embedding
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# The terminal quotient presentation
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

abbrev terminalObject (p : PartialCombinatoryAlgebra A) : RealizabilityObject.{u, v} p :=
  Assembly.quotientObject (Assembly.unit p)

theorem terminal_respects (X : RealizabilityObject.{u, v} p) :
    X.equality ≤ (terminalObject p).equality.reindex
      (fun _ => PUnit.unit) (fun _ => PUnit.unit) := by
  induction X.equality using Quotient.inductionOn
  exact Entails.of_imp (fun _ _ _ => ⟨rfl, trivial⟩)

def toTerminal (X : RealizabilityObject.{u, v} p) : X ⟶ terminalObject p :=
  Hom.ofFunction (fun _ => PUnit.unit) (terminal_respects X)

theorem terminal_unique (X : RealizabilityObject.{u, v} p) (f : X ⟶ terminalObject p) :
    f = toTerminal X := by
  apply Hom.eq_of_le
  let c : X → terminalObject p := fun _ => PUnit.unit
  have ht : f.relation ≤ Realizability.Relation.graph c := by
    induction f.relation using Quotient.inductionOn
    exact Entails.of_imp (fun _ _ _ => @Subsingleton.elim PUnit _ _ _)
  have hle := Realizability.Relation.comp_mono (le_refl X.equality) ht
  rw [f.left] at hle
  exact hle.trans (function_lower c (terminal_respects X))

def terminalIsTerminal : IsTerminal (terminalObject.{u, v} p) :=
  IsTerminal.ofUniqueHom toTerminal terminal_unique

instance : HasTerminal (RealizabilityObject.{u, v} p) := terminalIsTerminal.hasTerminal

end EffectiveTopos.RealizabilityObject
