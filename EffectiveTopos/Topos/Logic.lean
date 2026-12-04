module

public import EffectiveTopos.Realizability.QuantifierLaws
public import EffectiveTopos.Topos.QuotientLogic

/-!
# Internal logic of the realizability topos

An internal predicate in context `X` is a subobject of `X`. Logical operations
use its Heyting algebra; quantifiers are adjoints to categorical substitution.
`Valid` is the external assertion that the internal predicate is the whole
context. Lean's ambient classical propositions are not used as an internal
Boolean algebra. Power objects supply higher-order predicate parameters.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.InternalLogic

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p}

noncomputable section

abbrev Predicate (X : RealizabilityObject.{u, max u v} p) := Subobject X

def Valid (P : Predicate X) : Prop := ⊤ ≤ P

def substitute (f : X ⟶ Y) : Predicate Y →o Predicate X := RealizabilityObject.substitute f

def existsAlong (f : X ⟶ Y) : Predicate X →o Predicate Y where
  toFun := (Subobject.«exists» f).obj
  monotone' _ _ h := leOfHom ((Subobject.«exists» f).map (homOfLE h))

def allAlong (f : X ⟶ Y) : Predicate X →o Predicate Y := RealizabilityObject.forallSubobject f

theorem exists_adj (f : X ⟶ Y) : GaloisConnection (existsAlong f) (substitute f) :=
  RealizabilityObject.exists_pullback_adj f

theorem all_adj (f : X ⟶ Y) : GaloisConnection (substitute f) (allAlong f) :=
  RealizabilityObject.pullback_forall_adj f

theorem valid_iff (P : Predicate X) : Valid P ↔ P = ⊤ := top_le_iff

end

end EffectiveTopos.InternalLogic
