module

public import EffectiveTopos.Topos.CartesianClosed
public import EffectiveTopos.Topos.Classifier
public import EffectiveTopos.Topos.NaturalNumbers
public import EffectiveTopos.Topos.NumericalMeaning
public import EffectiveTopos.Topos.ComparisonNumbers
public import EffectiveTopos.Topos.Logic
public import EffectiveTopos.Topos.Principles
public import EffectiveTopos.Topos.GlobalGeometry
public import EffectiveTopos.Topos.Partiality

/-!
# The effective topos

The exact completion has finite limits, exponentials with their adjunctions,
and a subobject classifier. Its numerical object has the full natural
numbers object universal property in the native computation model.
Binary-stream observation and native halting present the Rosolini dominance.
Its lifting monad classifies partial maps with semidecidable domains.
-/

@[expose] public section

universe u v w w'

namespace EffectiveTopos

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- The usual elementary topos conditions, using mathlib's categorical interfaces. -/
class ElementaryTopos (C : Type w) [Category.{w'} C] [CartesianMonoidalCategory C] : Prop
    extends HasFiniteLimits C, HasSubobjectClassifier C where
  exponentiable (X : C) : (tensorLeft X).IsLeftAdjoint

instance {A : Type u} (p : PartialCombinatoryAlgebra A) :
    ElementaryTopos (RealizabilityObject.{u, max u v} p) where
  exponentiable := RealizabilityObject.tensorLeft_isLeftAdjoint

/-- The effective topos built from the original finite-table Turing machines. -/
abbrev NativeEffectiveTopos := NativeExactCompletion.{v}

/-- The realizability topos for the reference partial-recursive numbering. -/
abbrev ReferenceRealizabilityTopos := ReferenceExactCompletion.{v}

/-- The numerical natural numbers object of the native effective topos. -/
noncomputable def effectiveNaturalNumbers : NaturalNumbersObject NativeEffectiveTopos.{v} :=
  RealizabilityObject.naturalNumbersObject

/-- The same numerical NNO in the reference numbering, transported by the equivalence. -/
noncomputable def referenceEffectiveNaturalNumbers :
    NaturalNumbersObject ReferenceRealizabilityTopos.{v} :=
  RealizabilityObject.referenceNaturalNumbersObject

end EffectiveTopos
