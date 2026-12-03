module

public import Mathlib.Data.Part

/-!
# Partial combinatory algebras with explicit combinator witnesses

Application is strict: applying partial values requires both to be defined.
The S law is equality of partial values, not merely agreement when both sides
are defined. Separate fields record totality of the initial K and S stages.
-/

@[expose] public section

namespace EffectiveTopos.Computability

/-- A partial combinatory algebra, with chosen K and S elements. -/
structure PartialCombinatoryAlgebra (A : Type*) where
  app : A → A → Part A
  k : A
  s : A
  k_total : ∀ a, (app k a).Dom
  s_total₁ : ∀ a, (app s a).Dom
  s_total₂ : ∀ a b, ((app s a).bind fun sa => app sa b).Dom
  k_rule : ∀ a b, (app k a).bind (fun ka => app ka b) = Part.some a
  s_rule : ∀ a b c,
    ((app s a).bind fun sa => app sa b).bind (fun sab => app sab c) =
      (app a c).bind (fun ac => (app b c).bind fun bc => app ac bc)

namespace PartialCombinatoryAlgebra

/-- Strict extension of application to partial elements. -/
def applyPart {A : Type*} (p : PartialCombinatoryAlgebra A) (a b : Part A) : Part A :=
  a.bind fun a => b.bind (p.app a)

@[simp]
theorem applyPart_some {A : Type*} (p : PartialCombinatoryAlgebra A) (a b : A) :
    p.applyPart (Part.some a) (Part.some b) = p.app a b := by
  simp [applyPart]

end PartialCombinatoryAlgebra

end EffectiveTopos.Computability
