module

public import EffectiveTopos.Assemblies

/-!
# Assembly integration checks

These examples exercise the native compiler as a source of trackers and use
mathlib's finite-limit and regular-epi interfaces on the constructed category.
-/

@[expose] public section

noncomputable section

namespace EffectiveTopos.Assembly.Examples

open CategoryTheory CategoryTheory.Limits Computability

local notation "N" => numerals TuringMachine.nativeAlgebra

/-- Successor is tracked by a finite-table machine, through the verified compiler. -/
def successor : N ⟶ N := nativeNumeralMap Nat.succ Computable.succ

example : Mono successor := mono_of_injective _ Nat.succ_injective

-- Categorical composition still gives a uniformly tracked function.
example (n : ℕ) : (successor ≫ successor) n = n + 2 := rfl

-- The image factorization is genuinely available to the mathlib image API.
example : IsImage (imageFactorisation successor).toMonoFactorisation :=
  (imageFactorisation successor).toMonoIsImage

-- Pulling back its regular-epi image projection stays a regular epimorphism.
example {X : NativeAssembly} (g : X ⟶ image successor) :
    IsRegularEpi (pullback.snd (toImage successor) g) := inferInstance

-- Finite limits include equalizers even though only terminal objects and pullbacks
-- are needed to generate the general finite-limit instance.
example : HasEqualizer successor (𝟙 N) := inferInstance

-- Carriers may be empty: nonempty realizer fibers impose no nonemptiness on the set.
def emptyAssembly : NativeAssembly where
  Carrier := Empty
  realizes := fun _ _ => False
  inhabited := fun x => nomatch x

-- At a larger carrier universe the same regularity interface remains available.
example : Regular NativeAssembly.{1} := inferInstance
example : Regular ReferenceAssembly.{1} := inferInstance

end EffectiveTopos.Assembly.Examples
