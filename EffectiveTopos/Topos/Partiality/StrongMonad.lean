module

public import EffectiveTopos.Topos.Partiality.Strength

/-!
# The strong lifting monad

Tensorial strength and its four coherence diagrams, on the actual monad.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Partiality

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

noncomputable section

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {S : Subobject (truthValues.{u, v} p)} (dom : IsDominance truthRepresentation S)

theorem strength_associator (X Y Z : RealizabilityObject.{u, max u v} p) :
    liftStrength dom (X ⊗ Y) Z ≫ (liftingFunctor dom).map (α_ X Y Z).hom =
      (α_ X Y (Lift S Z)).hom ≫ X ◁ liftStrength dom Y Z ≫ liftStrength dom X (Y ⊗ Z) := by
  let a := fst (X ⊗ Y) (Lift S Z) ≫ fst X Y
  let b := fst (X ⊗ Y) (Lift S Z) ≫ snd X Y
  let g := snd (X ⊗ Y) (Lift S Z)
  have ab : lift a b = fst (X ⊗ Y) (Lift S Z) := by ext <;> simp [a,b]
  have bg : (α_ X Y (Lift S Z)).hom ≫ snd _ _ = lift b g := by
    ext <;> simp [b,g]
  have step : lift a (pairWith dom b g) =
      (α_ X Y (Lift S Z)).hom ≫ (X ◁ liftStrength dom Y Z) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [a]
    · simp only [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc _ (snd _ _), bg]
      rfl
  have h := pairWith_assoc dom a b g
  change pairWith dom (lift a b) g ≫ _ = lift a (pairWith dom b g) ≫ _ at h
  rw [step, ab] at h
  simpa only [pairWith, g, lift_fst_snd, Category.id_comp, Category.assoc] using h

theorem strength_multiplication (X Y : RealizabilityObject.{u, max u v} p) :
    X ◁ (liftingMonad dom).μ.app Y ≫ liftStrength dom X Y =
      liftStrength dom X (Lift S Y) ≫ (liftingFunctor dom).map (liftStrength dom X Y) ≫
        (liftingMonad dom).μ.app (X ⊗ Y) := by
  let a := fst X (Lift S (Lift S Y))
  let g := snd X (Lift S (Lift S Y))
  have lhs : lift a (g ≫ liftBind dom (𝟙 (Lift S Y))) = X ◁ (liftingMonad dom).μ.app Y := by
    change lift a (g ≫ liftBind dom (𝟙 (Lift S Y))) = X ◁ liftBind dom (𝟙 (Lift S Y))
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerLeft_fst]
    · rw [lift_snd, whiskerLeft_snd]
  have rhs : (liftingFunctor dom).map (liftStrength dom X Y) ≫ (liftingMonad dom).μ.app _ =
      liftBind dom (liftStrength dom X Y) := by
    change liftBind dom (_ ≫ liftUnit dom _) ≫ liftBind dom (𝟙 _) = _
    rw [bind_assoc, Category.assoc, unit_bind, Category.comp_id]
  rw [rhs]
  simpa only [pairWith, lhs, a, g, lift_fst_snd, Category.comp_id, Category.id_comp] using
    strength_bind dom a g (𝟙 (Lift S Y))

end
end EffectiveTopos.Partiality

namespace EffectiveTopos.Partiality

open CategoryTheory CategoryTheory.MonoidalCategory

/-- Tensorial strength for a monad on a cartesian monoidal category. -/
structure TensorialStrength {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (M : Monad C) where
  app (X Y : C) : X ⊗ M.obj Y ⟶ M.obj (X ⊗ Y)
  natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    app X Y ≫ M.map (f ⊗ₘ g) = (f ⊗ₘ M.map g) ≫ app X' Y'
  unitor (Y : C) : app (𝟙_ C) Y ≫ M.map (λ_ Y).hom = (λ_ (M.obj Y)).hom
  associator (X Y Z : C) : app (X ⊗ Y) Z ≫ M.map (α_ X Y Z).hom =
    (α_ X Y (M.obj Z)).hom ≫ X ◁ app Y Z ≫ app X (Y ⊗ Z)
  unit (X Y : C) : X ◁ M.η.app Y ≫ app X Y = M.η.app (X ⊗ Y)
  multiplication (X Y : C) : X ◁ M.μ.app Y ≫ app X Y =
    app X (M.obj Y) ≫ M.map (app X Y) ≫ M.μ.app (X ⊗ Y)

noncomputable section

def rosoliniStrength : TensorialStrength rosoliniLiftingMonad.{v} where
  app := liftStrength rosoliniDominance
  natural := strength_natural rosoliniDominance
  unitor := strength_unitor rosoliniDominance
  associator := strength_associator rosoliniDominance
  unit := strength_unit rosoliniDominance
  multiplication := strength_multiplication rosoliniDominance

end
end EffectiveTopos.Partiality
