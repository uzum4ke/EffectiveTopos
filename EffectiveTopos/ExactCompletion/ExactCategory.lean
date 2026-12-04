module

public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Exact categories and regular functors

Mathlib supplies regular categories and effective equivalence relations.
This module bundles the usual Barr exactness condition and the usual
finite-limit and regular-epimorphism preservation condition on functors.
-/

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

class ExactCategory (C : Type u₁) [Category.{v₁} C] extends Regular C where
  effective {R X : C} {a b : R ⟶ X} :
    CategoryTheory.EquivalenceRelation a b → Nonempty (EffectiveEquivalenceRelation a b)

noncomputable def ExactCategory.quotient {C : Type u₁} [Category.{v₁} C] [ExactCategory C]
    {R X : C} {a b : R ⟶ X} (e : CategoryTheory.EquivalenceRelation a b) :
    EffectiveEquivalenceRelation a b := Classical.choice (ExactCategory.effective e)

class IsRegularFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) : Prop extends PreservesFiniteLimits F where
  map_regularEpi {X Y : C} (f : X ⟶ Y) [IsRegularEpi f] : IsRegularEpi (F.map f)

attribute [instance] IsRegularFunctor.map_regularEpi

instance {C : Type u₁} [Category.{v₁} C] : IsRegularFunctor (𝟭 C) where
  map_regularEpi f := by intro hf; change IsRegularEpi f; infer_instance

instance {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E)
    [IsRegularFunctor F] [IsRegularFunctor G] : IsRegularFunctor (F ⋙ G) where
  map_regularEpi f := by intro hf; change IsRegularEpi (G.map (F.map f)); infer_instance

end EffectiveTopos
