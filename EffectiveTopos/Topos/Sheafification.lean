module

public import EffectiveTopos.Topos.SheafComparison
public import EffectiveTopos.Topos.DoubleNegationTopology
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Double-negation sheafification

`∇Γ` is the sheaf reflector. Its specified unit is universal into every sheaf,
and it preserves finite limits (indeed, all limits that exist). This exhibits
the equivalence with sets as a left exact reflective inclusion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p}

noncomputable section

instance : (globalSections : RealizabilityObject.{u, max u v} p ⥤ _).IsLeftAdjoint :=
  ⟨constantObjects, ⟨globalAdjunction⟩⟩

instance : (constantObjects : Type (max u v) ⥤ RealizabilityObject.{u, max u v} p).IsRightAdjoint :=
  ⟨globalSections, ⟨globalAdjunction⟩⟩

def doubleNegationSheafification :
    RealizabilityObject.{u, max u v} p ⥤ RealizabilityObject.{u, max u v} p :=
  globalSections ⋙ constantObjects

instance : PreservesLimits (doubleNegationSheafification (p := p) :
    RealizabilityObject.{u, max u v} p ⥤ _) := by
  dsimp [doubleNegationSheafification]
  infer_instance

theorem sheafification_unit_universal (hY : DoubleNegationSheaf Y) :
    Function.Bijective (fun f : doubleNegationSheafification.obj X ⟶ Y => globalUnit X ≫ f) := by
  have : IsIso (globalUnit Y) := sheaf_unit_isIso hY
  constructor
  · intro f g he
    change globalUnit X ≫ f = globalUnit X ≫ g at he
    apply separated_iff_globalPointsSeparate.mp hY.separated f g
    intro a
    obtain ⟨b, hb⟩ := (globalUnit_points_bijective X).surjective a
    change (globalOne p ⟶ X) at b
    change b ≫ globalUnit X = a at hb
    rw [← hb, Category.assoc, Category.assoc, he]
  · intro f
    refine ⟨constantObjects.map (globalSections.map f) ≫ inv (globalUnit Y), ?_⟩
    change globalUnit X ≫ (constantObjects.map (globalSections.map f) ≫
      inv (globalUnit Y)) = f
    rw [← Category.assoc, ← globalUnit_natural, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]

def sheafReflector : RealizabilityObject.{u, max u v} p ⥤ DoubleNegationSheaves p :=
  ObjectProperty.lift (DoubleNegationSheaf : ObjectProperty _) doubleNegationSheafification
    (fun X => constantObject_sheaf (globalSections.obj X))

instance : PreservesLimits (sheafReflector : RealizabilityObject.{u, max u v} p ⥤ _) := by
  let I : DoubleNegationSheaves p ⥤ RealizabilityObject.{u, max u v} p :=
    ObjectProperty.ι DoubleNegationSheaf
  have : PreservesLimits (sheafReflector ⋙ I) :=
    inferInstanceAs (PreservesLimits (doubleNegationSheafification (p := p)))
  exact preservesLimits_of_reflects_of_preserves sheafReflector I

def sheafReflectionHomEquiv (X : RealizabilityObject.{u, max u v} p)
    (Y : DoubleNegationSheaves p) : (sheafReflector.obj X ⟶ Y) ≃ (X ⟶ Y.obj) :=
  ((Functor.FullyFaithful.ofFullyFaithful
    (ObjectProperty.ι (DoubleNegationSheaf : ObjectProperty _))).homEquiv).trans
      (Equiv.ofBijective (fun f : doubleNegationSheafification.obj X ⟶ Y.obj =>
        globalUnit X ≫ f) (sheafification_unit_universal Y.property))

theorem sheafReflectionHomEquiv_left {X' X : RealizabilityObject.{u, max u v} p}
    {Y : DoubleNegationSheaves p} (f : X' ⟶ X) (g : sheafReflector.obj X ⟶ Y) :
    sheafReflectionHomEquiv X' Y (sheafReflector.map f ≫ g) =
      f ≫ sheafReflectionHomEquiv X Y g := by
  change globalUnit X' ≫ constantObjects.map (globalSections.map f) ≫ g.hom =
    f ≫ globalUnit X ≫ g.hom
  rw [← Category.assoc, ← globalUnit_natural, Category.assoc]

def sheafReflectionAdjunction :
    (sheafReflector : RealizabilityObject.{u, max u v} p ⥤ _) ⊣
      ObjectProperty.ι (DoubleNegationSheaf : ObjectProperty _) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := sheafReflectionHomEquiv
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply (sheafReflectionHomEquiv X' Y).injective
      calc
        _ = f ≫ g := (sheafReflectionHomEquiv X' Y).apply_symm_apply _
        _ = f ≫ sheafReflectionHomEquiv X Y ((sheafReflectionHomEquiv X Y).symm g) :=
          congrArg (fun k => f ≫ k) ((sheafReflectionHomEquiv X Y).apply_symm_apply g).symm
        _ = _ := (sheafReflectionHomEquiv_left f _).symm
    homEquiv_naturality_right := by
      intro X Y Y' f g
      change globalUnit X ≫ (f.hom ≫ g.hom) = (globalUnit X ≫ f.hom) ≫ g.hom
      exact (Category.assoc _ _ _).symm }

end

end EffectiveTopos.RealizabilityObject
