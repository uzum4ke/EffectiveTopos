module

public import EffectiveTopos.Topos.GlobalSections
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Global sections are left adjoint to constant objects

The fully faithful right adjoint embeds sets. The unit is the map sending an
object to the constant object on its global sections. Its action on global
sections is bijective, even when the unit itself is not monic.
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

def globalAdjunction :
    (globalSections : RealizabilityObject.{u, max u v} p ⥤ _) ⊣ constantObjects :=
  Adjunction.mkOfHomEquiv {
    homEquiv := globalHomEquiv
    homEquiv_naturality_left_symm := by
      intro X' X S f g
      apply TypeCat.homEquiv.injective
      funext a
      exact congrArg constantValue (Category.assoc a f g).symm
    homEquiv_naturality_right := by
      intro X S T f g
      apply hom_ext_toConstant
      intro a
      change constantValue (a ≫ extendGlobal (fun x => g (f x))) =
        constantValue (a ≫ (extendGlobal f ≫ constantObjects.map g))
      rw [← Category.assoc, constantValue_natural, extendGlobal_point, extendGlobal_point] }

def globalUnit (X : RealizabilityObject.{u, max u v} p) :
    X ⟶ constantObjects.obj (globalSections.obj X) := extendGlobal id

theorem globalAdjunction_unit (X : RealizabilityObject.{u, max u v} p) :
    globalAdjunction.unit.app X = globalUnit X := rfl

@[simp] theorem globalUnit_point (a : globalOne p ⟶ X) :
    constantValue (a ≫ globalUnit X) = a := extendGlobal_point id a

theorem globalUnit_natural (f : X ⟶ Y) :
    f ≫ globalUnit Y = globalUnit X ≫ constantObjects.map (globalSections.map f) := by
  apply hom_ext_toConstant
  intro a
  simp only [← Category.assoc, globalUnit_point, constantValue_natural, globalSections_map]

theorem globalUnit_points_bijective (X : RealizabilityObject.{u, max u v} p) :
    Function.Bijective (globalSections.map (globalUnit X)) := by
  constructor
  · intro a b h
    exact (globalUnit_point a).symm.trans ((congrArg constantValue h).trans (globalUnit_point b))
  · intro b
    refine ⟨constantValue b, ?_⟩
    apply (Assembly.embeddedElementEquiv (Assembly.constant p (globalSections.obj X))).injective
    exact globalUnit_point (constantValue b)

def globalCounitIso (S : Type (max u v)) :
    (globalSections.{u, v} (p := p)).obj ((constantObjects.{u, v} (p := p)).obj S) ≅ S :=
  (Assembly.embeddedElementEquiv (Assembly.constant p S)).toIso

theorem globalAdjunction_counit (S : Type (max u v)) :
    (globalAdjunction.{u, v} (p := p)).counit.app S = (globalCounitIso S).hom := by
  apply TypeCat.homEquiv.injective
  funext a
  exact congrArg constantValue (Category.comp_id a)

end

end EffectiveTopos.RealizabilityObject
