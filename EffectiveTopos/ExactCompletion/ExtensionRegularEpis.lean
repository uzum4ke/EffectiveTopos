module

public import EffectiveTopos.ExactCompletion.Extension

/-!
# The extension preserves regular epimorphisms
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

theorem regularEpi_of_comp_right {D : Type w} [Category.{w'} D] [Regular D]
    {X Y Z : D} (a : X ⟶ Y) (b : Y ⟶ Z) [IsRegularEpi (a ≫ b)] : IsRegularEpi b := by
  have : ExtremalEpi b := ExtremalEpi.mk_of_hasEqualizers b (by
    intro T f m h hm
    exact ExtremalEpi.isIso (a ≫ b) (a ≫ f) m (by rw [Category.assoc, h]))
  infer_instance

namespace RealizabilityObject

open Computability Realizability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

theorem extensionArrow_regularEpi {X : RealizabilityObject.{u, v} p}
    {B : Assembly.{u, v} p} (m : Assembly.quotientObject B ⟶ X) [IsRegularEpi m] :
    IsRegularEpi (extensionArrow F m) := by
  let V := assemblyPullback m (assemblyPresentation X).quotient
  have he : F.map V.left ≫ extensionArrow F m = F.map V.right ≫ extensionπ F X :=
    extensionArrow_fac F m
  have : IsRegularEpi (F.map V.left ≫ extensionArrow F m) := by
    rw [he]
    exact inferInstanceAs (IsRegularEpi
      (F.map (assemblyPullback m (assemblyPresentation X).quotient).right ≫ extensionπ F X))
  exact regularEpi_of_comp_right (F.map V.left) (extensionArrow F m)

instance {X Y : RealizabilityObject.{u, v} p} (f : X ⟶ Y) [IsRegularEpi f] :
    IsRegularEpi ((extension F).map f) := by
  have : IsRegularEpi (extensionπ F X ≫ extensionMap F f) := by
    rw [extensionMap_fac]
    exact extensionArrow_regularEpi F _
  exact regularEpi_of_comp_right (extensionπ F X) (extensionMap F f)

end

end RealizabilityObject

end EffectiveTopos
