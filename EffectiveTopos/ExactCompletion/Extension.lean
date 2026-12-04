module

public import EffectiveTopos.ExactCompletion.ExtensionArrows

/-!
# Extension of a regular functor into an exact category
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

def extensionMap {X Y : RealizabilityObject.{u, v} p} (f : X ⟶ Y) :
    extensionObj F X ⟶ extensionObj F Y :=
  (interpretedPresentation F X).isCoequalizer.desc
    (Cofork.ofπ (extensionArrow F ((assemblyPresentation X).quotient ≫ f)) (by
      rw [extensionArrow_naturality, extensionArrow_naturality]
      exact congrArg (extensionArrow F) (by
        rw [← Category.assoc, ← Category.assoc, (assemblyPresentation X).kernelPair.w])))

theorem extensionMap_fac {X Y : RealizabilityObject.{u, v} p} (f : X ⟶ Y) :
    extensionπ F X ≫ extensionMap F f =
      extensionArrow F ((assemblyPresentation X).quotient ≫ f) :=
  Cofork.IsColimit.π_desc (interpretedPresentation F X).isCoequalizer

theorem extensionMap_fac_any {X Y : RealizabilityObject.{u, v} p}
    {B : Assembly.{u, v} p} (m : Assembly.quotientObject B ⟶ X) (f : X ⟶ Y) :
    extensionArrow F m ≫ extensionMap F f = extensionArrow F (m ≫ f) := by
  let V := assemblyPullback m (assemblyPresentation X).quotient
  apply (cancel_epi (F.map V.left)).mp
  calc
    _ = F.map V.right ≫ extensionπ F X ≫ extensionMap F f := by
      rw [← Category.assoc, extensionArrow_fac, Category.assoc]
    _ = F.map V.right ≫ extensionArrow F ((assemblyPresentation X).quotient ≫ f) := by
      rw [extensionMap_fac]
    _ = extensionArrow F ((Assembly.quotientMap V.right ≫
        (assemblyPresentation X).quotient) ≫ f) := by
      rw [extensionArrow_naturality, Category.assoc]
    _ = extensionArrow F ((Assembly.quotientMap V.left ≫ m) ≫ f) := by
      rw [V.isPullback.w]
    _ = _ := by rw [Category.assoc, ← extensionArrow_naturality]

/-- Interpret each presentation by its effective quotient in the target category. -/
def extension : RealizabilityObject.{u, v} p ⥤ D where
  obj := extensionObj F
  map := extensionMap F
  map_id X := by
    apply (cancel_epi (extensionπ F X)).mp
    rw [extensionMap_fac, Category.comp_id, extensionArrow_quotient, Category.comp_id]
  map_comp {X Y Z} f g := by
    apply (cancel_epi (extensionπ F X)).mp
    calc
      _ = extensionArrow F ((assemblyPresentation X).quotient ≫ (f ≫ g)) :=
        extensionMap_fac F _
      _ = extensionArrow F ((assemblyPresentation X).quotient ≫ f) ≫ extensionMap F g := by
        rw [extensionMap_fac_any, Category.assoc]
      _ = _ := by rw [← extensionMap_fac, Category.assoc]

end

end EffectiveTopos.RealizabilityObject
