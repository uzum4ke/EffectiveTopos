module

public import EffectiveTopos.Topos.Currying
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Cartesian closed structure

The explicit function presentations represent maps out of products. Their
hom-set equivalences are natural, yielding actual right adjoints to tensoring.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable instance : CartesianMonoidalCategory (RealizabilityObject.{u, v} p) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, terminalIsTerminal⟩ (fun X Y => ⟨_, productIsLimit X Y⟩)

noncomputable instance : BraidedCategory (RealizabilityObject.{u, v} p) :=
  BraidedCategory.ofCartesianMonoidalCategory

end EffectiveTopos.RealizabilityObject

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory RealizabilityObject

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : Assembly.{u, max u v} p}

theorem uncurry_naturality (R : InternalEquivalence X) (S : InternalEquivalence Y)
    {Z Z' : RealizabilityObject.{u, max u v} p} (f : Z' ⟶ Z)
    (m : Z ⟶ R.functionObject S) :
    (tensorRight R.quotient).map f ≫ R.uncurry S m = R.uncurry S (f ≫ m) := by
  have h₁ : (tensorRight R.quotient).map f ≫ productFst Z R.quotient =
      productFst Z' R.quotient ≫ f := CartesianMonoidalCategory.whiskerRight_fst f _
  have h₂ : (tensorRight R.quotient).map f ≫ productSnd Z R.quotient =
      productSnd Z' R.quotient := CartesianMonoidalCategory.whiskerRight_snd f _
  rw [uncurry, ← Category.assoc, pairLift_precomp]
  simp only [← Category.assoc, h₁, h₂]
  simp only [uncurry, Category.assoc]

noncomputable def targetHomEquiv (R : InternalEquivalence X) [IsPartitioned X]
    (Z Y : RealizabilityObject.{u, max u v} p) :
    ((tensorRight R.quotient).obj Z ⟶ Y) ≃
      (Z ⟶ R.functionObject (partitionedPresentation Y).equivalence) :=
  let P := partitionedPresentation Y
  let i := presentationQuotientIso P.toAssemblyPresentation
  let e : (RealizabilityObject.product Z R.quotient ⟶ Y) ≃
      (RealizabilityObject.product Z R.quotient ⟶ P.equivalence.quotient) := {
    toFun h := h ≫ i.inv
    invFun h := h ≫ i.hom
    left_inv h := by
      change (h ≫ i.inv) ≫ i.hom = h
      rw [Category.assoc, i.inv_hom_id, Category.comp_id]
    right_inv h := by
      change (h ≫ i.hom) ≫ i.inv = h
      rw [Category.assoc, i.hom_inv_id, Category.comp_id] }
  e.trans (R.exponentialHomEquiv P.equivalence Z)

theorem targetHomEquiv_naturality (R : InternalEquivalence X) [IsPartitioned X]
    (Z' Z Y : RealizabilityObject.{u, max u v} p) (f : Z' ⟶ Z)
    (h : (tensorRight R.quotient).obj Z ⟶ Y) :
    R.targetHomEquiv Z' Y ((tensorRight R.quotient).map f ≫ h) =
      f ≫ R.targetHomEquiv Z Y h := by
  apply R.uncurry_injective (partitionedPresentation Y).equivalence
  change R.uncurry _ (R.curry _ ((_ ≫ h) ≫ _)) =
    R.uncurry _ (f ≫ R.curry _ (h ≫ _))
  rw [R.uncurry_curry, ← R.uncurry_naturality, R.uncurry_curry, Category.assoc]

theorem quotient_tensorRight_isLeftAdjoint (R : InternalEquivalence X) [IsPartitioned X] :
    (tensorRight R.quotient).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight R.targetHomEquiv R.targetHomEquiv_naturality).isLeftAdjoint

end EffectiveTopos.Assembly.InternalEquivalence

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.MonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem tensorLeft_isLeftAdjoint (X : RealizabilityObject.{u, max u v} p) :
    (tensorLeft X).IsLeftAdjoint := by
  let P := partitionedPresentation X
  let e := presentationQuotientIso P.toAssemblyPresentation
  have : (tensorRight P.equivalence.quotient).IsLeftAdjoint :=
    P.equivalence.quotient_tensorRight_isLeftAdjoint
  have : (tensorRight X).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso ((tensoringRight (RealizabilityObject.{u, max u v} p)).mapIso e)
  exact Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight X).symm

/-- Exponentials, with their adjunctions, in mathlib's Cartesian closed interface. -/
noncomputable instance : MonoidalClosed (RealizabilityObject.{u, max u v} p) where
  closed X := by
    have := tensorLeft_isLeftAdjoint X
    exact {
      rightAdj := (tensorLeft X).rightAdjoint
      adj := Adjunction.ofIsLeftAdjoint (tensorLeft X) }

end EffectiveTopos.RealizabilityObject
