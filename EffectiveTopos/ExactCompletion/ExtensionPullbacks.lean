module

public import EffectiveTopos.ExactCompletion.ExtensionKernels

/-!
# Pullback preservation by the extension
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

theorem extension_isPullback {W X Y Z : RealizabilityObject.{u, v} p}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) :
    IsPullback ((extension F).map a) ((extension F).map b)
      ((extension F).map f) ((extension F).map g) := by
  let P := assemblyPresentation X
  let Q := assemblyPresentation Y
  let V := assemblyPullback (P.quotient ≫ f) (Q.quotient ≫ g)
  let q := h.lift (Assembly.quotientMap V.left ≫ P.quotient)
    (Assembly.quotientMap V.right ≫ Q.quotient) (by
      simpa only [Category.assoc] using V.isPullback.w)
  have hq₁ : q ≫ a = Assembly.quotientMap V.left ≫ P.quotient := h.lift_fst _ _ _
  have hq₂ : q ≫ b = Assembly.quotientMap V.right ≫ Q.quotient := h.lift_snd _ _ _
  have : IsRegularEpi q := regularEpi_pullback_lift_of_covers h P.quotient Q.quotient
    V.isPullback q hq₁ hq₂
  have : IsRegularEpi (extensionArrow F q) := extensionArrow_regularEpi F q
  have he₁ : extensionArrow F (q ≫ a) = F.map V.left ≫ extensionπ F X := by
    rw [hq₁, ← extensionArrow_naturality, extensionArrow_quotient]
  have he₂ : extensionArrow F (q ≫ b) = F.map V.right ≫ extensionπ F Y := by
    rw [hq₂, ← extensionArrow_naturality, extensionArrow_quotient]
  have hV := assemblyPullback_extension F (P.quotient ≫ f) (Q.quotient ≫ g)
  rw [← extensionMap_fac, ← extensionMap_fac] at hV
  have hw : (F.map V.left ≫ extensionπ F X) ≫ extensionMap F f =
      (F.map V.right ≫ extensionπ F Y) ≫ extensionMap F g := by
    simpa only [Category.assoc] using hV.w
  let l := pullback.lift (F.map V.left ≫ extensionπ F X)
    (F.map V.right ≫ extensionπ F Y) hw
  have : IsRegularEpi l := regularEpi_pullback_lift_of_covers
    (IsPullback.of_hasPullback (extensionMap F f) (extensionMap F g))
    (extensionπ F X) (extensionπ F Y) hV l
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hjQ : JointlyMono₂ a b := {
    right_cancellation := by intro T x y h₁ h₂; exact h.hom_ext h₁ h₂ }
  have hjD : JointlyMono₂ (pullback.fst (extensionMap F f) (extensionMap F g))
      (pullback.snd (extensionMap F f) (extensionMap F g)) := {
    right_cancellation := by intro T x y h₁ h₂; exact pullback.hom_ext h₁ h₂ }
  have hl₁ : l ≫ pullback.fst (extensionMap F f) (extensionMap F g) =
      extensionArrow F (q ≫ a) := (pullback.lift_fst _ _ _).trans he₁.symm
  have hl₂ : l ≫ pullback.snd (extensionMap F f) (extensionMap F g) =
      extensionArrow F (q ≫ b) := (pullback.lift_snd _ _ _).trans he₂.symm
  have hkr := assemblyPullback_extension F q q
  have hkl := extensionKernel_of_jointlyMono F q a b hjQ l _ _ hjD hl₁ hl₂
  let hr := IsKernelPair.toCoequalizer' hkr
  let hl := IsKernelPair.toCoequalizer' hkl
  let i := hr.coconePointUniqueUpToIso hl
  have hi : extensionArrow F q ≫ i.hom = l :=
    hr.comp_coconePointUniqueUpToIso_hom hl WalkingParallelPair.one
  have hi₁ : i.hom ≫ pullback.fst (extensionMap F f) (extensionMap F g) =
      extensionMap F a := by
    apply (cancel_epi (extensionArrow F q)).mp
    rw [← Category.assoc, hi, hl₁, extensionMap_fac_any]
  have hi₂ : i.hom ≫ pullback.snd (extensionMap F f) (extensionMap F g) =
      extensionMap F b := by
    apply (cancel_epi (extensionArrow F q)).mp
    rw [← Category.assoc, hi, hl₂, extensionMap_fac_any]
  exact IsPullback.of_iso_pullback
    ⟨(map_fac (extension F) a f (a ≫ f) rfl).trans
      ((congrArg (extension F).map h.w).trans
        (map_fac (extension F) b g (b ≫ g) rfl).symm)⟩ i hi₁ hi₂

instance : PreservesLimitsOfShape WalkingCospan (extension F) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro X Y Z f g hp
  exact ⟨pullback f g, pullback.fst f g, pullback.snd f g, IsPullback.of_hasPullback f g,
    extension_isPullback F (IsPullback.of_hasPullback f g)⟩

end

end EffectiveTopos.RealizabilityObject
