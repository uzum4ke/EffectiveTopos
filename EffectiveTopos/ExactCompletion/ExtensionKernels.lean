module

public import EffectiveTopos.ExactCompletion.AssemblyPullbackExtension
public import EffectiveTopos.ExactCompletion.KernelIntersection

/-!
# Kernels detected by jointly monic pairs after extension
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

theorem map_fac {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) : F.map f ≫ F.map g = F.map k :=
  (F.map_comp f g).symm.trans (congrArg F.map h)

namespace RealizabilityObject

open Computability Realizability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

theorem extensionKernel_of_jointlyMono
    {W X Y : RealizabilityObject.{u, v} p} {B : Assembly.{u, v} p}
    (e : Assembly.quotientObject B ⟶ W) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : JointlyMono₂ a b) {Z : D} (j : F.obj B ⟶ Z)
    (d₁ : Z ⟶ extensionObj F X) (d₂ : Z ⟶ extensionObj F Y)
    (hd : JointlyMono₂ d₁ d₂)
    (hj₁ : j ≫ d₁ = extensionArrow F (e ≫ a))
    (hj₂ : j ≫ d₂ = extensionArrow F (e ≫ b)) :
    IsKernelPair j (F.map (assemblyPullback e e).left)
      (F.map (assemblyPullback e e).right) := by
  let K := assemblyPullback e e
  let L := assemblyPullback (e ≫ a) (e ≫ a)
  let N := assemblyPullback (e ≫ b) (e ≫ b)
  have hka : Assembly.quotientMap K.left ≫ (e ≫ a) =
      Assembly.quotientMap K.right ≫ (e ≫ a) := by
    simpa only [Category.assoc] using congrArg (fun k => k ≫ a) K.isPullback.w
  have hkb : Assembly.quotientMap K.left ≫ (e ≫ b) =
      Assembly.quotientMap K.right ≫ (e ≫ b) := by
    simpa only [Category.assoc] using congrArg (fun k => k ≫ b) K.isPullback.w
  let r := L.lift K.left K.right hka
  let s := N.lift K.left K.right hkb
  have hr₁ : r ≫ L.left = K.left := L.lift_left _ _ _
  have hr₂ : r ≫ L.right = K.right := L.lift_right _ _ _
  have hs₁ : s ≫ N.left = K.left := N.lift_left _ _ _
  have hs₂ : s ≫ N.right = K.right := N.lift_right _ _ _
  let pL := Assembly.pairLift L.left L.right
  let pN := Assembly.pairLift N.left N.right
  have hpL₁ : pL ≫ Assembly.fst B B = L.left := Assembly.pairLift_fst _ _
  have hpL₂ : pL ≫ Assembly.snd B B = L.right := Assembly.pairLift_snd _ _
  have hpN₁ : pN ≫ Assembly.fst B B = N.left := Assembly.pairLift_fst _ _
  have hpN₂ : pN ≫ Assembly.snd B B = N.right := Assembly.pairLift_snd _ _
  have hmQ : JointlyMono₂ (Assembly.quotientMap (Assembly.fst B B))
      (Assembly.quotientMap (Assembly.snd B B)) := {
    right_cancellation := by
      intro T f g h₁ h₂
      exact BinaryFan.IsLimit.hom_ext (Assembly.embeddedProductIsLimit B B) h₁ h₂ }
  have hi : IsPullback r s pL pN := by
    apply IsPullback.of_map_of_faithful Assembly.embedding
    exact kernelIntersection_isPullback K.isPullback L.isPullback N.isPullback hab hmQ
      (map_fac _ _ _ _ hr₁) (map_fac _ _ _ _ hr₂)
      (map_fac _ _ _ _ hs₁) (map_fac _ _ _ _ hs₂)
      (map_fac _ _ _ _ hpL₁) (map_fac _ _ _ _ hpL₂)
      (map_fac _ _ _ _ hpN₁) (map_fac _ _ _ _ hpN₂)
  have hL : IsKernelPair (j ≫ d₁) (F.map L.left) (F.map L.right) := by
    rw [hj₁]
    exact assemblyPullback_extension F _ _
  have hN : IsKernelPair (j ≫ d₂) (F.map N.left) (F.map N.right) := by
    rw [hj₂]
    exact assemblyPullback_extension F _ _
  have hmF : JointlyMono₂ (F.map (Assembly.fst B B)) (F.map (Assembly.snd B B)) := {
    right_cancellation := by
      intro T f g h₁ h₂
      exact BinaryFan.IsLimit.hom_ext
        ((isLimitMapConeBinaryFanEquiv F _ _)
          (isLimitOfPreserves F (Assembly.productIsLimit B B))) h₁ h₂ }
  exact kernelPair_of_intersection (hi.map F) hL hN hd hmF
    (map_fac _ _ _ _ hr₁) (map_fac _ _ _ _ hr₂)
    (map_fac _ _ _ _ hs₁) (map_fac _ _ _ _ hs₂)
    (map_fac _ _ _ _ hpL₁) (map_fac _ _ _ _ hpL₂)
    (map_fac _ _ _ _ hpN₁) (map_fac _ _ _ _ hpN₂)

end

end RealizabilityObject

end EffectiveTopos
