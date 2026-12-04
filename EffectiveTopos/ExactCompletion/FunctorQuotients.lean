module

public import EffectiveTopos.ExactCompletion.Refinements
public import EffectiveTopos.ExactCompletion.ExactCategory

/-!
# Quotients of presentations in an arbitrary exact category
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D] (F : Assembly.{u, v} p ⥤ D)
variable [IsRegularFunctor F]

theorem map_jointlyMono {B C R : Assembly.{u, v} p} {a : R ⟶ B} {b : R ⟶ C}
    (e : JointlyMono₂ a b) : JointlyMono₂ (F.map a) (F.map b) := by
  have : Mono (pairLift a b) := {
    right_cancellation f g h := by
      apply e.right_cancellation f g
      · simpa only [Category.assoc, pairLift_fst] using
          congrArg (fun k => k ≫ fst B C) h
      · simpa only [Category.assoc, pairLift_snd] using
          congrArg (fun k => k ≫ snd B C) h }
  let hprod := (isLimitMapConeBinaryFanEquiv F _ _)
    (isLimitOfPreserves F (productIsLimit B C))
  refine ⟨?_⟩
  intro Z f g h₁ h₂
  apply (cancel_mono (F.map (pairLift a b))).mp
  apply BinaryFan.IsLimit.hom_ext hprod
  · change (f ≫ F.map (pairLift a b)) ≫ F.map (fst B C) =
      (g ≫ F.map (pairLift a b)) ≫ F.map (fst B C)
    simpa only [Category.assoc, ← F.map_comp, pairLift_fst] using h₁
  · change (f ≫ F.map (pairLift a b)) ≫ F.map (snd B C) =
      (g ≫ F.map (pairLift a b)) ≫ F.map (snd B C)
    simpa only [Category.assoc, ← F.map_comp, pairLift_snd] using h₂

noncomputable def mapEquivalence {B R : Assembly.{u, v} p} {a b : R ⟶ B}
    (e : CategoryTheory.EquivalenceRelation a b) :
    CategoryTheory.EquivalenceRelation (F.map a) (F.map b) := by
  letI := map_jointlyMono F e.toJointlyMono₂
  exact { e.toReflexiveRelation.map F, e.toSymmetricRelation.map F,
    e.toTransitiveRelation.map F with }

end EffectiveTopos.Assembly

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

def interpretedPresentation (X : RealizabilityObject.{u, v} p) :
    EffectiveEquivalenceRelation (F.map (assemblyPresentation X).equivalence.left)
      (F.map (assemblyPresentation X).equivalence.right) :=
  ExactCategory.quotient (Assembly.mapEquivalence F (assemblyPresentation X).equivalence.laws)

abbrev extensionObj (X : RealizabilityObject.{u, v} p) : D := (interpretedPresentation F X).B

def extensionπ (X : RealizabilityObject.{u, v} p) :
    F.obj (assemblyPresentation X).base ⟶ extensionObj F X := (interpretedPresentation F X).π

instance (X : RealizabilityObject.{u, v} p) : IsRegularEpi (extensionπ F X) :=
  inferInstanceAs (IsRegularEpi (interpretedPresentation F X).π)

theorem presentation_balanced {X : RealizabilityObject.{u, v} p}
    {B : Assembly.{u, v} p} (a b : B ⟶ (assemblyPresentation X).base)
    (h : Assembly.quotientMap a ≫ (assemblyPresentation X).quotient =
      Assembly.quotientMap b ≫ (assemblyPresentation X).quotient) :
    F.map a ≫ extensionπ F X = F.map b ≫ extensionπ F X := by
  let P := assemblyPresentation X
  let k := Assembly.embedding.preimage (P.kernelPair.lift
    (Assembly.quotientMap a) (Assembly.quotientMap b) h)
  have ha : k ≫ P.equivalence.left = a := by
    apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, Assembly.embedding.map_preimage]
    exact P.kernelPair.lift_fst _ _ _
  have hb : k ≫ P.equivalence.right = b := by
    apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, Assembly.embedding.map_preimage]
    exact P.kernelPair.lift_snd _ _ _
  have hq : F.map P.equivalence.left ≫ extensionπ F X =
      F.map P.equivalence.right ≫ extensionπ F X := (interpretedPresentation F X).isPushout.w
  calc
    _ = F.map k ≫ (F.map P.equivalence.left ≫ extensionπ F X) := by
      rw [← F.map_comp_assoc, ha]
    _ = F.map k ≫ (F.map P.equivalence.right ≫ extensionπ F X) := congrArg _ hq
    _ = _ := by rw [← F.map_comp_assoc, hb]

end

end EffectiveTopos.RealizabilityObject
