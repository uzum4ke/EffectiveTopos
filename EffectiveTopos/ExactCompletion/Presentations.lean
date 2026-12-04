module

public import EffectiveTopos.ExactCompletion.Subobjects

/-!
# Presentations by internal assembly equivalence relations
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem kernelTransCondition {B R : Assembly.{u, v} p}
    {X : RealizabilityObject.{u, v} p} (q : quotientObject B ⟶ X) (a b : R ⟶ B)
    (h : IsKernelPair q (quotientMap a) (quotientMap b)) :
    (quotientMap (fiberFst b a) ≫ quotientMap a) ≫ q =
      (quotientMap (fiberSnd b a) ≫ quotientMap b) ≫ q := by
  have hmap : quotientMap (fiberFst b a) ≫ quotientMap b =
      quotientMap (fiberSnd b a) ≫ quotientMap a :=
    (embedding.map_comp _ _).symm.trans
      ((congrArg embedding.map (fiber_condition b a)).trans (embedding.map_comp _ _))
  calc
    _ = quotientMap (fiberFst b a) ≫ (quotientMap a ≫ q) := Category.assoc _ _ _
    _ = quotientMap (fiberFst b a) ≫ (quotientMap b ≫ q) := congrArg _ h.w
    _ = (quotientMap (fiberFst b a) ≫ quotientMap b) ≫ q := (Category.assoc _ _ _).symm
    _ = (quotientMap (fiberSnd b a) ≫ quotientMap a) ≫ q := congrArg (fun f => f ≫ q) hmap
    _ = quotientMap (fiberSnd b a) ≫ (quotientMap a ≫ q) := Category.assoc _ _ _
    _ = _ := (congrArg (fun f => quotientMap (fiberSnd b a) ≫ f) h.w).trans
      (Category.assoc _ _ _).symm

noncomputable def equivalenceOfKernelPair {B R : Assembly.{u, v} p}
    {X : RealizabilityObject.{u, v} p} (q : quotientObject B ⟶ X) (a b : R ⟶ B)
    (h : IsKernelPair q (quotientMap a) (quotientMap b)) :
    CategoryTheory.EquivalenceRelation a b where
  right_cancellation := by
    intro T f g h₁ h₂
    apply embedding.map_injective
    apply h.hom_ext
    · exact (embedding.map_comp f a).symm.trans
        ((congrArg embedding.map h₁).trans (embedding.map_comp g a))
    · exact (embedding.map_comp f b).symm.trans
        ((congrArg embedding.map h₂).trans (embedding.map_comp g b))
  r := embedding.preimage (h.lift (𝟙 _) (𝟙 _) (by simp))
  reflexivity₁ := by
    apply embedding.map_injective
    simp only [embedding.map_comp, embedding.map_preimage, embedding.map_id]
    exact h.lift_fst _ _ _
  reflexivity₂ := by
    apply embedding.map_injective
    simp only [embedding.map_comp, embedding.map_preimage, embedding.map_id]
    exact h.lift_snd _ _ _
  s := embedding.preimage (h.lift (quotientMap b) (quotientMap a) h.w.symm)
  symmetry₁ := by
    apply embedding.map_injective
    simp only [embedding.map_comp, embedding.map_preimage]
    exact h.lift_fst _ _ _
  symmetry₂ := by
    apply embedding.map_injective
    simp only [embedding.map_comp, embedding.map_preimage]
    exact h.lift_snd _ _ _
  c := PullbackCone.mk (fiberFst b a) (fiberSnd b a) (fiber_condition b a)
  isLimit := fiberIsLimit b a
  t := embedding.preimage (h.lift
    (quotientMap (fiberFst b a) ≫ quotientMap a)
    (quotientMap (fiberSnd b a) ≫ quotientMap b) (kernelTransCondition q a b h))
  transitivity₁ := by
    apply embedding.map_injective
    simp only [embedding.map_comp, embedding.map_preimage]
    exact h.lift_fst _ _ _
  transitivity₂ := by
    apply embedding.map_injective
    simp only [embedding.map_comp, embedding.map_preimage]
    exact h.lift_snd _ _ _

end EffectiveTopos.Assembly

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

/-- An effective assembly presentation of an arbitrary quotient object. -/
structure AssemblyPresentation (X : RealizabilityObject.{u, v} p) where
  base : Assembly.{u, v} p
  equivalence : Assembly.InternalEquivalence base
  quotient : Assembly.quotientObject base ⟶ X
  regularEpi : IsRegularEpi quotient
  kernelPair : IsKernelPair quotient (Assembly.quotientMap equivalence.left)
    (Assembly.quotientMap equivalence.right)

attribute [instance] AssemblyPresentation.regularEpi

theorem exists_assembly_presentation (X : RealizabilityObject.{u, v} p) :
    Nonempty (AssemblyPresentation X) := by
  let c := assemblyCover X
  let a := pullback.fst c.map c.map
  let b := pullback.snd c.map c.map
  let k := pairLift a b ≫ (Assembly.productComparisonIso c.source c.source).inv
  have : Mono (pairLift a b) := pairLift_mono a b
    { right_cancellation := by intro T f g h₁ h₂; exact pullback.hom_ext h₁ h₂ }
  have : Mono k := by dsimp [k]; infer_instance
  obtain ⟨R, i, _, _⟩ := exists_assembly_subobject k
  let l := Assembly.embedding.preimage (i.hom ≫ a)
  let r := Assembly.embedding.preimage (i.hom ≫ b)
  have hl : Assembly.quotientMap l = i.hom ≫ a := Assembly.embedding.map_preimage _
  have hr : Assembly.quotientMap r = i.hom ≫ b := Assembly.embedding.map_preimage _
  have h : IsKernelPair c.map (Assembly.quotientMap l) (Assembly.quotientMap r) := by
    rw [hl, hr]
    exact IsPullback.of_iso_pullback
      ⟨by simp only [Category.assoc, a, b, pullback.condition]⟩ i rfl rfl
  exact ⟨⟨c.source, ⟨R, l, r, Assembly.equivalenceOfKernelPair c.map l r h⟩,
    c.map, inferInstance, h⟩⟩

noncomputable def assemblyPresentation (X : RealizabilityObject.{u, v} p) :
    AssemblyPresentation X := Classical.choice (exists_assembly_presentation X)

end EffectiveTopos.RealizabilityObject
