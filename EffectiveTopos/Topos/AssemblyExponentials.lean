module

public import EffectiveTopos.Topos.CartesianClosed
public import EffectiveTopos.Assemblies.Exponentials

/-!
# Exponentials of embedded assemblies

The tracked-function assembly remains an exponential in the exact completion.
Its universal property holds for arbitrary quotient objects, by descent along
assembly presentations. Global elements of an embedded assembly are its elements.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject
open CategoryTheory.MonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y P U : Assembly.{u, max u v} p}

noncomputable section

/-- Elements are exactly maps from the chosen partitioned terminal assembly. -/
def elementEquiv (X : Assembly.{u, max u v} p) :
    (partitionedUnit p ⟶ X) ≃ X where
  toFun f := f PUnit.unit
  invFun := const _
  left_inv _ := Hom.ext fun x => by cases x; rfl
  right_inv _ := rfl

/-- The fully faithful embedding does not create extra global elements. -/
def embeddedElementEquiv (X : Assembly.{u, max u v} p) :
    (quotientObject (partitionedUnit p) ⟶ quotientObject X) ≃ X :=
  (Functor.FullyFaithful.ofFullyFaithful embedding).homEquiv.symm.trans (elementEquiv X)

theorem quotient_pairLift (f : P ⟶ X) (g : P ⟶ Y) :
    quotientMap (pairLift f g) ≫ (productComparisonIso X Y).hom =
      RealizabilityObject.pairLift (quotientMap f) (quotientMap g) := by
  apply BinaryFan.IsLimit.hom_ext (RealizabilityObject.productIsLimit _ _)
  · change (embedding.map (pairLift f g) ≫
        RealizabilityObject.pairLift (quotientMap (fst X Y)) (quotientMap (snd X Y))) ≫
        productFst _ _ =
      RealizabilityObject.pairLift (quotientMap f) (quotientMap g) ≫ productFst _ _
    rw [Category.assoc, RealizabilityObject.pairLift_fst, RealizabilityObject.pairLift_fst]
    change embedding.map (pairLift f g) ≫ embedding.map (fst X Y) = _
    rw [← embedding.map_comp, pairLift_fst]
    rfl
  · change (embedding.map (pairLift f g) ≫
        RealizabilityObject.pairLift (quotientMap (fst X Y)) (quotientMap (snd X Y))) ≫
        productSnd _ _ =
      RealizabilityObject.pairLift (quotientMap f) (quotientMap g) ≫ productSnd _ _
    rw [Category.assoc, RealizabilityObject.pairLift_snd, RealizabilityObject.pairLift_snd]
    change embedding.map (pairLift f g) ≫ embedding.map (snd X Y) = _
    rw [← embedding.map_comp, pairLift_snd]
    rfl

def embeddedEvaluation (X Y : Assembly.{u, max u v} p) :
    RealizabilityObject.product (quotientObject (exponential X Y)) (quotientObject X) ⟶
      quotientObject Y :=
  (productComparisonIso (exponential X Y) X).inv ≫ quotientMap (evaluation X Y)

def embeddedUncurry {Z : RealizabilityObject.{u, max u v} p}
    (f : Z ⟶ quotientObject (exponential X Y)) :
    RealizabilityObject.product Z (quotientObject X) ⟶ quotientObject Y :=
  RealizabilityObject.pairLift (productFst _ _ ≫ f) (productSnd _ _) ≫ embeddedEvaluation X Y

theorem productCover_embeddedUncurry {Z : RealizabilityObject.{u, max u v} p}
    (q : quotientObject P ⟶ Z) (m : Z ⟶ quotientObject (exponential X Y))
    (f : P ⟶ exponential X Y) (hf : q ≫ m = quotientMap f) :
    productCover q (𝟙 (quotientObject X)) ≫ embeddedUncurry m = quotientMap (uncurry f) := by
  rw [embeddedUncurry, ← Category.assoc, RealizabilityObject.pairLift_precomp]
  simp only [← Category.assoc, productCover_fst, productCover_snd, Category.comp_id]
  rw [Category.assoc, hf]
  change RealizabilityObject.pairLift
      (embedding.map (fst P X) ≫ embedding.map f) (quotientMap (snd P X)) ≫ _ = _
  rw [← embedding.map_comp]
  change RealizabilityObject.pairLift
      (quotientMap (fst P X ≫ f)) (quotientMap (snd P X)) ≫ _ = _
  rw [← quotient_pairLift]
  simp only [embeddedEvaluation, Category.assoc, Iso.hom_inv_id_assoc]
  exact (embedding.map_comp _ _).symm

theorem embeddedUncurry_injective {Z : RealizabilityObject.{u, max u v} p}
    (f g : Z ⟶ quotientObject (exponential X Y))
    (h : embeddedUncurry f = embeddedUncurry g) : f = g := by
  let C := assemblyPresentation Z
  let a := embedding.preimage (C.quotient ≫ f)
  let b := embedding.preimage (C.quotient ≫ g)
  have ha : quotientMap a = C.quotient ≫ f := embedding.map_preimage _
  have hb : quotientMap b = C.quotient ≫ g := embedding.map_preimage _
  have he : quotientMap (uncurry a) = quotientMap (uncurry b) := by
    rw [← productCover_embeddedUncurry C.quotient f a ha.symm,
      ← productCover_embeddedUncurry C.quotient g b hb.symm, h]
  have hab : a = b := (exponentialHomEquiv X Y C.base).symm.injective
    (embedding.map_injective he)
  apply (cancel_epi C.quotient).mp
  rw [← ha, ← hb, hab]

def productBaseMap (l : U ⟶ P) (X : Assembly.{u, max u v} p) :
    product U X ⟶ product P X := pairLift (fst U X ≫ l) (snd U X)

theorem productBaseMap_cover {Z : RealizabilityObject.{u, max u v} p}
    (l : U ⟶ P) (q : quotientObject P ⟶ Z) :
    quotientMap (productBaseMap l X) ≫ productCover q (𝟙 (quotientObject X)) =
      productCover (quotientMap l ≫ q) (𝟙 (quotientObject X)) := by
  apply BinaryFan.IsLimit.hom_ext (RealizabilityObject.productIsLimit _ _)
  · change (_ ≫ productCover q _) ≫ productFst _ _ =
      productCover (quotientMap l ≫ q) _ ≫ productFst _ _
    rw [Category.assoc, productCover_fst, productCover_fst]
    change embedding.map (productBaseMap l X) ≫ embedding.map (fst P X) ≫ q = _
    rw [← Category.assoc, ← embedding.map_comp]
    have he : productBaseMap l X ≫ fst P X = fst U X ≫ l := pairLift_fst _ _
    rw [he, embedding.map_comp, Category.assoc]
    rfl
  · change (_ ≫ productCover q _) ≫ productSnd _ _ =
      productCover (quotientMap l ≫ q) _ ≫ productSnd _ _
    rw [Category.assoc, productCover_snd, productCover_snd]
    simp only [Category.comp_id]
    change embedding.map (productBaseMap l X) ≫ embedding.map (snd P X) = _
    rw [← embedding.map_comp]
    exact congrArg embedding.map (pairLift_snd _ _)

theorem embeddedUncurry_surjective {Z : RealizabilityObject.{u, max u v} p}
    (h : RealizabilityObject.product Z (quotientObject X) ⟶ quotientObject Y) :
    ∃ m : Z ⟶ quotientObject (exponential X Y), embeddedUncurry m = h := by
  let C := assemblyPresentation Z
  let k := productCover C.quotient (𝟙 (quotientObject X))
  let f := embedding.preimage (k ≫ h)
  have hf : quotientMap f = k ≫ h := embedding.map_preimage _
  have hcoh : C.equivalence.left ≫ curry f = C.equivalence.right ≫ curry f := by
    apply (exponentialHomEquiv X Y C.equivalence.witnesses).symm.injective
    apply embedding.map_injective
    change embedding.map (uncurry (_ ≫ curry f)) = embedding.map (uncurry (_ ≫ curry f))
    have hl : uncurry (C.equivalence.left ≫ curry f) =
        productBaseMap C.equivalence.left X ≫ f := Hom.ext fun _ => rfl
    have hr : uncurry (C.equivalence.right ≫ curry f) =
        productBaseMap C.equivalence.right X ≫ f := Hom.ext fun _ => rfl
    rw [hl, hr, embedding.map_comp, embedding.map_comp]
    change quotientMap (productBaseMap C.equivalence.left X) ≫ quotientMap f =
      quotientMap (productBaseMap C.equivalence.right X) ≫ quotientMap f
    rw [hf, ← Category.assoc, ← Category.assoc]
    change (_ ≫ productCover C.quotient _) ≫ h = (_ ≫ productCover C.quotient _) ≫ h
    rw [productBaseMap_cover, productBaseMap_cover, C.kernelPair.w]
  have hcoh' : quotientMap C.equivalence.left ≫ quotientMap (curry f) =
      quotientMap C.equivalence.right ≫ quotientMap (curry f) :=
    (map_fac embedding _ _ _ hcoh).trans (embedding.map_comp _ _)
  let hc := IsKernelPair.toCoequalizer' C.kernelPair
  let m := hc.desc (Cofork.ofπ (quotientMap (curry f)) hcoh')
  have hm : C.quotient ≫ m = quotientMap (curry f) := Cofork.IsColimit.π_desc hc
  refine ⟨m, (cancel_epi k).mp ?_⟩
  change productCover C.quotient _ ≫ embeddedUncurry m = _
  rw [productCover_embeddedUncurry C.quotient m (curry f) hm]
  exact (congrArg embedding.map ((exponentialHomEquiv X Y C.base).left_inv f)).trans hf

/-- The exponential universal property, with arbitrary quotient objects as parameters. -/
def embeddedExponentialHomEquiv (X Y : Assembly.{u, max u v} p)
    (Z : RealizabilityObject.{u, max u v} p) :
    (RealizabilityObject.product Z (quotientObject X) ⟶ quotientObject Y) ≃
      (Z ⟶ quotientObject (exponential X Y)) where
  toFun h := Classical.choose (embeddedUncurry_surjective h)
  invFun := embeddedUncurry
  left_inv h := Classical.choose_spec (embeddedUncurry_surjective h)
  right_inv f := embeddedUncurry_injective _ f
    (Classical.choose_spec (embeddedUncurry_surjective (embeddedUncurry f)))

theorem embeddedUncurry_precomp {Z W : RealizabilityObject.{u, max u v} p}
    (l : W ⟶ Z) (m : Z ⟶ quotientObject (exponential X Y)) :
    (tensorRight (quotientObject X)).map l ≫ embeddedUncurry m =
      embeddedUncurry (l ≫ m) := by
  have h₁ : (tensorRight (quotientObject X)).map l ≫ productFst _ _ =
      productFst _ _ ≫ l := CartesianMonoidalCategory.whiskerRight_fst l _
  have h₂ : (tensorRight (quotientObject X)).map l ≫ productSnd _ _ =
      productSnd _ _ := CartesianMonoidalCategory.whiskerRight_snd l _
  rw [embeddedUncurry, ← Category.assoc, RealizabilityObject.pairLift_precomp]
  simp only [← Category.assoc, h₁, h₂]
  simp only [embeddedUncurry, Category.assoc]

/-- Comparison with mathlib's chosen internal hom, natural in the parameter object. -/
def embeddedHomToInternalHom (X Y : Assembly.{u, max u v} p)
    (Z : RealizabilityObject.{u, max u v} p) :
    (Z ⟶ quotientObject (exponential X Y)) ≃
      (Z ⟶ (ihom (quotientObject X)).obj (quotientObject Y)) :=
  ((embeddedExponentialHomEquiv X Y Z).symm.trans
    (β_ (quotientObject X) Z).symm.homFromEquiv).trans
      ((ihom.adjunction (quotientObject X)).homEquiv Z (quotientObject Y))

def embeddedExponentialRepresentation (X Y : Assembly.{u, max u v} p) :
    (yoneda.obj ((ihom (quotientObject X)).obj (quotientObject Y))).RepresentableBy
      (quotientObject (exponential X Y)) where
  homEquiv := embeddedHomToInternalHom X Y _
  homEquiv_comp l m := by
    change MonoidalClosed.curry ((β_ _ _).hom ≫ embeddedUncurry (l ≫ m)) =
      l ≫ MonoidalClosed.curry ((β_ _ _).hom ≫ embeddedUncurry m)
    rw [← embeddedUncurry_precomp]
    change MonoidalClosed.curry ((β_ _ _).hom ≫ (l ▷ _) ≫ embeddedUncurry m) = _
    rw [← BraidedCategory.braiding_naturality_right_assoc, MonoidalClosed.curry_natural_left]

/-- Embedding a tracked-function assembly gives the actual categorical exponential. -/
def embeddedExponentialIso (X Y : Assembly.{u, max u v} p) :
    quotientObject (exponential X Y) ≅ (ihom (quotientObject X)).obj (quotientObject Y) :=
  (embeddedExponentialRepresentation X Y).uniqueUpToIso (Functor.RepresentableBy.yoneda _)

theorem embeddedUncurry_id (X Y : Assembly.{u, max u v} p) :
    embeddedUncurry (𝟙 (quotientObject (exponential X Y))) = embeddedEvaluation X Y := by
  have he : RealizabilityObject.pairLift
      (productFst (quotientObject (exponential X Y)) (quotientObject X) ≫ 𝟙 _)
      (productSnd _ _) = 𝟙 _ := by
    apply BinaryFan.IsLimit.hom_ext (RealizabilityObject.productIsLimit _ _)
    · change RealizabilityObject.pairLift _ _ ≫ productFst _ _ = 𝟙 _ ≫ productFst _ _
      rw [RealizabilityObject.pairLift_fst, Category.comp_id, Category.id_comp]
    · change RealizabilityObject.pairLift _ _ ≫ productSnd _ _ = 𝟙 _ ≫ productSnd _ _
      rw [RealizabilityObject.pairLift_snd, Category.id_comp]
  rw [embeddedUncurry, he, Category.id_comp]

theorem embeddedExponentialIso_hom (X Y : Assembly.{u, max u v} p) :
    (embeddedExponentialIso X Y).hom =
      MonoidalClosed.curry ((β_ (quotientObject X) (quotientObject (exponential X Y))).hom ≫
        embeddedEvaluation X Y) := by
  change MonoidalClosed.curry (_ ≫ embeddedUncurry (𝟙 _)) = _
  rw [embeddedUncurry_id]
  rfl

/-- The comparison isomorphism preserves evaluation, not only the isomorphism class. -/
theorem embeddedExponentialIso_evaluation (X Y : Assembly.{u, max u v} p) :
    quotientObject X ◁ (embeddedExponentialIso X Y).hom ≫
        (ihom.ev (quotientObject X)).app (quotientObject Y) =
      (β_ (quotientObject X) (quotientObject (exponential X Y))).hom ≫
        embeddedEvaluation X Y := by
  rw [embeddedExponentialIso_hom, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- Evaluation in the chosen categorical exponential agrees with function application. -/
theorem embeddedExponentialIso_point_evaluation (f : X ⟶ Y) (x : X) :
    RealizabilityObject.pairLift
        (quotientMap (const (partitionedUnit p) x))
        (quotientMap (const (partitionedUnit p) (f : exponential X Y)) ≫
          (embeddedExponentialIso X Y).hom) ≫
        (ihom.ev (quotientObject X)).app (quotientObject Y) =
      quotientMap (const (partitionedUnit p) (f x)) := by
  change CartesianMonoidalCategory.lift _ (_ ≫ (embeddedExponentialIso X Y).hom) ≫ _ = _
  rw [← CartesianMonoidalCategory.lift_whiskerLeft, Category.assoc,
    embeddedExponentialIso_evaluation, ← Category.assoc,
    CartesianMonoidalCategory.lift_braiding_hom]
  change RealizabilityObject.pairLift
      (quotientMap (const (partitionedUnit p) (f : exponential X Y)))
      (quotientMap (const (partitionedUnit p) x)) ≫ embeddedEvaluation X Y = _
  rw [← quotient_pairLift]
  simp only [embeddedEvaluation, Category.assoc, Iso.hom_inv_id_assoc]
  change embedding.map (pairLift _ _) ≫ embedding.map (evaluation X Y) = embedding.map _
  rw [← embedding.map_comp]
  exact congrArg embedding.map (Hom.ext fun _ => rfl)

end

end EffectiveTopos.Assembly
