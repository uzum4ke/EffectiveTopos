module

public import EffectiveTopos.Topos.SupportCover

/-!
# Product covers and presentation relations
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {W X Y Z : RealizabilityObject.{u, v} p}

theorem pairLift_precomp (h : W ⟶ Z) (f : Z ⟶ X) (g : Z ⟶ Y) :
    h ≫ pairLift f g = pairLift (h ≫ f) (h ≫ g) := by
  apply BinaryFan.IsLimit.hom_ext (productIsLimit X Y)
  · change (h ≫ pairLift f g) ≫ productFst X Y = pairLift _ _ ≫ productFst X Y
    rw [Category.assoc, pairLift_fst, pairLift_fst]
  · change (h ≫ pairLift f g) ≫ productSnd X Y = pairLift _ _ ≫ productSnd X Y
    rw [Category.assoc, pairLift_snd, pairLift_snd]

def productCover {P Q : Assembly.{u, v} p}
    (q : Assembly.quotientObject P ⟶ X) (r : Assembly.quotientObject Q ⟶ Y) :
    Assembly.quotientObject (Assembly.product P Q) ⟶ product X Y :=
  pairLift (Assembly.quotientMap (Assembly.fst P Q) ≫ q)
    (Assembly.quotientMap (Assembly.snd P Q) ≫ r)

@[simp] theorem productCover_fst {P Q : Assembly.{u, v} p}
    (q : Assembly.quotientObject P ⟶ X) (r : Assembly.quotientObject Q ⟶ Y) :
    productCover q r ≫ productFst X Y = Assembly.quotientMap (Assembly.fst P Q) ≫ q :=
  pairLift_fst _ _

@[simp] theorem productCover_snd {P Q : Assembly.{u, v} p}
    (q : Assembly.quotientObject P ⟶ X) (r : Assembly.quotientObject Q ⟶ Y) :
    productCover q r ≫ productSnd X Y = Assembly.quotientMap (Assembly.snd P Q) ≫ r :=
  pairLift_snd _ _

instance {P Q : Assembly.{u, v} p}
    (q : Assembly.quotientObject P ⟶ X) (r : Assembly.quotientObject Q ⟶ Y)
    [IsRegularEpi q] [IsRegularEpi r] : IsRegularEpi (productCover q r) := by
  have h₁ : IsPullback (Assembly.quotientMap (Assembly.fst P Q))
      (Assembly.quotientMap (Assembly.snd P Q))
      (q ≫ toTerminal X) (r ≫ toTerminal Y) := by
    rw [terminal_unique _ (q ≫ toTerminal X), terminal_unique _ (r ≫ toTerminal Y)]
    exact IsPullback.of_is_product (Assembly.embeddedProductIsLimit P Q) terminalIsTerminal
  exact regularEpi_pullback_lift_of_covers
    (IsPullback.of_is_product (productIsLimit X Y) terminalIsTerminal) q r h₁
    (productCover q r) (productCover_fst q r) (productCover_snd q r)

end EffectiveTopos.RealizabilityObject

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory CategoryTheory.Limits
open RealizabilityObject

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {P X : Assembly.{u, v} p}

def crossLeft (Q : InternalEquivalence P) (R : InternalEquivalence X) :
    Assembly.product Q.witnesses R.witnesses ⟶ Assembly.product P X :=
  Assembly.pairLift (Assembly.fst _ _ ≫ Q.left) (Assembly.snd _ _ ≫ R.left)

def crossRight (Q : InternalEquivalence P) (R : InternalEquivalence X) :
    Assembly.product Q.witnesses R.witnesses ⟶ Assembly.product P X :=
  Assembly.pairLift (Assembly.fst _ _ ≫ Q.right) (Assembly.snd _ _ ≫ R.right)

theorem crossLeft_fst (Q : InternalEquivalence P) (R : InternalEquivalence X) :
    Q.crossLeft R ≫ Assembly.fst P X = Assembly.fst _ _ ≫ Q.left :=
  Assembly.pairLift_fst _ _

theorem crossLeft_snd (Q : InternalEquivalence P) (R : InternalEquivalence X) :
    Q.crossLeft R ≫ Assembly.snd P X = Assembly.snd _ _ ≫ R.left :=
  Assembly.pairLift_snd _ _

theorem crossRight_fst (Q : InternalEquivalence P) (R : InternalEquivalence X) :
    Q.crossRight R ≫ Assembly.fst P X = Assembly.fst _ _ ≫ Q.right :=
  Assembly.pairLift_fst _ _

theorem crossRight_snd (Q : InternalEquivalence P) (R : InternalEquivalence X) :
    Q.crossRight R ≫ Assembly.snd P X = Assembly.snd _ _ ≫ R.right :=
  Assembly.pairLift_snd _ _

theorem productCover_condition {Z : RealizabilityObject.{u, v} p}
    (Q : InternalEquivalence P) (R : InternalEquivalence X)
    (q : quotientObject P ⟶ Z) (hq : quotientMap Q.left ≫ q = quotientMap Q.right ≫ q) :
    quotientMap (Q.crossLeft R) ≫ productCover q R.projection =
      quotientMap (Q.crossRight R) ≫ productCover q R.projection := by
  apply BinaryFan.IsLimit.hom_ext (RealizabilityObject.productIsLimit Z R.quotient)
  · change (_ ≫ productCover q R.projection) ≫ productFst Z R.quotient =
      (_ ≫ productCover q R.projection) ≫ productFst Z R.quotient
    simp only [Category.assoc, productCover_fst]
    change embedding.map (Q.crossLeft R) ≫ embedding.map (fst P X) ≫ q =
      embedding.map (Q.crossRight R) ≫ embedding.map (fst P X) ≫ q
    have hq' : embedding.map Q.left ≫ q = embedding.map Q.right ≫ q := hq
    rw [← Category.assoc, ← Category.assoc, ← embedding.map_comp,
      ← embedding.map_comp, crossLeft_fst, crossRight_fst,
      embedding.map_comp, embedding.map_comp, Category.assoc, hq', Category.assoc]
  · change (_ ≫ productCover q R.projection) ≫ productSnd Z R.quotient =
      (_ ≫ productCover q R.projection) ≫ productSnd Z R.quotient
    simp only [Category.assoc, productCover_snd]
    change embedding.map (Q.crossLeft R) ≫ embedding.map (snd P X) ≫ R.projection =
      embedding.map (Q.crossRight R) ≫ embedding.map (snd P X) ≫ R.projection
    have hR : embedding.map R.left ≫ R.projection = embedding.map R.right ≫ R.projection :=
      R.condition
    rw [← Category.assoc, ← Category.assoc, ← embedding.map_comp,
      ← embedding.map_comp, crossLeft_snd, crossRight_snd,
      embedding.map_comp, embedding.map_comp, Category.assoc, hR, Category.assoc]

noncomputable def discrete (P : Assembly.{u, v} p) : InternalEquivalence P where
  witnesses := P
  left := 𝟙 P
  right := 𝟙 P
  laws := IsKernelPair.equivalenceRelation (𝟙 P) (𝟙 P) (𝟙 P)
    (Assembly.fiberIsLimit _ _) (IsKernelPair.id_of_mono _)

end EffectiveTopos.Assembly.InternalEquivalence
