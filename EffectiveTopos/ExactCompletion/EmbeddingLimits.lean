module

public import EffectiveTopos.ExactCompletion.TargetRestriction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Finite-limit preservation by the assembly embedding
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

theorem product_diagonal (X Y : Assembly.{u, v} p) :
    diagonal (product X Y) = Realizability.Relation.tensor (diagonal X) (diagonal Y) := by
  apply Quotient.sound
  constructor
  · apply Entails.of_imp
    rintro a ⟨xy, xy'⟩ ⟨h, b, c, he, hb, hc⟩
    exact ⟨b, c, he, ⟨congrArg Prod.fst h, hb⟩, congrArg Prod.snd h, hc⟩
  · apply Entails.of_imp
    rintro a ⟨xy, xy'⟩ ⟨b, c, he, ⟨hx, hb⟩, ⟨hy, hc⟩⟩
    exact ⟨Prod.ext hx hy, b, c, he, hb, hc⟩

def productComparison (X Y : Assembly.{u, v} p) :
    quotientObject (product X Y) ⟶
      RealizabilityObject.product (quotientObject X) (quotientObject Y) :=
  RealizabilityObject.pairLift (quotientMap (fst X Y)) (quotientMap (snd X Y))

theorem productComparison_relation (X Y : Assembly.{u, v} p) :
    (productComparison X Y).relation = diagonal (product X Y) := by
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨xy, xy'⟩ ⟨a, b, rfl, ⟨hx, ha⟩, ⟨hy, _⟩⟩
    exact ⟨a, by simp, Prod.ext hx hy, ha⟩
  · refine ⟨p.fanout p.identity p.identity, ?_⟩
    rintro a ⟨xy, xy'⟩ ⟨hxy, ha⟩
    exact ⟨p.pair a a, by simp [p.app_fanout], a, a, rfl,
      ⟨congrArg Prod.fst hxy, ha⟩, congrArg Prod.snd hxy, ha⟩

def productComparisonIso (X Y : Assembly.{u, v} p) :
    quotientObject (product X Y) ≅
      RealizabilityObject.product (quotientObject X) (quotientObject Y) where
  hom := productComparison X Y
  inv := {
    relation := diagonal (product X Y)
    left := by
      change (Realizability.Relation.tensor (diagonal X) (diagonal Y)).comp
        (diagonal (product X Y)) = diagonal (product X Y)
      rw [← product_diagonal]
      exact diagonal_idempotent _
    right := diagonal_idempotent _
    total := by
      rw [diagonal_symmetric, diagonal_idempotent, product_diagonal]
    single := by rw [diagonal_symmetric, diagonal_idempotent] }
  hom_inv_id := RealizabilityObject.Hom.ext (by
    change (productComparison X Y).relation.comp (diagonal (product X Y)) = _
    rw [productComparison_relation, diagonal_idempotent]; rfl)
  inv_hom_id := RealizabilityObject.Hom.ext (by
    change (diagonal (product X Y)).comp (productComparison X Y).relation = _
    rw [productComparison_relation, diagonal_idempotent, product_diagonal]; rfl)

def embeddedProductIsLimit (X Y : Assembly.{u, v} p) :
    IsLimit (BinaryFan.mk (quotientMap (fst X Y)) (quotientMap (snd X Y))) := by
  let e := productComparisonIso X Y
  have he₁ : e.hom ≫ RealizabilityObject.productFst _ _ = quotientMap (fst X Y) :=
    RealizabilityObject.pairLift_fst _ _
  have he₂ : e.hom ≫ RealizabilityObject.productSnd _ _ = quotientMap (snd X Y) :=
    RealizabilityObject.pairLift_snd _ _
  have hi₁ : e.inv ≫ quotientMap (fst X Y) = RealizabilityObject.productFst _ _ := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    exact he₁.symm
  have hi₂ : e.inv ≫ quotientMap (snd X Y) = RealizabilityObject.productSnd _ _ := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    exact he₂.symm
  refine BinaryFan.IsLimit.mk _ (fun f g => RealizabilityObject.pairLift f g ≫ e.inv)
    (fun _ _ => by simp [Category.assoc, hi₁])
    (fun _ _ => by simp [Category.assoc, hi₂]) ?_
  intro _ f g h h₁ h₂
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  apply BinaryFan.IsLimit.hom_ext (RealizabilityObject.productIsLimit _ _)
  · change (h ≫ e.hom) ≫ RealizabilityObject.productFst _ _ =
      RealizabilityObject.pairLift f g ≫ RealizabilityObject.productFst _ _
    rw [Category.assoc, he₁, RealizabilityObject.pairLift_fst]
    exact h₁
  · change (h ≫ e.hom) ≫ RealizabilityObject.productSnd _ _ =
      RealizabilityObject.pairLift f g ≫ RealizabilityObject.productSnd _ _
    rw [Category.assoc, he₂, RealizabilityObject.pairLift_snd]
    exact h₂

instance (X Y : Assembly.{u, v} p) : PreservesLimit (pair X Y) (embedding (p := p)) :=
  preservesLimit_of_preserves_limit_cone (productIsLimit X Y)
    ((isLimitMapConeBinaryFanEquiv embedding _ _).symm (embeddedProductIsLimit X Y))

instance : PreservesLimitsOfShape (Discrete WalkingPair) (embedding (p := p)) where
  preservesLimit {K} := preservesLimit_of_iso_diagram embedding (diagramIsoPair K).symm

instance : PreservesLimit (Functor.empty.{0} (Assembly.{u, v} p)) (embedding (p := p)) :=
  preservesLimit_of_preserves_limit_cone (unitIsTerminal (p := p))
    ((isLimitMapConeEmptyConeEquiv embedding _).symm RealizabilityObject.terminalIsTerminal)

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) (embedding (p := p)) :=
  preservesLimitsOfShape_pempty_of_preservesTerminal embedding

abbrev equalizerFork {X Y : Assembly.{u, v} p} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (inclusion X (fun x => f x = g x)) (Hom.ext fun x => x.property)

def assemblyEqualizerIsLimit {X Y : Assembly.{u, v} p} (f g : X ⟶ Y) :
    IsLimit (equalizerFork f g) :=
  Fork.IsLimit.mk _
    (fun s => restrictLift _ s.ι (fun x => congrArg (fun k => k x) s.condition))
    (fun _ => Hom.ext fun _ => rfl)
    (fun _ _ h => Hom.ext fun x => Subtype.ext (congrArg (fun k => k x) h))

def embeddedEqualizerIsLimit {X Y : Assembly.{u, v} p} (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (quotientMap (equalizerFork f g).ι)
      (by
        change embedding.map (equalizerFork f g).ι ≫ embedding.map f =
          embedding.map (equalizerFork f g).ι ≫ embedding.map g
        rw [← embedding.map_comp, ← embedding.map_comp]
        exact congrArg embedding.map (equalizerFork f g).condition) :
      Fork (quotientMap f) (quotientMap g)) := by
  apply Fork.IsLimit.mk'
  intro s
  let hLift := exists_target_restrict s.ι (fun x => f x = g x)
    (equalizing_outputs s.ι f g s.condition)
  let k := Classical.choose hLift
  have hk := Classical.choose_spec hLift
  have : Mono (quotientMap (equalizerFork f g).ι) :=
    RealizabilityObject.mono_of_relational_kernel _ (graph_monic_kernel _ (by
      change Function.Injective (Subtype.val : restrict X (fun x => f x = g x) → X)
      exact Subtype.val_injective))
  exact ⟨k, hk, fun {m} hh => (cancel_mono (quotientMap (equalizerFork f g).ι)).mp
    (hh.trans hk.symm)⟩

instance {X Y : Assembly.{u, v} p} (f g : X ⟶ Y) :
    PreservesLimit (parallelPair f g) (embedding (p := p)) :=
  preservesLimit_of_preserves_limit_cone (assemblyEqualizerIsLimit f g)
    ((isLimitMapConeForkEquiv embedding _).symm (embeddedEqualizerIsLimit f g))

instance : PreservesLimitsOfShape WalkingParallelPair (embedding (p := p)) where
  preservesLimit {K} := preservesLimit_of_iso_diagram embedding (diagramIsoParallelPair K).symm

instance : PreservesFiniteProducts (embedding (p := p)) :=
  PreservesFiniteProducts.of_preserves_binary_and_terminal embedding

/-- Together with preservation of regular epis, this makes the embedding regular. -/
instance : PreservesFiniteLimits (embedding (p := p)) :=
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts embedding

end

end EffectiveTopos.Assembly
