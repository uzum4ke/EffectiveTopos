module

public import EffectiveTopos.ExactCompletion.ExtensionPullbacks
public import EffectiveTopos.ExactCompletion.NaturalDescent
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# The exact/regular completion universal property

Every regular functor from assemblies into an arbitrary exact category has
a regular extension. Restriction is a bijection on natural transformations,
so extensions are unique up to a unique compatible natural isomorphism.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

instance : ExactCategory (RealizabilityObject.{u, v} p) where
  effective e := ⟨RealizabilityObject.effectiveEquivalenceRelation e⟩

instance : IsRegularFunctor (Assembly.embedding (p := p) :
    Assembly.{u, v} p ⥤ RealizabilityObject.{u, v} p) where
  map_regularEpi f := by intro hf; infer_instance

namespace RealizabilityObject

variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

instance : PreservesLimit (Functor.empty.{0} (RealizabilityObject.{u, v} p))
    (extension F) := by
  let h : IsTerminal (F.obj (Assembly.unit p)) :=
    (isLimitMapConeEmptyConeEquiv F _) (isLimitOfPreserves F (Assembly.unitIsTerminal (p := p)))
  let h' : IsTerminal ((extension F).obj (terminalObject p)) :=
    h.ofIso (extensionEmbeddingComponent F (Assembly.unit p)).symm
  exact preservesLimit_of_preserves_limit_cone terminalIsTerminal
    ((isLimitMapConeEmptyConeEquiv (extension F) _).symm h')

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) (extension F) :=
  preservesLimitsOfShape_pempty_of_preservesTerminal (extension F)

instance : PreservesFiniteLimits (extension F) :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks (extension F)

/-- The extension preserves finite limits and regular epimorphisms. -/
instance : IsRegularFunctor (extension F) where
  map_regularEpi f := by intro hf; infer_instance

/-- Existence of the regular extension into any exact category. -/
theorem regular_extension_exists :
    ∃ G : RealizabilityObject.{u, v} p ⥤ D,
      IsRegularFunctor G ∧ Nonempty (Assembly.embedding ⋙ G ≅ F) :=
  ⟨extension F, inferInstance, ⟨extensionEmbeddingIso F⟩⟩

variable {G H : RealizabilityObject.{u, v} p ⥤ D}
variable [IsRegularFunctor G] [IsRegularFunctor H]

/-- An isomorphism on assemblies descends to an isomorphism of regular functors. -/
def descendNatIso (e : Assembly.embedding ⋙ G ≅ Assembly.embedding ⋙ H) : G ≅ H where
  hom := descendNatTrans e.hom
  inv := descendNatTrans e.inv
  hom_inv_id := natTrans_ext_assembly _ _ (by
    intro B
    change (descendNatTrans e.hom).app (Assembly.quotientObject B) ≫
      (descendNatTrans e.inv).app (Assembly.quotientObject B) = 𝟙 _
    rw [descendNatTrans_restrict, descendNatTrans_restrict]
    exact e.hom_inv_id_app B)
  inv_hom_id := natTrans_ext_assembly _ _ (by
    intro B
    change (descendNatTrans e.inv).app (Assembly.quotientObject B) ≫
      (descendNatTrans e.hom).app (Assembly.quotientObject B) = 𝟙 _
    rw [descendNatTrans_restrict, descendNatTrans_restrict]
    exact e.inv_hom_id_app B)

/-- Uniqueness of regular extensions, with the given comparison on assemblies. -/
def regularExtensionIso (e : Assembly.embedding ⋙ G ≅ F) : G ≅ extension F :=
  descendNatIso (e ≪≫ (extensionEmbeddingIso F).symm)

theorem regularExtensionIso_compatible (e : Assembly.embedding ⋙ G ≅ F)
    (B : Assembly.{u, v} p) :
    (regularExtensionIso F e).hom.app (Assembly.quotientObject B) ≫
      (extensionEmbeddingIso F).hom.app B = e.hom.app B := by
  change (descendNatTrans _).app (Assembly.quotientObject B) ≫ _ = _
  rw [descendNatTrans_restrict]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- The compatible comparison is unique, rather than merely existing. -/
theorem regularExtensionIso_unique (e : Assembly.embedding ⋙ G ≅ F)
    (i : G ≅ extension F)
    (hi : ∀ B : Assembly.{u, v} p, i.hom.app (Assembly.quotientObject B) ≫
      (extensionEmbeddingIso F).hom.app B = e.hom.app B) : i = regularExtensionIso F e := by
  apply Iso.ext
  apply natTrans_ext_assembly
  intro B
  apply (cancel_mono ((extensionEmbeddingIso F).hom.app B)).mp
  exact (hi B).trans (regularExtensionIso_compatible F e B).symm

end

end RealizabilityObject

end EffectiveTopos
