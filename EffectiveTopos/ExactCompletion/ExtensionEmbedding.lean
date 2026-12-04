module

public import EffectiveTopos.ExactCompletion.ExtensionRegularEpis
public import Mathlib.CategoryTheory.Whiskering

/-!
# The extension agrees with the original functor on assemblies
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

def presentationToAssembly (B : Assembly.{u, v} p) :
    (assemblyPresentation (Assembly.quotientObject B)).base ⟶ B :=
  Assembly.embedding.preimage (assemblyPresentation (Assembly.quotientObject B)).quotient

theorem presentationToAssembly_map (B : Assembly.{u, v} p) :
    Assembly.quotientMap (presentationToAssembly B) =
      (assemblyPresentation (Assembly.quotientObject B)).quotient :=
  Assembly.embedding.map_preimage _

instance (B : Assembly.{u, v} p) : IsRegularEpi (presentationToAssembly B) := by
  have : IsRegularEpi (Assembly.quotientMap (presentationToAssembly B)) := by
    rw [presentationToAssembly_map]; infer_instance
  exact Assembly.reflect_regularEpi _

theorem presentationToAssembly_kernel (B : Assembly.{u, v} p) :
    IsKernelPair (presentationToAssembly B)
      (assemblyPresentation (Assembly.quotientObject B)).equivalence.left
      (assemblyPresentation (Assembly.quotientObject B)).equivalence.right := by
  apply IsPullback.of_map_of_faithful Assembly.embedding
  change IsKernelPair (Assembly.quotientMap (presentationToAssembly B)) _ _
  rw [presentationToAssembly_map]
  exact (assemblyPresentation (Assembly.quotientObject B)).kernelPair

def extensionEmbeddingComponent (B : Assembly.{u, v} p) :
    extensionObj F (Assembly.quotientObject B) ≅ F.obj B := by
  let hc := (interpretedPresentation F (Assembly.quotientObject B)).isCoequalizer
  let hd := IsKernelPair.toCoequalizer' ((presentationToAssembly_kernel B).map F)
  exact hc.coconePointUniqueUpToIso hd

theorem extensionEmbeddingComponent_fac (B : Assembly.{u, v} p) :
    extensionπ F (Assembly.quotientObject B) ≫ (extensionEmbeddingComponent F B).hom =
      F.map (presentationToAssembly B) :=
  (interpretedPresentation F (Assembly.quotientObject B)).isCoequalizer
    |>.comp_coconePointUniqueUpToIso_hom
      (IsKernelPair.toCoequalizer' ((presentationToAssembly_kernel B).map F))
      WalkingParallelPair.one

theorem extensionEmbeddingComponent_inv (B : Assembly.{u, v} p) :
    (extensionEmbeddingComponent F B).inv = extensionArrow F (𝟙 (Assembly.quotientObject B)) := by
  apply (cancel_epi (F.map (presentationToAssembly B))).mp
  have h := extensionArrow_fac_any F (𝟙 (Assembly.quotientObject B))
    (presentationToAssembly B) (𝟙 _) (by
      rw [presentationToAssembly_map, Category.comp_id]
      change _ = (𝟙 _) ≫ _
      rw [Category.id_comp])
  rw [F.map_id, Category.id_comp] at h
  have hi : F.map (presentationToAssembly B) ≫ (extensionEmbeddingComponent F B).inv =
      extensionπ F (Assembly.quotientObject B) := by
    apply (cancel_mono (extensionEmbeddingComponent F B).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, extensionEmbeddingComponent_fac]
  exact hi.trans h.symm

theorem extensionArrow_embedding {B C : Assembly.{u, v} p} (f : B ⟶ C) :
    extensionArrow F (Assembly.quotientMap f) ≫ (extensionEmbeddingComponent F C).hom =
      F.map f := by
  have h := extensionArrow_naturality F f (𝟙 (Assembly.quotientObject C))
  rw [Category.comp_id] at h
  rw [← h, Category.assoc, ← extensionEmbeddingComponent_inv]
  rw [Iso.inv_hom_id, Category.comp_id]

/-- The regular functor extension restricts to the given assembly functor. -/
def extensionEmbeddingIso : Assembly.embedding ⋙ extension F ≅ F :=
  NatIso.ofComponents (extensionEmbeddingComponent F) (by
    intro B C f
    apply (cancel_epi (extensionπ F (Assembly.quotientObject B))).mp
    change extensionπ F (Assembly.quotientObject B) ≫
        extensionMap F (Assembly.quotientMap f) ≫ (extensionEmbeddingComponent F C).hom = _
    rw [← Category.assoc, extensionMap_fac]
    have h := extensionArrow_naturality F (presentationToAssembly B) (Assembly.quotientMap f)
    rw [presentationToAssembly_map] at h
    rw [← h, Category.assoc, extensionArrow_embedding]
    rw [← Category.assoc, extensionEmbeddingComponent_fac])

end

end EffectiveTopos.RealizabilityObject
