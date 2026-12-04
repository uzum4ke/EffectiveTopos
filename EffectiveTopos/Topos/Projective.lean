module

public import EffectiveTopos.ExactCompletion.Universal
public import EffectiveTopos.Assemblies.Partitioned

/-!
# Partitioned projective presentations

The embedded partitioned assemblies are projective for regular epimorphisms.
Every object has an effective presentation whose base is partitioned.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem exists_lift_of_partitioned {P : Assembly.{u, v} p} [Assembly.IsPartitioned P]
    {X Y : RealizabilityObject.{u, v} p} (e : X ⟶ Y) [IsRegularEpi e]
    (f : Assembly.quotientObject P ⟶ Y) :
    ∃ g : Assembly.quotientObject P ⟶ X, g ≫ e = f := by
  let c := assemblyCover (pullback e f)
  let b := c.map ≫ pullback.snd e f
  have : IsRegularEpi b := by dsimp [b]; infer_instance
  let B := Assembly.embedding.preimage b
  have hB : Assembly.quotientMap B = b := Assembly.embedding.map_preimage _
  have : IsRegularEpi (Assembly.quotientMap B) := by rw [hB]; infer_instance
  have : IsRegularEpi B := Assembly.reflect_regularEpi B
  obtain ⟨s, hs⟩ := Assembly.exists_lift_of_partitioned B
    (Assembly.cover_of_isRegularEpi B) (𝟙 P)
  have hsb : Assembly.quotientMap s ≫ b = 𝟙 (Assembly.quotientObject P) := by
    rw [← hB]
    exact (map_fac Assembly.embedding s B (𝟙 P) hs).trans (Assembly.embedding.map_id P)
  refine ⟨Assembly.quotientMap s ≫ c.map ≫ pullback.fst e f, ?_⟩
  calc
    _ = (Assembly.quotientMap s ≫ b) ≫ f := by
      simp only [b, Category.assoc, pullback.condition]
    _ = f := by rw [hsb, Category.id_comp]

structure PartitionedPresentation (X : RealizabilityObject.{u, v} p)
    extends AssemblyPresentation X where
  partitioned : Assembly.IsPartitioned base

attribute [instance] PartitionedPresentation.partitioned

theorem exists_partitionedPresentation (X : RealizabilityObject.{u, max u v} p) :
    Nonempty (PartitionedPresentation X) := by
  let c := assemblyCover X
  let P := Assembly.partitionedCover c.source
  let q : Assembly.quotientObject P ⟶ X :=
    Assembly.quotientMap (Assembly.partitionedπ c.source) ≫ c.map
  have : IsRegularEpi (Assembly.quotientMap (Assembly.partitionedπ c.source)) := by
    change IsRegularEpi (Assembly.embedding.map (Assembly.partitionedπ c.source))
    infer_instance
  have : IsRegularEpi q := by dsimp [q]; infer_instance
  let K := assemblyPullback q q
  exact ⟨{
    base := P
    equivalence := ⟨K.source, K.left, K.right,
      Assembly.equivalenceOfKernelPair q K.left K.right K.isPullback⟩
    quotient := q
    regularEpi := inferInstance
    kernelPair := K.isPullback
    partitioned := inferInstance }⟩

noncomputable def partitionedPresentation (X : RealizabilityObject.{u, max u v} p) :
    PartitionedPresentation X := Classical.choice (exists_partitionedPresentation X)

noncomputable def presentationQuotientIso {X : RealizabilityObject.{u, v} p}
    (P : AssemblyPresentation X) : P.equivalence.quotient ≅ X :=
  P.equivalence.quotientIsColimit.coconePointUniqueUpToIso
    (IsKernelPair.toCoequalizer' P.kernelPair)

theorem presentationQuotientIso_fac {X : RealizabilityObject.{u, v} p}
    (P : AssemblyPresentation X) :
    P.equivalence.projection ≫ (presentationQuotientIso P).hom = P.quotient :=
  P.equivalence.quotientIsColimit.comp_coconePointUniqueUpToIso_hom
    (IsKernelPair.toCoequalizer' P.kernelPair) WalkingParallelPair.one

end EffectiveTopos.RealizabilityObject
