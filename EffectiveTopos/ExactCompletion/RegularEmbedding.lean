module

public import EffectiveTopos.ExactCompletion.AssemblyRelations
public import EffectiveTopos.ExactCompletion.Kernel

/-!
# The embedding preserves regular epimorphisms

A uniform cover has full relational image. Its embedded graph is the quotient
of its embedded kernel pair, and hence is a regular epimorphism.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

def kernelEquivalence {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : InternalEquivalence X where
  witnesses := fiber f f
  left := fiberFst f f
  right := fiberSnd f f
  laws := IsKernelPair.equivalenceRelation f (fiberFst f f) (fiberSnd f f)
    (fiberIsLimit _ _) (fiberIsPullback f f)

theorem kernelEquivalence_relation {X Y : Assembly.{u, v} p} (f : X ⟶ Y) :
    (kernelEquivalence f).relation = (graph f).comp (graph f).dagger := by
  apply Quotient.sound
  constructor
  · apply Entails.of_imp
    rintro a ⟨x, x'⟩ ⟨r, hr, hl, hr'⟩
    change r.val.1 = x at hl
    change r.val.2 = x' at hr'
    rcases hr with ⟨b, c, he, hb, hc⟩
    refine ⟨f x, b, c, he, ⟨rfl, hl ▸ hb⟩, ?_⟩
    exact ⟨(congrArg f hr'.symm).trans (r.property.symm.trans (congrArg f hl)), hr' ▸ hc⟩
  · apply Entails.of_imp
    rintro a ⟨x, x'⟩ ⟨y, b, c, he, ⟨hx, hb⟩, ⟨hx', hc⟩⟩
    exact ⟨⟨(x, x'), hx.trans hx'.symm⟩, ⟨b, c, he, hb, hc⟩, rfl, rfl⟩

theorem graph_full_image {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) :
    (graph f).dagger.comp (graph f) = diagonal Y := by
  apply le_antisymm (quotientMap f).single
  obtain ⟨r, hr⟩ := hf
  refine ⟨p.compose (p.fanout p.identity p.identity) r, ?_⟩
  rintro b ⟨y, y'⟩ ⟨hyy, hy⟩
  obtain ⟨x, a, hx, ha, hax⟩ := hr b y hy
  refine ⟨p.pair a a, ?_, x, a, a, rfl, ⟨hx, hax⟩, hx.trans hyy, hax⟩
  rw [p.app_compose]
  exact Part.mem_bind ha (by simp [p.app_fanout])

/-- The quotient of a cover's internal kernel relation is its target assembly. -/
def coverQuotientIso {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) :
    (kernelEquivalence f).quotient ≅ quotientObject Y :=
  (kernelEquivalence f).congruence.isoOfRelationEq
    (RealizabilityObject.kernelCongruence (quotientMap f)) (kernelEquivalence_relation f) ≪≫
  RealizabilityObject.kernelComparisonIso (quotientMap f) (graph_full_image f hf)

theorem coverQuotientIso_fac {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) :
    (kernelEquivalence f).projection ≫ (coverQuotientIso f hf).hom = quotientMap f := by
  apply RealizabilityObject.Hom.ext
  change (kernelEquivalence f).relation.comp
    ((kernelEquivalence f).relation.comp (graph f)) = graph f
  rw [← Realizability.Relation.comp_assoc,
    (kernelEquivalence f).relation_idempotent, kernelEquivalence_relation]
  exact RealizabilityObject.kernel_saturated (quotientMap f)

instance {X Y : Assembly.{u, v} p} (f : X ⟶ Y) [IsRegularEpi f] :
    IsRegularEpi ((embedding (p := p)).map f) := by
  let e := coverQuotientIso f (cover_of_isRegularEpi f)
  exact isRegularEpi_of_regularEpi (RegularEpi.ofArrowIso
    (Arrow.isoMk (f := Arrow.mk (kernelEquivalence f).projection)
      (g := Arrow.mk (quotientMap f)) (Iso.refl _) e
      (by simpa [e] using (coverQuotientIso_fac f (cover_of_isRegularEpi f)).symm))
    (IsRegularEpi.getStruct (kernelEquivalence f).projection))

end

end EffectiveTopos.Assembly
