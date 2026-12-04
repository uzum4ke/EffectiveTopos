module

public import EffectiveTopos.Topos.PresentationMaps

/-!
# Composition of maps induced by functions
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A} {X Y Z : Type v}

theorem graph_comp (f : X → Y) (g : Y → Z) :
    (graph (p := p) f).comp (graph g) = graph (g ∘ f) := by
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, hf, hg⟩
    exact ⟨a, by simp, (congrArg g hf).trans hg⟩
  · refine ⟨p.fanout p.identity p.identity, ?_⟩
    intro a xz h
    exact ⟨p.pair a a, by simp [p.app_fanout], f xz.1, a, a, rfl, rfl, h⟩

theorem reindex_mono {r s : Relation p X Y} (h : r ≤ s) (f : Z → X) (g : Z → Y) :
    r.reindex f g ≤ s.reindex f g := by
  induction r using Quotient.inductionOn
  induction s using Quotient.inductionOn
  exact h.reindex (fun xy : Z × Z => (f xy.1, g xy.2))

theorem reindex_reindex (r : Relation p X Y) {U V W : Type v}
    (f : U → X) (g : V → Y) (h : W → U) (k : W → V) :
    (r.reindex f g).reindex h k = r.reindex (f ∘ h) (g ∘ k) := by
  induction r using Quotient.inductionOn
  rfl

theorem tensor_reindex_pair (r : Relation p X X) (s : Relation p Y Y)
    (f : Z → X) (g : Z → Y) :
    (tensor r s).reindex (fun z => (f z, g z)) (fun z => (f z, g z)) =
      r.reindex f f ⊓ s.reindex g g := by
  induction r using Quotient.inductionOn
  induction s using Quotient.inductionOn
  rfl

end EffectiveTopos.Realizability.Relation

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {W X Y Z : RealizabilityObject.{u, v} p}

theorem function_respects_comp (f : X → Y) (g : Y → Z)
    (hf : X.equality ≤ Y.equality.reindex f f)
    (hg : Y.equality ≤ Z.equality.reindex g g) :
    X.equality ≤ Z.equality.reindex (g ∘ f) (g ∘ f) :=
  hf.trans ((Realizability.Relation.reindex_mono hg f f).trans_eq
    (Realizability.Relation.reindex_reindex _ _ _ _ _))

theorem ofFunction_comp (f : X → Y) (g : Y → Z)
    (hf : X.equality ≤ Y.equality.reindex f f)
    (hg : Y.equality ≤ Z.equality.reindex g g) :
    Hom.ofFunction f hf ≫ Hom.ofFunction g hg =
      Hom.ofFunction (g ∘ f) (function_respects_comp f g hf hg) := by
  symm
  apply Hom.eq_of_le
  change (X.equality.comp (Realizability.Relation.graph (g ∘ f))).comp Z.equality ≤
    ((X.equality.comp (Realizability.Relation.graph f)).comp Y.equality).comp
      ((Y.equality.comp (Realizability.Relation.graph g)).comp Z.equality)
  calc
    _ = ((X.equality.comp (Realizability.Relation.graph f)).comp
        (Realizability.Relation.graph g)).comp Z.equality := by
      rw [← Realizability.Relation.graph_comp]
      simp only [Realizability.Relation.comp_assoc]
    _ ≤ (((X.equality.comp (Realizability.Relation.graph f)).comp Y.equality).comp
        (Realizability.Relation.graph g)).comp Z.equality :=
      Realizability.Relation.comp_mono
        (Realizability.Relation.comp_mono (function_lower f hf) le_rfl) le_rfl
    _ = _ := by
      simp only [Realizability.Relation.comp_assoc]
      rw [← Realizability.Relation.comp_assoc Y.equality Y.equality, Y.idempotent]

theorem function_respects_pair (f : W → X) (g : W → Y)
    (hf : W.equality ≤ X.equality.reindex f f)
    (hg : W.equality ≤ Y.equality.reindex g g) :
    W.equality ≤ (product X Y).equality.reindex
      (fun w => (f w, g w)) (fun w => (f w, g w)) := by
  rw [show (product X Y).equality = Realizability.Relation.tensor X.equality Y.equality from rfl,
    Realizability.Relation.tensor_reindex_pair]
  exact le_inf hf hg

theorem ofFunction_pair (f : W → X) (g : W → Y)
    (hf : W.equality ≤ X.equality.reindex f f)
    (hg : W.equality ≤ Y.equality.reindex g g) :
    pairLift (Hom.ofFunction f hf) (Hom.ofFunction g hg) =
      Hom.ofFunction (fun w => (f w, g w)) (function_respects_pair f g hf hg) := by
  apply CategoryTheory.Limits.BinaryFan.IsLimit.hom_ext (productIsLimit X Y)
  · change pairLift _ _ ≫ productFst X Y = Hom.ofFunction _ _ ≫ productFst X Y
    rw [pairLift_fst]
    change _ = Hom.ofFunction _ _ ≫ Hom.ofFunction _ _
    rw [ofFunction_comp]
    rfl
  · change pairLift _ _ ≫ productSnd X Y = Hom.ofFunction _ _ ≫ productSnd X Y
    rw [pairLift_snd]
    change _ = Hom.ofFunction _ _ ≫ Hom.ofFunction _ _
    rw [ofFunction_comp]
    rfl

end EffectiveTopos.RealizabilityObject

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : Assembly.{u, v} p}

theorem function_respects (f : X ⟶ Y) :
    (diagonal X) ≤ (diagonal Y).reindex f f := by
  obtain ⟨r, hr⟩ := f.tracked
  refine ⟨r, ?_⟩
  rintro a ⟨x, x'⟩ ⟨hxx, ha⟩
  obtain ⟨b, hb, hby⟩ := hr a x ha
  exact ⟨b, hb, congrArg f hxx, hby⟩

theorem diagonal_comp_graph (f : X ⟶ Y) :
    (diagonal X).comp (Realizability.Relation.graph f) = graph f := by
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨x, y⟩ ⟨x', a, b, rfl, ⟨hx, ha⟩, hfy⟩
    exact ⟨a, by simp, (congrArg f hx).trans hfy, ha⟩
  · refine ⟨p.fanout p.identity (p.kApply p.k), ?_⟩
    rintro a ⟨x, y⟩ ⟨hxy, ha⟩
    exact ⟨p.pair a p.k, by simp [p.app_fanout], x, a, p.k, rfl, ⟨rfl, ha⟩, hxy⟩

theorem quotientMap_eq_ofFunction (f : X ⟶ Y) : quotientMap f =
    RealizabilityObject.Hom.ofFunction f (function_respects f) := by
  apply RealizabilityObject.Hom.ext
  change graph f = ((diagonal X).comp (Realizability.Relation.graph f)).comp (diagonal Y)
  rw [diagonal_comp_graph]
  exact (quotientMap f).right.symm

namespace InternalEquivalence

theorem projection_eq_ofFunction (R : InternalEquivalence X) : R.projection =
    RealizabilityObject.Hom.ofFunction (X := quotientObject X) (Y := R.quotient) (id : X → X)
      (by
        change diagonal X ≤ R.relation.reindex id id
        rw [Realizability.Relation.reindex_id]
        exact R.relation_reflexive) := by
  apply RealizabilityObject.Hom.ext
  change R.relation = ((diagonal X).comp (Realizability.Relation.graph id)).comp R.relation
  rw [Realizability.Relation.graph_id, Realizability.Relation.comp_identity, R.relation_left]

end InternalEquivalence

end EffectiveTopos.Assembly
