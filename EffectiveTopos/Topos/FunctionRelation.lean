module

public import EffectiveTopos.Topos.Projective
public import EffectiveTopos.Computability.Abstraction

/-!
# Extensional function presentations

A function realizer uniformly sends witnesses of the source equivalence
relation to witnesses of the target equivalence relation. Unsupported
functions remain outside the partial equivalence relation.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : Assembly.{u, v} p}

def FunctionRelation (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    Predicate (A := A) ((X → Y) × (X → Y)) :=
  fun r fg => ∀ a w, R.witnesses.realizes a w →
    ∃ b, b ∈ p.app r a ∧ S.predicate b (fg.1 (R.left w), fg.2 (R.right w))

theorem functionRelation_symmetric (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    Entails p (fun r fg => R.FunctionRelation S r (fg.2, fg.1)) (R.FunctionRelation S) := by
  obtain ⟨rS, hrS⟩ := R.laws.s.tracked
  obtain ⟨sS, hsS⟩ := S.laws.s.tracked
  let body : PartialCombinatoryAlgebra.Term A (Fin 2) :=
    .app (.atom sS) (.app (.var 0) (.app (.atom rS) (.var 1)))
  refine ⟨p.lambda₂ body, fun r ⟨f, g⟩ h => ⟨p.lambda₂At body r, by simp, ?_⟩⟩
  intro a w ha
  obtain ⟨b, hb, hbR⟩ := hrS a w ha
  obtain ⟨c, hc, z, hcz, hz₁, hz₂⟩ := h b (R.laws.s w) hbR
  obtain ⟨d, hd, hdS⟩ := hsS c z hcz
  have hR₁ : R.left (R.laws.s w) = R.right w :=
    congrArg (fun f => f w) R.laws.symmetry₁
  have hR₂ : R.right (R.laws.s w) = R.left w :=
    congrArg (fun f => f w) R.laws.symmetry₂
  refine ⟨d, ?_, S.laws.s z, hdS, ?_, ?_⟩
  · simp only [p.app_lambda₂At, body, PartialCombinatoryAlgebra.evaluate, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Part.bind_some]
    exact Part.mem_bind (Part.mem_bind hb hc) hd
  · exact (congrArg (fun f => f z) S.laws.symmetry₁).trans
      (hz₂.trans (congrArg f hR₂))
  · exact (congrArg (fun f => f z) S.laws.symmetry₂).trans
      (hz₁.trans (congrArg g hR₁))

theorem functionRelation_transitive (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    Entails p (Realizability.Relation.compPred (p := p)
      (R.FunctionRelation S) (R.FunctionRelation S))
      (R.FunctionRelation S) := by
  obtain ⟨diag, hdiag⟩ := (R.right ≫ R.laws.r).tracked
  obtain ⟨trans, htrans⟩ := S.transMap.tracked
  let paramTerm : PartialCombinatoryAlgebra.Term A (Fin 2) := .var 0
  let inputTerm : PartialCombinatoryAlgebra.Term A (Fin 2) := .var 1
  let firstRun : PartialCombinatoryAlgebra.Term A (Fin 2) :=
    .app (.app (.atom p.first) paramTerm) inputTerm
  let secondRun : PartialCombinatoryAlgebra.Term A (Fin 2) :=
    .app (.app (.atom p.second) paramTerm) (.app (.atom diag) inputTerm)
  let body := PartialCombinatoryAlgebra.Term.app (.atom trans)
    (PartialCombinatoryAlgebra.Term.pair p firstRun secondRun)
  refine ⟨p.lambda₂ body, ?_⟩
  rintro _ ⟨f, h⟩ ⟨g, r, s, rfl, hr, hs⟩
  refine ⟨p.lambda₂At body (p.pair r s), by simp, ?_⟩
  intro a w ha
  obtain ⟨b, hb, z, hbz, hz₁, hz₂⟩ := hr a w ha
  obtain ⟨d, hd, hdR⟩ := hdiag a w ha
  obtain ⟨c, hc, z', hcz, hz'₁, hz'₂⟩ := hs d (R.laws.r (R.right w)) hdR
  have hR₁ : R.left (R.laws.r (R.right w)) = R.right w :=
    congrArg (fun f => f (R.right w)) R.laws.reflexivity₁
  have hR₂ : R.right (R.laws.r (R.right w)) = R.right w :=
    congrArg (fun f => f (R.right w)) R.laws.reflexivity₂
  let zz' : fiber S.right S.left :=
    ⟨(z, z'), hz₂.trans ((congrArg g hR₁).symm.trans hz'₁.symm)⟩
  obtain ⟨e, he, heS⟩ := htrans (p.pair b c) zz' ⟨b, c, rfl, hbz, hcz⟩
  refine ⟨e, ?_, S.transMap zz', heS, (S.transMap_left zz').trans hz₁,
    (S.transMap_right zz').trans (hz'₂.trans (congrArg h hR₂))⟩
  have hrun₁ : b ∈ p.evaluate
      (Function.update (Function.update (fun _ => p.k) 0 (p.pair r s)) 1 a) firstRun := by
    simpa [firstRun, paramTerm, inputTerm, PartialCombinatoryAlgebra.evaluate] using hb
  have hrun₂ : c ∈ p.evaluate
      (Function.update (Function.update (fun _ => p.k) 0 (p.pair r s)) 1 a) secondRun := by
    simp only [secondRun, paramTerm, inputTerm, PartialCombinatoryAlgebra.evaluate,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      p.second_pair, Part.bind_some]
    exact Part.mem_bind hd hc
  rw [p.app_lambda₂At]
  simp only [body, PartialCombinatoryAlgebra.evaluate, Part.bind_some, p.evaluate_pair]
  exact Part.mem_bind (Part.mem_bind hrun₁ (Part.mem_map _ hrun₂)) he

noncomputable abbrev functionObject (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    RealizabilityObject.{u, v} p where
  Carrier := X → Y
  equality := Realizability.Relation.mk (R.FunctionRelation S)
  symmetric := Quotient.sound ⟨R.functionRelation_symmetric S,
    (R.functionRelation_symmetric S).reindex (fun fg : (X → Y) × (X → Y) => (fg.2, fg.1))⟩
  idempotent := Realizability.Relation.idempotent_of_symmetric_transitive _
    (Quotient.sound ⟨R.functionRelation_symmetric S,
      (R.functionRelation_symmetric S).reindex (fun fg : (X → Y) × (X → Y) => (fg.2, fg.1))⟩)
    (R.functionRelation_transitive S)

theorem evaluation_respects (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    (RealizabilityObject.product (R.functionObject S) R.quotient).equality ≤
      S.quotient.equality.reindex (fun fx => fx.1 fx.2) (fun fx => fx.1 fx.2) := by
  refine ⟨p.sApply p.first p.second, ?_⟩
  rintro _ ⟨⟨f, x⟩, ⟨g, y⟩⟩ ⟨r, a, rfl, hr, w, ha, hx, hy⟩
  obtain ⟨b, hb, hS⟩ := hr a w ha
  refine ⟨b, by simpa only [p.app_sApply, p.first_pair, p.second_pair, Part.bind_some] using hb, ?_⟩
  change S.predicate b (f x, g y)
  simpa only [hx, hy] using hS

noncomputable def evaluation (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    RealizabilityObject.product (R.functionObject S) R.quotient ⟶ S.quotient :=
  RealizabilityObject.Hom.ofFunction (fun fx => fx.1 fx.2) (R.evaluation_respects S)

end EffectiveTopos.Assembly.InternalEquivalence
