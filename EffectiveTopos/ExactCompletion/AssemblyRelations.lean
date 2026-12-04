module

public import EffectiveTopos.ExactCompletion.Quotients
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# Quotients of internal equivalence relations in assemblies

An internal relation retains its own assembly of witnesses. Its reflexivity,
symmetry and transitivity maps become uniform entailments of realizability
predicates. The associated projection is a categorical coequalizer.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

/-- An internal equivalence relation on an assembly, using mathlib's definition. -/
structure InternalEquivalence (X : Assembly.{u, v} p) where
  witnesses : Assembly.{u, v} p
  left : witnesses ⟶ X
  right : witnesses ⟶ X
  laws : CategoryTheory.EquivalenceRelation left right

namespace InternalEquivalence

variable {X : Assembly.{u, v} p} (E : InternalEquivalence X)

noncomputable section

def transMap : fiber E.right E.left ⟶ E.witnesses :=
  PullbackCone.IsLimit.lift E.laws.isLimit (fiberFst E.right E.left)
    (fiberSnd E.right E.left) (fiber_condition E.right E.left) ≫ E.laws.t

theorem transMap_left (r : fiber E.right E.left) :
    E.left (E.transMap r) = E.left r.val.1 := by
  have h : E.transMap ≫ E.left = fiberFst E.right E.left ≫ E.left := by
    rw [transMap, Category.assoc, E.laws.transitivity₁, ← Category.assoc,
      PullbackCone.IsLimit.lift_fst]
  exact congrArg (fun f => f r) h

theorem transMap_right (r : fiber E.right E.left) :
    E.right (E.transMap r) = E.right r.val.2 := by
  have h : E.transMap ≫ E.right = fiberSnd E.right E.left ≫ E.right := by
    rw [transMap, Category.assoc, E.laws.transitivity₂, ← Category.assoc,
      PullbackCone.IsLimit.lift_snd]
  exact congrArg (fun f => f r) h

def predicate : Predicate (A := A) (X × X) :=
  fun a xy => ∃ r, E.witnesses.realizes a r ∧ E.left r = xy.1 ∧ E.right r = xy.2

def relation : Realizability.Relation p X X := Realizability.Relation.mk E.predicate

theorem relation_symmetric : E.relation.dagger = E.relation := by
  obtain ⟨s, hs⟩ := E.laws.s.tracked
  apply Quotient.sound
  constructor
  all_goals
    refine ⟨s, ?_⟩
    rintro a ⟨x, y⟩ ⟨r, ha, hl, hr⟩
    obtain ⟨b, hb, hbs⟩ := hs a r ha
    exact ⟨b, hb, E.laws.s r, hbs,
      (congrArg (fun f => f r) E.laws.symmetry₁).trans hr,
      (congrArg (fun f => f r) E.laws.symmetry₂).trans hl⟩

theorem relation_idempotent : E.relation.comp E.relation = E.relation := by
  obtain ⟨t, ht⟩ := E.transMap.tracked
  obtain ⟨l, hl⟩ := E.left.tracked
  obtain ⟨rflCode, hrfl⟩ := E.laws.r.tracked
  apply Quotient.sound
  constructor
  · refine ⟨t, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, ⟨r, ha, hx, hy⟩, ⟨s, hb, hy', hz⟩⟩
    let rs : fiber E.right E.left := ⟨(r, s), hy.trans hy'.symm⟩
    obtain ⟨c, hc, hct⟩ := ht (p.pair a b) rs ⟨a, b, rfl, ha, hb⟩
    exact ⟨c, hc, E.transMap rs, hct,
      (E.transMap_left rs).trans hx, (E.transMap_right rs).trans hz⟩
  · refine ⟨p.fanout (p.compose rflCode l) p.identity, ?_⟩
    rintro a ⟨x, z⟩ ⟨r, ha, hx, hz⟩
    obtain ⟨b, hb, hbx⟩ := hl a r ha
    obtain ⟨c, hc, hcr⟩ := hrfl b (E.left r) hbx
    refine ⟨p.pair c a, ?_, x, c, a, rfl, ?_, r, ha, hx, hz⟩
    · rw [p.app_fanout, p.app_identity]
      apply Part.mem_bind_iff.mpr
      exact ⟨c, by rw [p.app_compose]; exact Part.mem_bind hb hc, by simp⟩
    · exact ⟨E.laws.r (E.left r), hcr,
        (congrArg (fun f => f (E.left r)) E.laws.reflexivity₁).trans hx,
        (congrArg (fun f => f (E.left r)) E.laws.reflexivity₂).trans hx⟩

theorem relation_left : (diagonal X).comp E.relation = E.relation := by
  obtain ⟨l, hl⟩ := E.left.tracked
  apply Quotient.sound
  constructor
  · refine ⟨p.second, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, ⟨hxy, _⟩, r, hb, hy, hz⟩
    exact ⟨b, by simp, r, hb, hy.trans hxy.symm, hz⟩
  · refine ⟨p.fanout l p.identity, ?_⟩
    rintro a ⟨x, z⟩ ⟨r, ha, hx, hz⟩
    obtain ⟨b, hb, hbx⟩ := hl a r ha
    refine ⟨p.pair b a, ?_, x, b, a, rfl, ⟨rfl, hx ▸ hbx⟩, r, ha, hx, hz⟩
    rw [p.app_fanout, p.app_identity]
    exact Part.mem_bind hb (by simp)

theorem relation_right : E.relation.comp (diagonal X) = E.relation := by
  have h := congrArg Realizability.Relation.dagger E.relation_left
  simpa only [Realizability.Relation.dagger_comp, diagonal_symmetric, E.relation_symmetric]
    using h

theorem relation_reflexive : diagonal X ≤ E.relation := by
  obtain ⟨r, hr⟩ := E.laws.r.tracked
  refine ⟨r, ?_⟩
  rintro a ⟨x, y⟩ ⟨hxy, hx⟩
  obtain ⟨b, hb, hbr⟩ := hr a x hx
  exact ⟨b, hb, E.laws.r x, hbr,
    congrArg (fun f => f x) E.laws.reflexivity₁,
    (congrArg (fun f => f x) E.laws.reflexivity₂).trans hxy⟩

def congruence : RealizabilityObject.Congruence (quotientObject X) where
  relation := E.relation
  symmetric := E.relation_symmetric
  idempotent := E.relation_idempotent
  left := E.relation_left
  right := E.relation_right
  reflexive := E.relation_reflexive

abbrev quotient : RealizabilityObject.{u, v} p := E.congruence.quotient

def projection : quotientObject X ⟶ E.quotient := E.congruence.projection

theorem condition : quotientMap E.left ≫ E.projection = quotientMap E.right ≫ E.projection := by
  obtain ⟨s, hs⟩ := E.laws.s.tracked
  obtain ⟨t, ht⟩ := E.transMap.tracked
  apply RealizabilityObject.Hom.eq_of_le
  refine ⟨p.fanout p.first
    (p.compose t (p.fanout (p.compose s p.first) p.second)), ?_⟩
  rintro _ ⟨r, y⟩ ⟨x, a, b, rfl, ⟨hlx, ha⟩, r', hb, hl', hr'⟩
  obtain ⟨c, hc, hcs⟩ := hs a r ha
  let rs : fiber E.right E.left :=
    ⟨(E.laws.s r, r'), (congrArg (fun f => f r) E.laws.symmetry₂).trans
      (hlx.trans hl'.symm)⟩
  obtain ⟨d, hd, hdt⟩ := ht (p.pair c b) rs ⟨c, b, rfl, hcs, hb⟩
  refine ⟨p.pair a d, ?_, E.right r, a, d, rfl, ⟨rfl, ha⟩, E.transMap rs,
    hdt, (E.transMap_left rs).trans (congrArg (fun f => f r) E.laws.symmetry₁),
    (E.transMap_right rs).trans hr'⟩
  have hpair : p.pair c b ∈
      p.app (p.fanout (p.compose s p.first) p.second) (p.pair a b) := by
    simp only [p.app_fanout, p.app_compose, p.first_pair, p.second_pair, Part.bind_some]
    exact Part.mem_bind hc (by simp)
  rw [p.app_fanout, p.first_pair, Part.bind_some]
  apply Part.mem_map
  rw [p.app_compose]
  exact Part.mem_bind hpair hd

theorem saturated {Y : RealizabilityObject.{u, v} p} (f : quotientObject X ⟶ Y)
    (hf : quotientMap E.left ≫ f = quotientMap E.right ≫ f) :
    E.relation.comp f.relation = f.relation := by
  apply le_antisymm
  · have he := congrArg RealizabilityObject.Hom.relation hf
    rcases f with ⟨F, hL, hR, hT, hS⟩
    induction F using Quotient.inductionOn with | _ P => ?_
    obtain ⟨r, hr⟩ := (Quotient.eq.mp he).2
    refine ⟨p.compose p.second r, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, ⟨w, ha, hx, hy⟩, hb⟩
    obtain ⟨_, hn, x', c, d, rfl, ⟨hl, _⟩, hd⟩ :=
      hr (p.pair a b) (w, z) ⟨y, a, b, rfl, ⟨hy, ha⟩, hb⟩
    refine ⟨d, ?_, ?_⟩
    · rw [p.app_compose]
      exact Part.mem_bind hn (by simp)
    · exact congrArg (fun x' => P d (x', z)) (hl.symm.trans hx) ▸ hd
  · calc
      f.relation = (diagonal X).comp f.relation := f.left.symm
      _ ≤ E.relation.comp f.relation :=
        Realizability.Relation.comp_mono E.relation_reflexive le_rfl

/-- The quotient projection coequalizes the embedded internal relation, universally. -/
def quotientIsColimit : IsColimit (Cofork.ofπ E.projection E.condition) :=
  Cofork.IsColimit.mk _
    (fun s => E.congruence.desc s.π (E.saturated s.π s.condition))
    (fun _ => E.congruence.projection_desc _ _)
    (fun _ _ h => (cancel_epi E.congruence.projection).mp
      (h.trans (E.congruence.projection_desc _ _).symm))

instance : IsRegularEpi E.projection :=
  isRegularEpi_of_regularEpi (Cofork.IsColimit.regularEpi E.quotientIsColimit)

end

end InternalEquivalence

end EffectiveTopos.Assembly
