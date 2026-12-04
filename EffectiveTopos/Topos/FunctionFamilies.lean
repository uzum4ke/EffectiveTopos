module

public import EffectiveTopos.Topos.SupportMaps

/-!
# Uniform families of extensional functions
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory
open RealizabilityObject

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z U : Assembly.{u, v} p}

noncomputable def functionPrograms (R : InternalEquivalence X) (S : InternalEquivalence Y) :
    EqualityPrograms (R.functionObject S) :=
  EqualityPrograms.ofPredicate (R.functionObject S) (R.FunctionRelation S) rfl

structure FunctionFamily (R : InternalEquivalence X) (S : InternalEquivalence Y)
    (Z : Assembly.{u, v} p) where
  value : Z → X → Y
  code : A
  certified : ∀ a z, Z.realizes a z → ∃ r, r ∈ p.app code a ∧
    R.FunctionRelation S r (value z, value z)

namespace FunctionFamily

variable {R : InternalEquivalence X} {S : InternalEquivalence Y}

noncomputable def map (F : FunctionFamily R S Z) : quotientObject Z ⟶ R.functionObject S :=
  mapOfSupport (R.functionPrograms S) F.value F.code F.certified

noncomputable def eval (F : FunctionFamily R S Z) : product Z X ⟶ Y where
  toFun zx := F.value zx.1 zx.2
  tracked := by
    obtain ⟨dR, hdR⟩ := R.laws.r.tracked
    obtain ⟨lS, hlS⟩ := S.left.tracked
    refine ⟨p.compose lS (p.sApply (p.compose F.code p.first) (p.compose dR p.second)), ?_⟩
    rintro _ ⟨z, x⟩ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨r, hr, hrF⟩ := F.certified a z ha
    obtain ⟨c, hc, hcR⟩ := hdR b x hb
    obtain ⟨d, hd, w, hdS, hw₁, _⟩ := hrF c (R.laws.r x) hcR
    obtain ⟨e, he, heY⟩ := hlS d w hdS
    have hw : S.left w = F.value z x := hw₁.trans
      (congrArg (F.value z) (congrArg (fun k => k x) R.laws.reflexivity₁))
    refine ⟨e, ?_, ?_⟩
    swap
    · exact congrArg (fun y => Y.realizes e y) hw ▸ heY
    have hr' : r ∈ p.app (p.compose F.code p.first) (p.pair a b) := by
      simpa only [p.app_compose, p.first_pair, Part.bind_some] using hr
    have hc' : c ∈ p.app (p.compose dR p.second) (p.pair a b) := by
      simpa only [p.app_compose, p.second_pair, Part.bind_some] using hc
    rw [p.app_compose]
    apply Part.mem_bind _ he
    rw [p.app_sApply]
    exact Part.mem_bind hr' (Part.mem_bind hc' hd)

theorem beta (F : FunctionFamily R S Z) :
    RealizabilityObject.pairLift (quotientMap (fst Z X) ≫ F.map)
      (quotientMap (snd Z X) ≫ R.projection) ≫ R.evaluation S =
        quotientMap F.eval ≫ S.projection := by
  simp only [map, mapOfSupport, quotientMap_eq_ofFunction, projection_eq_ofFunction,
    RealizabilityObject.ofFunction_comp, RealizabilityObject.ofFunction_pair, evaluation]
  rfl

noncomputable def precomp (F : FunctionFamily R S Z) (l : U ⟶ Z) :
    FunctionFamily R S U := by
  let r := Classical.choose l.tracked
  have hr := Classical.choose_spec l.tracked
  exact {
    value u := F.value (l u)
    code := p.compose F.code r
    certified := by
      intro a u ha
      obtain ⟨b, hb, hbZ⟩ := hr a u ha
      obtain ⟨c, hc, hcF⟩ := F.certified b (l u) hbZ
      exact ⟨c, by rw [p.app_compose]; exact Part.mem_bind hb hc, hcF⟩ }

theorem precomp_map (F : FunctionFamily R S Z) (l : U ⟶ Z) :
    quotientMap l ≫ F.map = (F.precomp l).map :=
  mapOfSupport_precomp l _ _ _ _ F.certified (F.precomp l).certified

theorem map_eq_iff (F G : FunctionFamily R S Z) : F.map = G.map ↔
    Entails p Z.realizes (fun a z => R.FunctionRelation S a (F.value z, G.value z)) :=
  mapOfSupport_eq_iff _ _ _ _ _ F.certified G.certified

end FunctionFamily

def familyLeft (R : InternalEquivalence X) (Z : Assembly.{u, v} p) :
    product Z R.witnesses ⟶ product Z X := pairLift (fst Z R.witnesses)
      (snd Z R.witnesses ≫ R.left)

def familyRight (R : InternalEquivalence X) (Z : Assembly.{u, v} p) :
    product Z R.witnesses ⟶ product Z X := pairLift (fst Z R.witnesses)
      (snd Z R.witnesses ≫ R.right)

noncomputable def familyOfMap (R : InternalEquivalence X) (S : InternalEquivalence Y)
    (f : product Z X ⟶ Y)
    (hf : quotientMap (R.familyLeft Z ≫ f) ≫ S.projection =
      quotientMap (R.familyRight Z ≫ f) ≫ S.projection) : FunctionFamily R S Z := by
  let h := (S.map_eq_iff _ _).mp hf
  let c := Classical.choose h
  have hc := Classical.choose_spec h
  exact {
    value z x := f (z, x)
    code := p.curryPair c
    certified := by
      intro a z ha
      refine ⟨p.curryPairAt c a, by simp, fun b w hb => ?_⟩
      obtain ⟨d, hd, hdS⟩ := hc (p.pair a b) (z, w) ⟨a, b, rfl, ha, hb⟩
      exact ⟨d, by simpa only [p.app_curryPairAt] using hd, hdS⟩ }

theorem familyOfMap_eval (R : InternalEquivalence X) (S : InternalEquivalence Y)
    (f : product Z X ⟶ Y) (hf) : (R.familyOfMap S f hf).eval = f :=
  Hom.ext fun _ => rfl

end EffectiveTopos.Assembly.InternalEquivalence
