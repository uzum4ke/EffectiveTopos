module

public import EffectiveTopos.Topos.FunctionFamilies

/-!
# Covers by supported representatives
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X : RealizabilityObject.{u, v} p}

abbrev supportAssembly (E : EqualityPrograms X) : Assembly.{u, v} p where
  Carrier := {x : X // ∃ a, E.predicate a (x, x)}
  realizes a x := E.predicate a (x.val, x.val)
  inhabited x := x.property

def supportMap (E : EqualityPrograms X) : Assembly.quotientObject (supportAssembly E) ⟶ X :=
  mapOfSupport E Subtype.val p.identity (fun a x ha => ⟨a, by simp, ha⟩)

instance (E : EqualityPrograms X) : IsRegularEpi (supportMap E) := by
  apply regularEpi_of_full_image
  apply le_antisymm (supportMap E).single
  change X.equality ≤ (supportMap E).relation.dagger.comp (supportMap E).relation
  have hrel := mapOfSupport_relation E (fun x : supportAssembly E => x.val) p.identity
    (fun a x ha => ⟨a, by simp, ha⟩)
  change (supportMap E).relation = _ at hrel
  rw [hrel, ← E.represents]
  refine ⟨p.fanout (p.fanout E.leftCode E.leftCode)
    (p.fanout E.leftCode p.identity), fun a ⟨x, y⟩ ha => ?_⟩
  obtain ⟨b, hb, hbE⟩ := E.leftSpec a x y ha
  let w : supportAssembly E := ⟨x, b, hbE⟩
  refine ⟨p.pair (p.pair b b) (p.pair b a), ?_, w, p.pair b b, p.pair b a, rfl,
    ⟨b, b, rfl, hbE, hbE⟩, b, a, rfl, hbE, ha⟩
  have h₁ : p.pair b b ∈ p.app (p.fanout E.leftCode E.leftCode) a := by
    rw [p.app_fanout]; exact Part.mem_bind hb (Part.mem_map _ hb)
  have h₂ : p.pair b a ∈ p.app (p.fanout E.leftCode p.identity) a := by
    rw [p.app_fanout]; exact Part.mem_bind hb (by simp)
  rw [p.app_fanout]
  exact Part.mem_bind h₁ (Part.mem_map _ h₂)

end EffectiveTopos.RealizabilityObject

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory
open RealizabilityObject

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : Assembly.{u, v} p}

theorem exists_functionFamily (R : InternalEquivalence X) (S : InternalEquivalence Y)
    [IsPartitioned Z] (m : quotientObject Z ⟶ R.functionObject S) :
    ∃ F : FunctionFamily R S Z, F.map = m := by
  let E := R.functionPrograms S
  obtain ⟨g, hg⟩ := RealizabilityObject.exists_lift_of_partitioned (supportMap E) m
  let f := embedding.preimage g
  have hf : quotientMap f = g := embedding.map_preimage _
  obtain ⟨r, hr⟩ := f.tracked
  let F : FunctionFamily R S Z := {
    value z := (f z).val
    code := r
    certified := hr }
  have hF : quotientMap f ≫ supportMap E = F.map :=
    mapOfSupport_precomp f E Subtype.val p.identity r
      (fun a x ha => ⟨a, by simp, ha⟩) F.certified
  exact ⟨F, hF.symm.trans ((congrArg (fun h => h ≫ supportMap E) hf).trans hg)⟩

end EffectiveTopos.Assembly.InternalEquivalence
