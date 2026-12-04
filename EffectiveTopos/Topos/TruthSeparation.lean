module

public import EffectiveTopos.Topos.MembershipPullback
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# Truth values are determined by their classified subobjects
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {P : Assembly.{u, max u v} p}

noncomputable def classifiedSubobject {X : RealizabilityObject.{u, max u v} p}
    (f : X ⟶ truthValues.{u, v} p) : Subobject X :=
  (Subobject.pullback f).obj (Subobject.mk truth)

theorem classifiedSubobject_comp {X Y : RealizabilityObject.{u, max u v} p}
    (f : X ⟶ Y) (g : Y ⟶ truthValues.{u, v} p) :
    classifiedSubobject (f ≫ g) = (Subobject.pullback f).obj (classifiedSubobject g) :=
  Subobject.pullback_comp f g _

theorem classifiedSubobject_truthFunction (f : P → ULift.{v} (Set A)) :
    classifiedSubobject (truthFunction f) =
      Subobject.mk (Assembly.quotientMap (membershipInclusion f)) :=
  Subobject.pullback_obj_mk (membership_isPullback f).flip

theorem membership_transport {f g : P → ULift.{v} (Set A)}
    (k : membershipAssembly f ⟶ membershipAssembly g)
    (hk : k ≫ membershipInclusion g = membershipInclusion f) :
    ∃ r, ∀ a x, P.realizes a x → ∀ b ∈ (f x).down,
      ∃ c, c ∈ p.app (p.curryPairAt r a) b ∧ c ∈ (g x).down := by
  obtain ⟨r, hr⟩ := k.tracked
  refine ⟨p.compose p.second r, fun a x ha b hb => ?_⟩
  let y : membershipAssembly f := ⟨x, b, hb⟩
  obtain ⟨_, hn, c, d, rfl, _, hd⟩ := hr (p.pair a b) y ⟨a, b, rfl, ha, hb⟩
  have hv : (k y).val = x := congrArg (fun f => f y) hk
  refine ⟨d, ?_, ?_⟩
  · rw [p.app_curryPairAt, p.app_compose]
    exact Part.mem_bind hn (by simp)
  · exact congrArg (fun x => d ∈ (g x).down) hv ▸ hd

theorem truthFunction_eq_of_membership_factors (f g : P → ULift.{v} (Set A))
    (k : membershipAssembly f ⟶ membershipAssembly g)
    (l : membershipAssembly g ⟶ membershipAssembly f)
    (hk : k ≫ membershipInclusion g = membershipInclusion f)
    (hl : l ≫ membershipInclusion f = membershipInclusion g) :
    truthFunction f = truthFunction g := by
  obtain ⟨r, hr⟩ := membership_transport k hk
  obtain ⟨s, hs⟩ := membership_transport l hl
  apply (truthFunction_eq_iff f g).mpr
  refine ⟨p.fanout (p.curryPair r) (p.curryPair s), fun a x ha =>
    ⟨p.pair (p.curryPairAt r a) (p.curryPairAt s a), by simp [p.app_fanout],
      p.curryPairAt r a, p.curryPairAt s a, rfl, hr a x ha, hs a x ha⟩⟩

theorem truthFunction_eq_of_classified_eq (f g : P → ULift.{v} (Set A))
    (h : classifiedSubobject (truthFunction f) = classifiedSubobject (truthFunction g)) :
    truthFunction f = truthFunction g := by
  rw [classifiedSubobject_truthFunction, classifiedSubobject_truthFunction] at h
  let k := Subobject.ofMkLEMk _ _ h.le
  let l := Subobject.ofMkLEMk _ _ h.ge
  let k' := Assembly.embedding.preimage k
  let l' := Assembly.embedding.preimage l
  apply truthFunction_eq_of_membership_factors f g k' l'
  · apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, Assembly.embedding.map_preimage]
    exact Subobject.ofMkLEMk_comp h.le
  · apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, Assembly.embedding.map_preimage]
    exact Subobject.ofMkLEMk_comp h.ge

theorem classifiedSubobject_injective (X : RealizabilityObject.{u, max u v} p) :
    Function.Injective
      (classifiedSubobject (X := X) : (X ⟶ truthValues.{u, v} p) → Subobject X) := by
  intro f g h
  let P := partitionedPresentation X
  obtain ⟨a, ha⟩ := exists_truthFunction (P.quotient ≫ f)
  obtain ⟨b, hb⟩ := exists_truthFunction (P.quotient ≫ g)
  have he : classifiedSubobject (truthFunction a) = classifiedSubobject (truthFunction b) := by
    rw [← ha, ← hb, classifiedSubobject_comp, classifiedSubobject_comp, h]
  apply (cancel_epi P.quotient).mp
  exact ha.trans ((truthFunction_eq_of_classified_eq a b he).trans hb.symm)

end EffectiveTopos.RealizabilityObject
