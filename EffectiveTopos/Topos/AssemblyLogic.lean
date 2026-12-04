module

public import EffectiveTopos.Realizability.AssemblyPredicates
public import EffectiveTopos.Topos.Classifier
public import EffectiveTopos.Topos.SubobjectLogic

/-!
# Realizability predicates classify assembly subobjects

The principal ideal below the context realization predicate is order-isomorphic
to the subobjects of the embedded assembly. This is an order comparison of
uniform entailment and categorical inclusion, not just a comparison of points.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits
open LogicalPredicates

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : Assembly.{u, max u v} p}

noncomputable section

def predicateTruth (P : Predicate (A := A) X) (x : X) : ULift.{v} (Set A) :=
  ULift.up {a | P a x}

def denoteRaw (P : Predicate (A := A) X) : Subobject (Assembly.quotientObject X) :=
  classifiedSubobject (truthFunction (predicateTruth P))

def membershipFactor {P Q : Predicate (A := A) X}
    (h : Entails p (meet p X.realizes P) Q) :
    membershipAssembly (predicateTruth P) ⟶ membershipAssembly (predicateTruth Q) where
  toFun x := ⟨x.val, by
    obtain ⟨a, ha⟩ := X.inhabited x.val
    obtain ⟨b, hb⟩ := x.property
    obtain ⟨r, hr⟩ := h
    obtain ⟨c, _, hc⟩ := hr (p.pair a b) x.val ⟨a, b, rfl, ha, hb⟩
    exact ⟨c, hc⟩⟩
  tracked := by
    obtain ⟨r, hr⟩ := h
    refine ⟨p.fanout p.first r, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, hb⟩
    obtain ⟨c, hc, hQ⟩ := hr (p.pair a b) x.val ⟨a, b, rfl, ha, hb⟩
    refine ⟨p.pair a c, ?_, a, c, rfl, ha, hQ⟩
    rw [p.app_fanout, p.first_pair, Part.bind_some]
    exact Part.mem_map _ hc

theorem membershipFactor_fac {P Q : Predicate (A := A) X}
    (h : Entails p (meet p X.realizes P) Q) :
    membershipFactor h ≫ membershipInclusion (predicateTruth Q) =
      membershipInclusion (predicateTruth P) := Assembly.Hom.ext fun _ => rfl

theorem denoteRaw_le_iff (P Q : Predicate (A := A) X) :
    denoteRaw P ≤ denoteRaw Q ↔ Entails p (meet p X.realizes P) Q := by
  unfold denoteRaw
  rw [classifiedSubobject_truthFunction, classifiedSubobject_truthFunction]
  constructor
  · intro h
    let k := Subobject.ofMkLEMk _ _ h
    let m := Assembly.embedding.preimage k
    have hm : m ≫ membershipInclusion (predicateTruth Q) =
        membershipInclusion (predicateTruth P) := by
      apply Assembly.embedding.map_injective
      rw [Assembly.embedding.map_comp, Assembly.embedding.map_preimage]
      exact Subobject.ofMkLEMk_comp h
    obtain ⟨r, hr⟩ := membership_transport m hm
    refine ⟨r, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, hb⟩
    obtain ⟨c, hc, hQ⟩ := hr a x ha b hb
    refine ⟨c, ?_, hQ⟩
    simpa only [p.app_curryPairAt] using hc
  · intro h
    exact Subobject.mk_le_mk_of_comm (Assembly.quotientMap (membershipFactor h))
      (map_fac Assembly.embedding _ _ _ (membershipFactor_fac h))

def denote (P : LogicalPredicates p X) : Subobject (Assembly.quotientObject X) :=
  Quotient.liftOn P denoteRaw (by
    intro P Q h
    exact le_antisymm ((denoteRaw_le_iff P Q).mpr ((meet_right p _ _).trans h.1))
      ((denoteRaw_le_iff Q P).mpr ((meet_right p _ _).trans h.2)))

theorem denote_le_iff (P Q : LogicalPredicates p X) :
    denote P ≤ denote Q ↔ contextSupport X ⊓ P ≤ Q := by
  induction P using Quotient.inductionOn
  induction Q using Quotient.inductionOn
  exact denoteRaw_le_iff _ _

theorem denote_normalize (P : LogicalPredicates p X) :
    denote (contextSupport X ⊓ P) = denote P := by
  apply le_antisymm
  · exact (denote_le_iff _ _).mpr (inf_le_right.trans inf_le_right)
  · exact (denote_le_iff _ _).mpr le_rfl

def contextDenote (P : AssemblyPredicates X) : Subobject (Assembly.quotientObject X) := denote P.val

theorem contextDenote_le_iff (P Q : AssemblyPredicates X) :
    contextDenote P ≤ contextDenote Q ↔ P ≤ Q := by
  change denote P.val ≤ denote Q.val ↔ P.val ≤ Q.val
  rw [denote_le_iff, inf_eq_right.mpr P.property]

theorem contextDenote_surjective (X : Assembly.{u, max u v} p) :
    Function.Surjective (contextDenote (X := X)) := by
  intro S
  obtain ⟨U, e, m, hm⟩ := exists_assembly_subobject S.arrow
  change e.hom ≫ S.arrow = Assembly.embedding.map m at hm
  have : Mono (Assembly.embedding.map m) := by rw [← hm]; infer_instance
  have : Mono m := {
    right_cancellation a b h := by
      apply Assembly.embedding.map_injective
      apply (cancel_mono (Assembly.embedding.map m)).mp
      rw [← Assembly.embedding.map_comp, ← Assembly.embedding.map_comp, h] }
  let P : Predicate (A := A) X := fun a x => ∃ u, U.realizes a u ∧ m u = x
  have hP : (LogicalPredicates.mk P : LogicalPredicates p X) ≤ contextSupport X := by
    obtain ⟨r, hr⟩ := m.tracked
    refine ⟨r, ?_⟩
    rintro a x ⟨u, hu, rfl⟩
    exact hr a u hu
  refine ⟨⟨LogicalPredicates.mk P, hP⟩, ?_⟩
  have he : denoteRaw P = Subobject.mk (Assembly.quotientMap m) := classified_fiberTruth m
  exact he.trans (Subobject.mk_eq_of_comm _ e hm)

def contextSubobjectOrderIso (X : Assembly.{u, max u v} p) :
    AssemblyPredicates X ≃o Subobject (Assembly.quotientObject X) where
  toEquiv := Equiv.ofBijective contextDenote ⟨by
    intro P Q h
    exact le_antisymm ((contextDenote_le_iff P Q).mp h.le)
      ((contextDenote_le_iff Q P).mp h.ge), contextDenote_surjective X⟩
  map_rel_iff' := contextDenote_le_iff _ _

theorem denote_substitute (f : X ⟶ Y) (P : LogicalPredicates p Y) :
    denote (subst f P) = (Subobject.pullback (Assembly.quotientMap f)).obj (denote P) := by
  induction P using Quotient.inductionOn with | _ P => ?_
  change classifiedSubobject (truthFunction (predicateTruth P ∘ f)) =
    (Subobject.pullback (Assembly.quotientMap f)).obj
      (classifiedSubobject (truthFunction (predicateTruth P)))
  rw [← truthFunction_precomp, classifiedSubobject_comp]

theorem contextDenote_substitute (f : X ⟶ Y) (P : AssemblyPredicates Y) :
    contextDenote (contextSubst f P) =
      (Subobject.pullback (Assembly.quotientMap f)).obj (contextDenote P) := by
  change denote (contextSupport X ⊓ subst f P.val) = _
  rw [denote_normalize, denote_substitute]
  rfl

end

end EffectiveTopos.RealizabilityObject
