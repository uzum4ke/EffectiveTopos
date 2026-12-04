module

public import EffectiveTopos.ExactCompletion.Embedding
public import Mathlib.Data.Quot

/-!
# Computational certificates for presentation equality

Representatives and symmetry/transitivity programs are chosen only from proved
existence results. Each selected program retains its semantic certificate.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A} {X Y : Type v}

noncomputable def representative (r : Relation p X Y) : Predicate (A := A) (X × Y) :=
  Quotient.out r

@[simp] theorem mk_representative (r : Relation p X Y) : mk r.representative = r :=
  Quotient.out_eq r

end EffectiveTopos.Realizability.Relation

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

structure EqualityPrograms (X : RealizabilityObject.{u, v} p) where
  predicate : Predicate (A := A) (X × X)
  represents : Realizability.Relation.mk predicate = X.equality
  symCode : A
  symSpec : ∀ a x y, predicate a (x, y) →
    ∃ b, b ∈ p.app symCode a ∧ predicate b (y, x)
  transCode : A
  transSpec : ∀ a b x y z, predicate a (x, y) → predicate b (y, z) →
    ∃ c, c ∈ p.app transCode (p.pair a b) ∧ predicate c (x, z)

theorem exists_equalityPrograms (X : RealizabilityObject.{u, v} p) :
    Nonempty (EqualityPrograms X) := by
  let P := X.equality.representative
  have hP : Realizability.Relation.mk P = X.equality := Realizability.Relation.mk_representative _
  have hs : Realizability.Relation.mk (p := p) P =
      Realizability.Relation.mk (fun a xy => P a (xy.2, xy.1)) := by
    change Realizability.Relation.mk P = (Realizability.Relation.mk P).dagger
    rw [hP, X.symmetric]
  obtain ⟨s, hs'⟩ := (Quotient.eq.mp hs).1
  have ht : (Realizability.Relation.mk (p := p) P).comp (Realizability.Relation.mk P) =
      Realizability.Relation.mk P := by rw [hP, X.idempotent]
  obtain ⟨t, ht'⟩ := (Quotient.eq.mp ht).1
  exact ⟨⟨P, hP, s, fun a x y => hs' a (x, y), t,
    fun a b x y z ha hb => ht' (p.pair a b) (x, z) ⟨y, a, b, rfl, ha, hb⟩⟩⟩

noncomputable def equalityPrograms (X : RealizabilityObject.{u, v} p) : EqualityPrograms X :=
  Classical.choice (exists_equalityPrograms X)

namespace EqualityPrograms

variable {X : RealizabilityObject.{u, v} p} (E : EqualityPrograms X)

def leftCode : A := p.compose E.transCode (p.fanout p.identity E.symCode)

def rightCode : A := p.compose E.transCode (p.fanout E.symCode p.identity)

theorem leftSpec (a : A) (x y : X) (ha : E.predicate a (x, y)) :
    ∃ b, b ∈ p.app E.leftCode a ∧ E.predicate b (x, x) := by
  obtain ⟨b, hb, hyx⟩ := E.symSpec a x y ha
  obtain ⟨c, hc, hxx⟩ := E.transSpec a b x y x ha hyx
  refine ⟨c, ?_, hxx⟩
  rw [leftCode, p.app_compose]
  apply Part.mem_bind _ hc
  rw [p.app_fanout, p.app_identity, Part.bind_some]
  exact Part.mem_map _ hb

theorem rightSpec (a : A) (x y : X) (ha : E.predicate a (x, y)) :
    ∃ b, b ∈ p.app E.rightCode a ∧ E.predicate b (y, y) := by
  obtain ⟨b, hb, hyx⟩ := E.symSpec a x y ha
  obtain ⟨c, hc, hyy⟩ := E.transSpec b a y x y hyx ha
  refine ⟨c, ?_, hyy⟩
  rw [rightCode, p.app_compose]
  apply Part.mem_bind _ hc
  rw [p.app_fanout, p.app_identity]
  exact Part.mem_bind hb (by simp)

end EqualityPrograms

end EffectiveTopos.RealizabilityObject
