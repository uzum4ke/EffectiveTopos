module

public import EffectiveTopos.Topos.AssemblyLogic
public import EffectiveTopos.Topos.HeytingLogic
public import Mathlib.Order.Heyting.Hom

/-!
# Agreement of categorical logic and realizability

The classification order isomorphism preserves every propositional operation.
It intertwines substitution and both quantifiers, by their adjunctions. In
arbitrary quotient contexts, entailment can be checked on an assembly cover,
and quantification is unchanged by a regular cover of its source.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : Assembly.{u, max u v} p}

noncomputable section

@[simp] theorem contextDenote_top :
    contextDenote (⊤ : AssemblyPredicates X) = ⊤ := (contextSubobjectOrderIso X).map_top

@[simp] theorem contextDenote_bot :
    contextDenote (⊥ : AssemblyPredicates X) = ⊥ := (contextSubobjectOrderIso X).map_bot

@[simp] theorem contextDenote_inf (P Q : AssemblyPredicates X) :
    contextDenote (P ⊓ Q) = contextDenote P ⊓ contextDenote Q :=
  (contextSubobjectOrderIso X).map_inf P Q

@[simp] theorem contextDenote_sup (P Q : AssemblyPredicates X) :
    contextDenote (P ⊔ Q) = contextDenote P ⊔ contextDenote Q :=
  (contextSubobjectOrderIso X).map_sup P Q

@[simp] theorem contextDenote_himp (P Q : AssemblyPredicates X) :
    contextDenote (P ⇨ Q) = contextDenote P ⇨ contextDenote Q :=
  map_himp (contextSubobjectOrderIso X) P Q

@[simp] theorem contextDenote_compl (P : AssemblyPredicates X) :
    contextDenote Pᶜ = (contextDenote P)ᶜ := by
  rw [← himp_bot, contextDenote_himp, contextDenote_bot, himp_bot]

theorem contextDenote_exists (f : X ⟶ Y) (P : AssemblyPredicates X) :
    contextDenote (contextExists f P) =
      (Subobject.«exists» (Assembly.quotientMap f)).obj (contextDenote P) := by
  apply eq_of_forall_ge_iff
  intro S
  obtain ⟨Q, rfl⟩ := contextDenote_surjective Y S
  rw [contextDenote_le_iff, exists_pullback_adj, ← contextDenote_substitute,
    contextDenote_le_iff]
  exact context_exists_adj f P Q

theorem contextDenote_forall (f : X ⟶ Y) (P : AssemblyPredicates X) :
    contextDenote (contextForall f P) =
      forallSubobject (Assembly.quotientMap f) (contextDenote P) := by
  apply eq_of_forall_le_iff
  intro S
  obtain ⟨Q, rfl⟩ := contextDenote_surjective Y S
  change contextDenote Q ≤ contextDenote (contextForall f P) ↔
    contextDenote Q ≤ universalAlong (Assembly.quotientMap f) (contextDenote P)
  rw [contextDenote_le_iff, universalAlong_adj, ← contextDenote_substitute,
    contextDenote_le_iff]
  exact (context_forall_adj f Q P).symm

variable {U V : RealizabilityObject.{u, max u v} p}

theorem entailment_on_cover (q : U ⟶ V) [IsRegularEpi q] (P Q : Subobject V) :
    P ≤ Q ↔ substitute q P ≤ substitute q Q :=
  ⟨fun h => (substitute q).monotone h, subobject_le_of_pullback_le q P Q⟩

theorem forall_cover_substitute (q : U ⟶ V) [IsRegularEpi q] (P : Subobject V) :
    forallSubobject q (substitute q P) = P := by
  apply le_antisymm
  · apply subobject_le_of_pullback_le q
    exact (pullback_forall_adj q).l_u_le _
  · exact (pullback_forall_adj q).le_u_l P

theorem exists_cover_substitute (q : U ⟶ V) [IsRegularEpi q] (P : Subobject V) :
    (Subobject.«exists» q).obj (substitute q P) = P := by
  apply le_antisymm
  · exact (exists_pullback_adj q).l_u_le P
  · apply subobject_le_of_pullback_le q
    exact (exists_pullback_adj q).le_u_l _

theorem forall_source_cover (q : U ⟶ V) [IsRegularEpi q]
    {W : RealizabilityObject.{u, max u v} p} (f : V ⟶ W) (P : Subobject V) :
    forallSubobject (q ≫ f) (substitute q P) = forallSubobject f P := by
  rw [forallSubobject_comp, forall_cover_substitute]

theorem exists_source_cover (q : U ⟶ V) [IsRegularEpi q]
    {W : RealizabilityObject.{u, max u v} p} (f : V ⟶ W) (P : Subobject V) :
    (Subobject.«exists» (q ≫ f)).obj (substitute q P) = (Subobject.«exists» f).obj P := by
  rw [Subobject.exists_comp, exists_cover_substitute]

end

end EffectiveTopos.RealizabilityObject
