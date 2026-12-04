module

public import EffectiveTopos.Topos.QuantifierSubstitution
public import Mathlib.Order.Heyting.Basic

/-!
# The intuitionistic logic of every quotient context

Implication is the right adjoint to intersection. Falsity and disjunction
are obtained by quantifying over the generic truth value; their least-bound
properties are proved. Thus subobjects form Heyting algebras, with substitution
preserving the logical operations. No Boolean or choice principle is imposed
on the internal logic.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p}

noncomputable section

def substitute (f : X ⟶ Y) : Subobject Y →o Subobject X where
  toFun := (Subobject.pullback f).obj
  monotone' _ _ h := leOfHom ((Subobject.pullback f).map (homOfLE h))

def implication (P Q : Subobject X) : Subobject X :=
  forallSubobject P.arrow ((Subobject.pullback P.arrow).obj Q)

theorem implication_adj (R P Q : Subobject X) :
    R ≤ implication P Q ↔ R ⊓ P ≤ Q := by
  change R ≤ universalAlong P.arrow ((Subobject.pullback P.arrow).obj Q) ↔ _
  rw [universalAlong_adj, ← (exists_pullback_adj P.arrow _ Q),
    Subobject.exists_pullback_eq_inf_of_mono, Subobject.mk_arrow]

theorem implication_elim (P Q : Subobject X) : P ⊓ implication P Q ≤ Q := by
  rw [inf_comm]
  exact (implication_adj _ P Q).mp le_rfl

theorem implication_eq_top_iff (P Q : Subobject X) : implication P Q = ⊤ ↔ P ≤ Q := by
  rw [← top_le_iff, implication_adj, top_inf_eq]

theorem implication_top_left (Q : Subobject X) : implication ⊤ Q = Q := by
  apply eq_of_forall_le_iff
  intro R
  rw [implication_adj, inf_top_eq]

theorem implication_substitute (f : X ⟶ Y) (P Q : Subobject Y) :
    (Subobject.pullback f).obj (implication P Q) =
      implication ((Subobject.pullback f).obj P) ((Subobject.pullback f).obj Q) := by
  unfold implication
  rw [forall_beckChevalley (Subobject.isPullback f P), ← Subobject.pullback_comp,
    (Subobject.isPullback f P).w, Subobject.pullback_comp]

def truthVariable (X : RealizabilityObject.{u, max u v} p) :
    Subobject (X ⊗ truthValues.{u, v} p) := classifiedSubobject (snd X (truthValues p))

def truthSection (R : Subobject X) : X ⟶ X ⊗ truthValues.{u, v} p :=
  lift (𝟙 X) (truthRepresentation.homEquiv.symm R)

@[simp] theorem truthSection_fst (R : Subobject X) : truthSection R ≫ fst X (truthValues p) = 𝟙 X :=
  lift_fst _ _

@[simp] theorem truthSection_variable (R : Subobject X) :
    (Subobject.pullback (truthSection R)).obj (truthVariable X) = R := by
  rw [truthVariable, ← classifiedSubobject_comp]
  change classifiedSubobject (lift _ _ ≫ snd _ _) = _
  rw [lift_snd]
  exact truthRepresentation.homEquiv.apply_symm_apply R

@[simp] theorem truthSection_constant (R S : Subobject X) :
    (Subobject.pullback (truthSection R)).obj ((Subobject.pullback (fst X (truthValues p))).obj S) =
      S := by
  rw [← Subobject.pullback_comp, truthSection_fst, Subobject.pullback_id]

theorem forall_instantiate (S : Subobject (X ⊗ truthValues.{u, v} p)) (R : Subobject X) :
    forallSubobject (fst X (truthValues p)) S ≤ (Subobject.pullback (truthSection R)).obj S := by
  have h := (universalAlong_adj (fst X (truthValues p)) S
    (forallSubobject (fst X (truthValues p)) S)).mp le_rfl
  have he := (substitute (truthSection R)).monotone h
  change (Subobject.pullback (truthSection R)).obj
    ((Subobject.pullback (fst X (truthValues p))).obj
      (forallSubobject (fst X (truthValues p)) S)) ≤
    (Subobject.pullback (truthSection R)).obj S at he
  rw [truthSection_constant] at he
  exact he

def falsity (X : RealizabilityObject.{u, max u v} p) : Subobject X :=
  forallSubobject (fst X (truthValues p)) (truthVariable X)

theorem falsity_le (R : Subobject X) : falsity X ≤ R := by
  have h := forall_instantiate (truthVariable X) R
  rw [truthSection_variable] at h
  exact h

def disjunction (P Q : Subobject X) : Subobject X :=
  let π := fst X (truthValues.{u, v} p)
  let V := truthVariable X
  forallSubobject π (implication
    (implication ((Subobject.pullback π).obj P) V ⊓
      implication ((Subobject.pullback π).obj Q) V) V)

theorem disjunction_left (P Q : Subobject X) : P ≤ disjunction P Q := by
  apply (universalAlong_adj _ _ _).mpr
  apply (implication_adj _ _ _).mpr
  exact (inf_le_inf_left _ inf_le_left).trans (implication_elim _ _)

theorem disjunction_right (P Q : Subobject X) : Q ≤ disjunction P Q := by
  apply (universalAlong_adj _ _ _).mpr
  apply (implication_adj _ _ _).mpr
  exact (inf_le_inf_left _ inf_le_right).trans (implication_elim _ _)

theorem disjunction_le {P Q R : Subobject X} (h : P ≤ R) (k : Q ≤ R) :
    disjunction P Q ≤ R := by
  have he := forall_instantiate
    (implication
      (implication ((Subobject.pullback (fst X (truthValues p))).obj P) (truthVariable X) ⊓
        implication ((Subobject.pullback (fst X (truthValues p))).obj Q) (truthVariable X))
      (truthVariable X)) R
  have hp := (implication_eq_top_iff P R).mpr h
  have hq := (implication_eq_top_iff Q R).mpr k
  simpa only [disjunction, implication_substitute, Subobject.inf_pullback, truthSection_constant,
    truthSection_variable, hp, hq, top_inf_eq, implication_top_left] using he

instance (X : RealizabilityObject.{u, max u v} p) : HeytingAlgebra (Subobject X) where
  inf P Q := P ⊓ Q
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⊤
  le_top _ := le_top
  sup := disjunction
  le_sup_left := disjunction_left
  le_sup_right := disjunction_right
  sup_le _ _ _ := disjunction_le
  bot := falsity X
  bot_le := falsity_le
  himp := implication
  compl P := implication P (falsity X)
  himp_bot _ := rfl
  le_himp_iff := implication_adj

@[simp] theorem substitute_top (f : X ⟶ Y) : substitute f ⊤ = ⊤ := Subobject.pullback_top f

@[simp] theorem substitute_inf (f : X ⟶ Y) (P Q : Subobject Y) :
    substitute f (P ⊓ Q) = substitute f P ⊓ substitute f Q := Subobject.inf_pullback f P Q

@[simp] theorem substitute_himp (f : X ⟶ Y) (P Q : Subobject Y) :
    substitute f (P ⇨ Q) = substitute f P ⇨ substitute f Q := implication_substitute f P Q

@[simp] theorem substitute_sup (f : X ⟶ Y) (P Q : Subobject Y) :
    substitute f (P ⊔ Q) = substitute f P ⊔ substitute f Q := (pullback_forall_adj f).l_sup

@[simp] theorem substitute_bot (f : X ⟶ Y) : substitute f ⊥ = ⊥ :=
  (pullback_forall_adj f).l_bot

@[simp] theorem substitute_compl (f : X ⟶ Y) (P : Subobject Y) :
    substitute f Pᶜ = (substitute f P)ᶜ := by
  rw [← himp_bot, substitute_himp, substitute_bot, himp_bot]

end

end EffectiveTopos.RealizabilityObject
