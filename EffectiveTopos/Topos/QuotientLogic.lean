module

public import EffectiveTopos.Topos.LogicAgreement

/-!
# Realizability semantics in quotient contexts

To interpret a quantifier locally, cover its target by an assembly, pull the
map back, then cover that pullback by an assembly. The resulting tracked
assembly map computes the categorical quantifier by contextual realizability.
These equalities hold for arbitrary quotient objects and all assembly covers.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p}
variable {P Q : Assembly.{u, max u v} p}

noncomputable section

theorem forall_realizability_on_covers (f : X ⟶ Y)
    (q : Assembly.quotientObject P ⟶ Y) [IsRegularEpi q]
    (r : Assembly.quotientObject Q ⟶ pullback f q) [IsRegularEpi r]
    (b : Q ⟶ P) (hb : Assembly.quotientMap b = r ≫ pullback.snd f q) (S : Subobject X) :
    substitute q (forallSubobject f S) =
      contextDenote (contextForall b ((contextSubobjectOrderIso Q).symm
        (substitute (r ≫ pullback.fst f q) S))) := by
  let T := substitute (r ≫ pullback.fst f q) S
  have hT : contextDenote ((contextSubobjectOrderIso Q).symm T) = T :=
    (contextSubobjectOrderIso Q).apply_symm_apply T
  calc
    _ = forallSubobject (pullback.snd f q) (substitute (pullback.fst f q) S) :=
      forall_beckChevalley (IsPullback.of_hasPullback f q) S
    _ = forallSubobject (r ≫ pullback.snd f q)
        (substitute r (substitute (pullback.fst f q) S)) :=
      (forall_source_cover r _ _).symm
    _ = forallSubobject (Assembly.quotientMap b) T := by
      rw [← hb]
      congr 1
      exact (Subobject.pullback_comp r (pullback.fst f q) S).symm
    _ = _ := by rw [contextDenote_forall, hT]

theorem exists_realizability_on_covers (f : X ⟶ Y)
    (q : Assembly.quotientObject P ⟶ Y) [IsRegularEpi q]
    (r : Assembly.quotientObject Q ⟶ pullback f q) [IsRegularEpi r]
    (b : Q ⟶ P) (hb : Assembly.quotientMap b = r ≫ pullback.snd f q) (S : Subobject X) :
    substitute q ((Subobject.«exists» f).obj S) =
      contextDenote (contextExists b ((contextSubobjectOrderIso Q).symm
        (substitute (r ≫ pullback.fst f q) S))) := by
  let T := substitute (r ≫ pullback.fst f q) S
  have hT : contextDenote ((contextSubobjectOrderIso Q).symm T) = T :=
    (contextSubobjectOrderIso Q).apply_symm_apply T
  calc
    _ = (Subobject.«exists» (pullback.snd f q)).obj
        (substitute (pullback.fst f q) S) :=
      subobject_exists_beckChevalley (IsPullback.of_hasPullback f q) S
    _ = (Subobject.«exists» (r ≫ pullback.snd f q)).obj
        (substitute r (substitute (pullback.fst f q) S)) :=
      (exists_source_cover r _ _).symm
    _ = (Subobject.«exists» (Assembly.quotientMap b)).obj T := by
      rw [← hb]
      congr 1
      exact (Subobject.pullback_comp r (pullback.fst f q) S).symm
    _ = _ := by rw [contextDenote_exists, hT]

end

end EffectiveTopos.RealizabilityObject
