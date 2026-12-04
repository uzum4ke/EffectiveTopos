module

public import EffectiveTopos.Topos.SubobjectLogic

/-!
# Universal quantification in arbitrary quotient contexts

The fiber of a map is classified by a power object. Universal quantification
is the locus where this fiber is included in the given subobject. This gives
the right adjoint to substitution for every morphism of the realizability topos.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : RealizabilityObject.{u, max u v} p}

noncomputable section

def graphMap (f : X ⟶ Y) : X ⟶ X ⊗ Y := lift (𝟙 X) f

instance (f : X ⟶ Y) : Mono (graphMap f) where
  right_cancellation a b h := by
    have he := congrArg (fun k => k ≫ fst X Y) h
    simpa only [graphMap, Category.assoc, lift_fst, Category.comp_id] using he

def graphSubobject (f : X ⟶ Y) : Subobject (X ⊗ Y) := Subobject.mk (graphMap f)

def universalAlong (f : X ⟶ Y) (S : Subobject X) : Subobject Y :=
  internalLe (powerClassify (graphSubobject f))
    (powerClassify ((Subobject.pullback (fst X Y)).obj S))

def graphBaseChange (f : X ⟶ Y) {T : RealizabilityObject.{u, max u v} p} (l : T ⟶ Y) :
    pullback f l ⟶ X ⊗ T := lift (pullback.fst f l) (pullback.snd f l)

instance (f : X ⟶ Y) {T : RealizabilityObject.{u, max u v} p} (l : T ⟶ Y) :
    Mono (graphBaseChange f l) where
  right_cancellation a b h := by
    apply pullback.hom_ext
    · have he := congrArg (fun k => k ≫ fst X T) h
      simpa only [Category.assoc, graphBaseChange, lift_fst] using he
    · have he := congrArg (fun k => k ≫ snd X T) h
      simpa only [Category.assoc, graphBaseChange, lift_snd] using he

theorem graphBaseChange_isPullback (f : X ⟶ Y)
    {T : RealizabilityObject.{u, max u v} p} (l : T ⟶ Y) :
    IsPullback (pullback.fst f l) (graphBaseChange f l) (graphMap f) (X ◁ l) := by
  have hw : pullback.fst f l ≫ graphMap f = graphBaseChange f l ≫ (X ◁ l) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [graphMap, graphBaseChange]
    · simp [graphMap, graphBaseChange, pullback.condition]
  apply IsPullback.mk' hw
  · intro W a b h₁ h₂
    apply pullback.hom_ext h₁
    have he := congrArg (fun k => k ≫ snd X T) h₂
    simpa only [Category.assoc, graphBaseChange, lift_snd] using he
  · intro W a b h
    have hfst : a = b ≫ fst X T := by
      have he := congrArg (fun k => k ≫ fst X Y) h
      simpa [graphMap, Category.assoc] using he
    have hsnd : a ≫ f = (b ≫ snd X T) ≫ l := by
      have he := congrArg (fun k => k ≫ snd X Y) h
      simpa [graphMap, Category.assoc] using he
    refine ⟨pullback.lift a (b ≫ snd X T) hsnd, pullback.lift_fst _ _ _, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa [graphBaseChange, Category.assoc] using hfst
    · simp [graphBaseChange]

theorem universalAlong_adj (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    T ≤ universalAlong f S ↔ (Subobject.pullback f).obj T ≤ S := by
  rw [universalAlong, le_internalLe_iff, powerFamily_substitute, powerFamily_substitute,
    powerFamily_classify, powerFamily_classify, ← Subobject.pullback_comp,
    whiskerLeft_fst]
  have hg : (Subobject.pullback (X ◁ T.arrow)).obj (graphSubobject f) =
      Subobject.mk (graphBaseChange f T.arrow) :=
    Subobject.pullback_obj_mk (graphBaseChange_isPullback f T.arrow)
  have ht : (Subobject.pullback f).obj T = Subobject.mk (pullback.fst f T.arrow) := by
    simpa only [Subobject.mk_arrow] using
      (Subobject.pullback_obj_mk (IsPullback.of_hasPullback f T.arrow).flip)
  rw [hg, ht, subobject_mk_le_pullback_iff, subobject_mk_le_iff]
  simp only [graphBaseChange, lift_fst]

def forallSubobject (f : X ⟶ Y) : Subobject X →o Subobject Y where
  toFun := universalAlong f
  monotone' := by
    intro S T h
    exact (universalAlong_adj f T _).mpr
      (((universalAlong_adj f S _).mp le_rfl).trans h)

theorem pullback_forall_adj (f : X ⟶ Y) :
    GaloisConnection (Subobject.pullback f).obj (forallSubobject f) :=
  fun _ _ => (universalAlong_adj f _ _).symm

theorem exists_pullback_adj (f : X ⟶ Y) :
    GaloisConnection (Subobject.«exists» f).obj (Subobject.pullback f).obj :=
  (Subobject.existsPullbackAdj f).gc

@[simp] theorem forallSubobject_id (S : Subobject X) : forallSubobject (𝟙 X) S = S := by
  apply le_antisymm
  · have h := (universalAlong_adj (𝟙 X) S (universalAlong (𝟙 X) S)).mp le_rfl
    rw [Subobject.pullback_id] at h
    exact h
  · exact (universalAlong_adj (𝟙 X) S S).mpr (by rw [Subobject.pullback_id])

theorem forallSubobject_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Subobject X) :
    forallSubobject (f ≫ g) S = forallSubobject g (forallSubobject f S) := by
  apply eq_of_forall_le_iff
  intro T
  change T ≤ universalAlong (f ≫ g) S ↔ T ≤ universalAlong g (universalAlong f S)
  rw [universalAlong_adj, universalAlong_adj, universalAlong_adj, Subobject.pullback_comp]

end

end EffectiveTopos.RealizabilityObject
