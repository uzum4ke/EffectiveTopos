module

public import EffectiveTopos.ExactCompletion.ExactCategory
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Descent through regular covers
-/

@[expose] public section

universe u v

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Regular C]

theorem exists_desc_of_mono {P X U Y : C} (q : P ⟶ X) [IsRegularEpi q]
    (m : U ⟶ Y) [Mono m] (g : P ⟶ U) (h : X ⟶ Y)
    (hfac : g ≫ m = q ≫ h) : ∃ l : X ⟶ U, l ≫ m = h := by
  let k := IsKernelPair.of_hasPullback q
  have hw : pullback.fst q q ≫ g = pullback.snd q q ≫ g := by
    apply (cancel_mono m).mp
    rw [Category.assoc, Category.assoc, hfac, ← Category.assoc, ← Category.assoc, k.w]
  let hc := IsKernelPair.toCoequalizer' k
  let l := hc.desc (Cofork.ofπ g hw)
  have hl : q ≫ l = g := Cofork.IsColimit.π_desc hc
  refine ⟨l, (cancel_epi q).mp ?_⟩
  rw [← Category.assoc, hl]
  exact hfac

theorem subobject_le_of_pullback_le {X Y : C} (q : X ⟶ Y) [IsRegularEpi q]
    (S T : Subobject Y) (h : (Subobject.pullback q).obj S ≤ (Subobject.pullback q).obj T) :
    S ≤ T := by
  have : IsRegularEpi (Subobject.pullbackπ q S) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (Subobject.isPullback q S).flip (show IsRegularEpi q from inferInstance)
  let g := Subobject.ofLE _ _ h ≫ Subobject.pullbackπ q T
  have hg : g ≫ T.arrow = Subobject.pullbackπ q S ≫ S.arrow := by
    rw [Category.assoc, (Subobject.isPullback q T).w, ← Category.assoc,
      Subobject.ofLE_arrow, ← (Subobject.isPullback q S).w]
  obtain ⟨l, hl⟩ := exists_desc_of_mono (Subobject.pullbackπ q S) T.arrow g S.arrow hg
  exact Subobject.le_of_comm l hl

theorem subobject_pullback_injective {X Y : C} (q : X ⟶ Y) [IsRegularEpi q] :
    Function.Injective (Subobject.pullback q).obj := by
  intro S T h
  exact le_antisymm (subobject_le_of_pullback_le q S T (le_of_eq h))
    (subobject_le_of_pullback_le q T S (le_of_eq h.symm))

end EffectiveTopos
