module

public import EffectiveTopos.ExactCompletion.ExactCategory

/-!
# Regular covers between pullbacks
-/

@[expose] public section

universe u v

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Regular C]

noncomputable section

def pullbackCoverLeft {A A' B Z : C} (f : A ⟶ Z) (g : B ⟶ Z) (e : A' ⟶ A) :
    pullback (e ≫ f) g ⟶ pullback f g :=
  pullback.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition])

theorem pullbackCoverLeft_isPullback {A A' B Z : C} (f : A ⟶ Z) (g : B ⟶ Z)
    (e : A' ⟶ A) : IsPullback (pullback.fst (e ≫ f) g) (pullbackCoverLeft f g e)
      e (pullback.fst f g) := by
  apply IsPullback.of_bot (t := IsPullback.of_hasPullback f g)
  · simpa only [pullbackCoverLeft, pullback.lift_snd] using
      IsPullback.of_hasPullback (e ≫ f) g
  · exact (pullback.lift_fst (f := f) (g := g) (pullback.fst (e ≫ f) g ≫ e)
      (pullback.snd (e ≫ f) g) _).symm

instance {A A' B Z : C} (f : A ⟶ Z) (g : B ⟶ Z) (e : A' ⟶ A)
    [IsRegularEpi e] : IsRegularEpi (pullbackCoverLeft f g e) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (pullbackCoverLeft_isPullback f g e) (show IsRegularEpi e from inferInstance)

def pullbackCoverRight {A B B' Z : C} (f : A ⟶ Z) (g : B ⟶ Z) (e : B' ⟶ B) :
    pullback f (e ≫ g) ⟶ pullback f g :=
  (pullbackSymmetry f (e ≫ g)).hom ≫ pullbackCoverLeft g f e ≫
    (pullbackSymmetry g f).hom

instance {A B B' Z : C} (f : A ⟶ Z) (g : B ⟶ Z) (e : B' ⟶ B)
    [IsRegularEpi e] : IsRegularEpi (pullbackCoverRight f g e) := by
  dsimp [pullbackCoverRight]
  infer_instance

theorem regularEpi_pullback_lift_of_covers {A A' B B' Z P Q : C}
    {f : A ⟶ Z} {g : B ⟶ Z} {a : P ⟶ A} {b : P ⟶ B}
    (h : IsPullback a b f g) (e : A' ⟶ A) (d : B' ⟶ B)
    [IsRegularEpi e] [IsRegularEpi d] {a' : Q ⟶ A'} {b' : Q ⟶ B'}
    (h' : IsPullback a' b' (e ≫ f) (d ≫ g)) (l : Q ⟶ P)
    (hl₁ : l ≫ a = a' ≫ e) (hl₂ : l ≫ b = b' ≫ d) : IsRegularEpi l := by
  let m := h'.isoPullback.hom ≫ pullbackCoverLeft f (d ≫ g) e ≫
    pullbackCoverRight f g d ≫ h.isoPullback.inv
  have hm : l = m := by
    apply h.hom_ext
    · simpa [m, pullbackCoverLeft, pullbackCoverRight, Category.assoc] using hl₁
    · simpa [m, pullbackCoverLeft, pullbackCoverRight, Category.assoc] using hl₂
  rw [hm]
  dsimp [m]
  infer_instance

end

end EffectiveTopos
