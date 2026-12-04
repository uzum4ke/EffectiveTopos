module

public import EffectiveTopos.ExactCompletion.ExactCategory

/-!
# Kernel pairs of a jointly monic pair

The kernel of a map to a jointly monic pair is the intersection of the two
component kernels. The formulation works with any product presentation.
-/

@[expose] public section

universe u v

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]
variable {U V X Y K L N M : C}
variable {e : U ⟶ V} {a : V ⟶ X} {b : V ⟶ Y}
variable {k₁ k₂ : K ⟶ U} {l₁ l₂ : L ⟶ U} {n₁ n₂ : N ⟶ U}
variable {r : K ⟶ L} {s : K ⟶ N} {pL : L ⟶ M} {pN : N ⟶ M}
variable {m₁ m₂ : M ⟶ U}

theorem kernelIntersection_isPullback (hk : IsKernelPair e k₁ k₂)
    (hl : IsKernelPair (e ≫ a) l₁ l₂) (hn : IsKernelPair (e ≫ b) n₁ n₂)
    (hab : JointlyMono₂ a b) (hm : JointlyMono₂ m₁ m₂)
    (hr₁ : r ≫ l₁ = k₁) (hr₂ : r ≫ l₂ = k₂)
    (hs₁ : s ≫ n₁ = k₁) (hs₂ : s ≫ n₂ = k₂)
    (hpL₁ : pL ≫ m₁ = l₁) (hpL₂ : pL ≫ m₂ = l₂)
    (hpN₁ : pN ≫ m₁ = n₁) (hpN₂ : pN ≫ m₂ = n₂) :
    IsPullback r s pL pN := by
  have hw : r ≫ pL = s ≫ pN := hm.right_cancellation _ _
    (by simp only [Category.assoc, hpL₁, hpN₁, hr₁, hs₁])
    (by simp only [Category.assoc, hpL₂, hpN₂, hr₂, hs₂])
  apply IsPullback.mk' hw
  · intro T f g h₁ h₂
    apply hk.hom_ext
    · simpa only [Category.assoc, hr₁] using congrArg (fun h => h ≫ l₁) h₁
    · simpa only [Category.assoc, hr₂] using congrArg (fun h => h ≫ l₂) h₁
  · intro T x y h
    have h₁ : x ≫ l₁ = y ≫ n₁ := by
      simpa only [Category.assoc, hpL₁, hpN₁] using congrArg (fun f => f ≫ m₁) h
    have h₂ : x ≫ l₂ = y ≫ n₂ := by
      simpa only [Category.assoc, hpL₂, hpN₂] using congrArg (fun f => f ≫ m₂) h
    have he : (x ≫ l₁) ≫ e = (x ≫ l₂) ≫ e := hab.right_cancellation _ _
      (by simpa only [Category.assoc] using congrArg (fun f => x ≫ f) hl.w)
      (by
        rw [h₁, h₂]
        simpa only [Category.assoc] using congrArg (fun f => y ≫ f) hn.w)
    let z := hk.lift (x ≫ l₁) (x ≫ l₂) he
    refine ⟨z, ?_, ?_⟩
    · apply hl.hom_ext
      · rw [Category.assoc, hr₁, hk.lift_fst]
      · rw [Category.assoc, hr₂, hk.lift_snd]
    · apply hn.hom_ext
      · rw [Category.assoc, hs₁, hk.lift_fst, h₁]
      · rw [Category.assoc, hs₂, hk.lift_snd, h₂]

theorem kernelPair_of_intersection (hi : IsPullback r s pL pN)
    (hl : IsKernelPair (e ≫ a) l₁ l₂) (hn : IsKernelPair (e ≫ b) n₁ n₂)
    (hab : JointlyMono₂ a b) (hm : JointlyMono₂ m₁ m₂)
    (hr₁ : r ≫ l₁ = k₁) (hr₂ : r ≫ l₂ = k₂)
    (hs₁ : s ≫ n₁ = k₁) (hs₂ : s ≫ n₂ = k₂)
    (hpL₁ : pL ≫ m₁ = l₁) (hpL₂ : pL ≫ m₂ = l₂)
    (hpN₁ : pN ≫ m₁ = n₁) (hpN₂ : pN ≫ m₂ = n₂) :
    IsKernelPair e k₁ k₂ := by
  have hw : k₁ ≫ e = k₂ ≫ e := hab.right_cancellation _ _
    (by rw [← hr₁, ← hr₂]; simpa only [Category.assoc] using congrArg (fun f => r ≫ f) hl.w)
    (by rw [← hs₁, ← hs₂]; simpa only [Category.assoc] using congrArg (fun f => s ≫ f) hn.w)
  apply IsPullback.mk' hw
  · intro T f g h₁ h₂
    apply hi.hom_ext
    · apply hl.hom_ext
      · simpa only [Category.assoc, hr₁] using h₁
      · simpa only [Category.assoc, hr₂] using h₂
    · apply hn.hom_ext
      · simpa only [Category.assoc, hs₁] using h₁
      · simpa only [Category.assoc, hs₂] using h₂
  · intro T x y he
    have hea : x ≫ (e ≫ a) = y ≫ (e ≫ a) := by rw [← Category.assoc, he, Category.assoc]
    have heb : x ≫ (e ≫ b) = y ≫ (e ≫ b) := by rw [← Category.assoc, he, Category.assoc]
    let zL := hl.lift x y hea
    let zN := hn.lift x y heb
    have hz : zL ≫ pL = zN ≫ pN := hm.right_cancellation _ _
      (by rw [Category.assoc, Category.assoc, hpL₁, hpN₁, hl.lift_fst, hn.lift_fst])
      (by rw [Category.assoc, Category.assoc, hpL₂, hpN₂, hl.lift_snd, hn.lift_snd])
    refine ⟨hi.lift zL zN hz, ?_, ?_⟩
    · rw [← hr₁, ← Category.assoc, hi.lift_fst, hl.lift_fst]
    · rw [← hr₂, ← Category.assoc, hi.lift_fst, hl.lift_snd]

end EffectiveTopos
