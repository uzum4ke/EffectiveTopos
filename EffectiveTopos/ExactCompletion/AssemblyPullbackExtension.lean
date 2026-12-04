module

public import EffectiveTopos.ExactCompletion.ExtensionEmbedding
public import EffectiveTopos.ExactCompletion.PullbackCovers

/-!
# The extension preserves assembly pullbacks over arbitrary objects
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

theorem kernelSpan_isPullback {C : Type w} [Category.{w'} C]
    {R P X U V S T : C} {q : P ⟶ X} {a b : R ⟶ P}
    (h : IsKernelPair q a b) {f : U ⟶ P} {g : V ⟶ P}
    {u : S ⟶ U} {r : S ⟶ R} (h₁ : IsPullback u r f a)
    {t : T ⟶ S} {v : T ⟶ V} (h₂ : IsPullback t v (r ≫ b) g) :
    IsPullback (t ≫ u) v (f ≫ q) (g ≫ q) :=
  h₂.paste_horiz (h₁.flip.paste_horiz h.flip).flip

namespace RealizabilityObject

open Computability Realizability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

theorem assemblyPullback_extension {X : RealizabilityObject.{u, v} p}
    {B C : Assembly.{u, v} p} (f : Assembly.quotientObject B ⟶ X)
    (g : Assembly.quotientObject C ⟶ X) :
    IsPullback (F.map (assemblyPullback f g).left) (F.map (assemblyPullback f g).right)
      (extensionArrow F f) (extensionArrow F g) := by
  let P := assemblyPresentation X
  let U := assemblyPullback f P.quotient
  let V := assemblyPullback g P.quotient
  let R := P.equivalence
  let S := Assembly.fiber U.right R.left
  let t := Assembly.fiberSnd U.right R.left ≫ R.right
  let T := Assembly.fiber t V.right
  let a : T ⟶ U.source := Assembly.fiberFst t V.right ≫ Assembly.fiberFst U.right R.left
  let b : T ⟶ V.source := Assembly.fiberSnd t V.right
  have hQ : IsPullback (Assembly.quotientMap a) (Assembly.quotientMap b)
      (Assembly.quotientMap U.right ≫ P.quotient)
      (Assembly.quotientMap V.right ≫ P.quotient) := by
    have h₂ := (Assembly.fiberIsPullback t V.right).map Assembly.embedding
    dsimp only [t] at h₂
    rw [Assembly.embedding.map_comp] at h₂
    have hh := kernelSpan_isPullback P.kernelPair
      ((Assembly.fiberIsPullback U.right R.left).map Assembly.embedding)
      h₂
    rw [← Assembly.embedding.map_comp] at hh
    change IsPullback (Assembly.quotientMap a) (Assembly.quotientMap b)
      (Assembly.quotientMap U.right ≫ P.quotient)
      (Assembly.quotientMap V.right ≫ P.quotient) at hh
    exact hh
  have hD : IsPullback (F.map a) (F.map b)
      (F.map U.right ≫ extensionπ F X) (F.map V.right ≫ extensionπ F X) := by
    have h₂ := (Assembly.fiberIsPullback t V.right).map F
    dsimp only [t] at h₂
    rw [F.map_comp] at h₂
    have hh := kernelSpan_isPullback (interpretedPresentation F X).isKernelPair
      ((Assembly.fiberIsPullback U.right R.left).map F)
      h₂
    rw [← F.map_comp] at hh
    change IsPullback (F.map a) (F.map b)
      (F.map U.right ≫ extensionπ F X) (F.map V.right ≫ extensionπ F X) at hh
    exact hh
  have hD' : IsPullback (F.map a) (F.map b)
      (F.map U.left ≫ extensionArrow F f) (F.map V.left ≫ extensionArrow F g) := by
    rw [extensionArrow_fac F f, extensionArrow_fac F g]
    exact hD
  let W := assemblyPullback f g
  have hw : Assembly.quotientMap (a ≫ U.left) ≫ f =
      Assembly.quotientMap (b ≫ V.left) ≫ g := by
    have hh := hQ.w
    rw [← U.isPullback.w, ← V.isPullback.w] at hh
    exact (congrArg (fun k => k ≫ f) (Assembly.embedding.map_comp a U.left)).trans
      ((Category.assoc _ _ _).trans (hh.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ g) (Assembly.embedding.map_comp b V.left).symm))))
  let k := W.lift (a ≫ U.left) (b ≫ V.left) hw
  have he : F.map W.left ≫ extensionArrow F f = F.map W.right ≫ extensionArrow F g := by
    rw [extensionArrow_naturality, extensionArrow_naturality]
    exact congrArg (extensionArrow F) W.isPullback.w
  let c := pullback.lift (F.map W.left) (F.map W.right) he
  let l := pullback.lift (F.map a ≫ F.map U.left) (F.map b ≫ F.map V.left)
    (by rw [Category.assoc, hD'.w, Category.assoc])
  have : IsRegularEpi l := regularEpi_pullback_lift_of_covers
    (IsPullback.of_hasPullback (extensionArrow F f) (extensionArrow F g))
    (F.map U.left) (F.map V.left) hD' l (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hkc : F.map k ≫ c = l := by
    apply pullback.hom_ext
    · simp only [Category.assoc, c, l, pullback.lift_fst, ← F.map_comp]
      exact congrArg F.map (W.lift_left _ _ hw)
    · simp only [Category.assoc, c, l, pullback.lift_snd, ← F.map_comp]
      exact congrArg F.map (W.lift_right _ _ hw)
  have : IsRegularEpi c := by
    have : IsRegularEpi (F.map k ≫ c) := by rw [hkc]; infer_instance
    exact regularEpi_of_comp_right (F.map k) c
  have hj : JointlyMono₂ W.left W.right := {
    right_cancellation := by
      intro Z x y h₁ h₂
      apply Assembly.embedding.map_injective
      apply W.isPullback.hom_ext
      · exact (Assembly.embedding.map_comp _ _).symm.trans
          ((congrArg Assembly.embedding.map h₁).trans (Assembly.embedding.map_comp _ _))
      · exact (Assembly.embedding.map_comp _ _).symm.trans
          ((congrArg Assembly.embedding.map h₂).trans (Assembly.embedding.map_comp _ _)) }
  have hjF := Assembly.map_jointlyMono F hj
  have : Mono c := {
    right_cancellation x y h := hjF.right_cancellation x y
      (by simpa only [Category.assoc, c, pullback.lift_fst] using
        congrArg (fun k => k ≫ pullback.fst (extensionArrow F f) (extensionArrow F g)) h)
      (by simpa only [Category.assoc, c, pullback.lift_snd] using
        congrArg (fun k => k ≫ pullback.snd (extensionArrow F f) (extensionArrow F g)) h) }
  have : IsIso c := isIso_of_regularEpi_of_mono c (IsRegularEpi.getStruct c)
  exact IsPullback.of_iso_pullback ⟨he⟩ (asIso c)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end

end RealizabilityObject

end EffectiveTopos
