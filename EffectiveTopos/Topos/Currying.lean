module

public import EffectiveTopos.Topos.ProductCovers

/-!
# Descent and uniqueness for extensional function families
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly.InternalEquivalence

open Computability Realizability CategoryTheory CategoryTheory.Limits
open RealizabilityObject

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {P X Y : Assembly.{u, max u v} p}

theorem discrete_crossLeft (R : InternalEquivalence X) (P : Assembly.{u, max u v} p) :
    (discrete P).crossLeft R = R.familyLeft P := Hom.ext fun _ => rfl

theorem discrete_crossRight (R : InternalEquivalence X) (P : Assembly.{u, max u v} p) :
    (discrete P).crossRight R = R.familyRight P := Hom.ext fun _ => rfl

theorem quotient_precomp_congr {U V : Assembly.{u, max u v} p}
    {Z : RealizabilityObject.{u, max u v} p} (S : InternalEquivalence Y)
    (l r : U ⟶ V) (f : V ⟶ Y) (k : quotientObject V ⟶ Z) (h : Z ⟶ S.quotient)
    (hf : quotientMap f ≫ S.projection = k ≫ h)
    (hk : quotientMap l ≫ k = quotientMap r ≫ k) :
    quotientMap (l ≫ f) ≫ S.projection = quotientMap (r ≫ f) ≫ S.projection := by
  change embedding.map (l ≫ f) ≫ S.projection = embedding.map (r ≫ f) ≫ S.projection
  have hf' : embedding.map f ≫ S.projection = k ≫ h := hf
  have hk' : embedding.map l ≫ k = embedding.map r ≫ k := hk
  rw [embedding.map_comp, embedding.map_comp, Category.assoc, Category.assoc, hf',
    ← Category.assoc, ← Category.assoc, hk']

namespace FunctionFamily

variable {R : InternalEquivalence X} {S : InternalEquivalence Y}

theorem maps_eq_of_cross (Q : InternalEquivalence P) (F G : FunctionFamily R S P)
    (h : quotientMap (Q.crossLeft R ≫ F.eval) ≫ S.projection =
      quotientMap (Q.crossRight R ≫ G.eval) ≫ S.projection) :
    (F.precomp Q.left).map = (G.precomp Q.right).map := by
  obtain ⟨c, hc⟩ := (S.map_eq_iff _ _).mp h
  apply (FunctionFamily.map_eq_iff _ _).mpr
  refine ⟨p.curryPair c, fun a z ha => ⟨p.curryPairAt c a, by simp, ?_⟩⟩
  intro b w hb
  obtain ⟨d, hd, hdS⟩ := hc (p.pair a b) (z, w) ⟨a, b, rfl, ha, hb⟩
  exact ⟨d, by simpa only [p.app_curryPairAt] using hd, hdS⟩

end FunctionFamily

noncomputable def uncurry {Z : RealizabilityObject.{u, max u v} p} (R : InternalEquivalence X)
    (S : InternalEquivalence Y) (m : Z ⟶ R.functionObject S) :
    RealizabilityObject.product Z R.quotient ⟶ S.quotient :=
  RealizabilityObject.pairLift (productFst Z R.quotient ≫ m)
    (productSnd Z R.quotient) ≫ R.evaluation S

theorem productCover_uncurry {Z : RealizabilityObject.{u, max u v} p}
    (R : InternalEquivalence X) (S : InternalEquivalence Y)
    (q : quotientObject P ⟶ Z) (m : Z ⟶ R.functionObject S) :
    productCover q R.projection ≫ R.uncurry S m =
      RealizabilityObject.pairLift (quotientMap (fst P X) ≫ q ≫ m)
        (quotientMap (snd P X) ≫ R.projection) ≫ R.evaluation S := by
  rw [uncurry, ← Category.assoc, pairLift_precomp]
  simp only [← Category.assoc, productCover_fst, productCover_snd]

theorem family_uncurry {Z : RealizabilityObject.{u, max u v} p}
    (R : InternalEquivalence X) (S : InternalEquivalence Y)
    (q : quotientObject P ⟶ Z) (m : Z ⟶ R.functionObject S) (F : FunctionFamily R S P)
    (hf : q ≫ m = F.map) : productCover q R.projection ≫ R.uncurry S m =
      quotientMap F.eval ≫ S.projection := by
  rw [R.productCover_uncurry S, hf]
  exact F.beta

theorem uncurry_injective (R : InternalEquivalence X) (S : InternalEquivalence Y)
    {Z : RealizabilityObject.{u, max u v} p}
    (f g : Z ⟶ R.functionObject S) (hfg : R.uncurry S f = R.uncurry S g) : f = g := by
  let P := partitionedPresentation Z
  obtain ⟨F, hF⟩ := R.exists_functionFamily S (P.quotient ≫ f)
  obtain ⟨G, hG⟩ := R.exists_functionFamily S (P.quotient ≫ g)
  have hcross : quotientMap ((discrete P.base).crossLeft R ≫ F.eval) ≫ S.projection =
      quotientMap ((discrete P.base).crossRight R ≫ G.eval) ≫ S.projection := by
    have hk := productCover_condition (discrete P.base) R P.quotient (by rfl)
    have hk' : embedding.map ((discrete P.base).crossLeft R) ≫
        productCover P.quotient R.projection =
      embedding.map ((discrete P.base).crossRight R) ≫ productCover P.quotient R.projection := hk
    have hβF : productCover P.quotient R.projection ≫ R.uncurry S f =
        embedding.map F.eval ≫ S.projection := R.family_uncurry S _ _ F hF.symm
    have hβG : productCover P.quotient R.projection ≫ R.uncurry S g =
        embedding.map G.eval ≫ S.projection := R.family_uncurry S _ _ G hG.symm
    change embedding.map (_ ≫ _) ≫ _ = embedding.map (_ ≫ _) ≫ _
    rw [embedding.map_comp, embedding.map_comp, Category.assoc, Category.assoc,
      ← hβF, ← hβG, ← Category.assoc, ← Category.assoc, hk', hfg]
  have he := FunctionFamily.maps_eq_of_cross (discrete P.base) F G hcross
  change (F.precomp (𝟙 P.base)).map = (G.precomp (𝟙 P.base)).map at he
  rw [← F.precomp_map, ← G.precomp_map] at he
  change embedding.map (𝟙 P.base) ≫ F.map = embedding.map (𝟙 P.base) ≫ G.map at he
  rw [embedding.map_id, Category.id_comp, Category.id_comp, hF, hG] at he
  exact (cancel_epi P.quotient).mp he

theorem uncurry_surjective (R : InternalEquivalence X) (S : InternalEquivalence Y)
    [IsPartitioned X] {Z : RealizabilityObject.{u, max u v} p}
    (h : RealizabilityObject.product Z R.quotient ⟶ S.quotient) :
    ∃ m : Z ⟶ R.functionObject S, R.uncurry S m = h := by
  let P := partitionedPresentation Z
  let k := productCover P.quotient R.projection
  obtain ⟨f', hf'⟩ := RealizabilityObject.exists_lift_of_partitioned S.projection (k ≫ h)
  let f := embedding.preimage f'
  have hf : quotientMap f ≫ S.projection = k ≫ h :=
    (congrArg (fun f => f ≫ S.projection) (embedding.map_preimage f')).trans hf'
  have hk₀ : quotientMap (R.familyLeft P.base) ≫ k =
      quotientMap (R.familyRight P.base) ≫ k := by
    have hc := productCover_condition (discrete P.base) R P.quotient (by rfl)
    rwa [discrete_crossLeft, discrete_crossRight] at hc
  have hf₀ := quotient_precomp_congr S (R.familyLeft P.base) (R.familyRight P.base)
    f k h hf hk₀
  let F := R.familyOfMap S f hf₀
  have heval : F.eval = f := familyOfMap_eval R S f hf₀
  have hk := productCover_condition P.equivalence R P.quotient P.kernelPair.w
  have hf₁ := quotient_precomp_congr S (P.equivalence.crossLeft R)
    (P.equivalence.crossRight R) f k h hf hk
  have hF : (F.precomp P.equivalence.left).map = (F.precomp P.equivalence.right).map :=
    FunctionFamily.maps_eq_of_cross P.equivalence F F (by rw [heval]; exact hf₁)
  rw [← F.precomp_map, ← F.precomp_map] at hF
  let hc := IsKernelPair.toCoequalizer' P.kernelPair
  let m := hc.desc (Cofork.ofπ F.map hF)
  have hm : P.quotient ≫ m = F.map := Cofork.IsColimit.π_desc hc
  refine ⟨m, (cancel_epi k).mp ?_⟩
  rw [R.family_uncurry S P.quotient m F hm, heval]
  exact hf

noncomputable def curry (R : InternalEquivalence X) (S : InternalEquivalence Y)
    [IsPartitioned X] {Z : RealizabilityObject.{u, max u v} p}
    (h : RealizabilityObject.product Z R.quotient ⟶ S.quotient) : Z ⟶ R.functionObject S :=
  Classical.choose (R.uncurry_surjective S h)

theorem uncurry_curry (R : InternalEquivalence X) (S : InternalEquivalence Y)
    [IsPartitioned X] {Z : RealizabilityObject.{u, max u v} p}
    (h : RealizabilityObject.product Z R.quotient ⟶ S.quotient) :
    R.uncurry S (R.curry S h) = h := Classical.choose_spec (R.uncurry_surjective S h)

noncomputable def exponentialHomEquiv (R : InternalEquivalence X) (S : InternalEquivalence Y)
    [IsPartitioned X] (Z : RealizabilityObject.{u, max u v} p) :
    (RealizabilityObject.product Z R.quotient ⟶ S.quotient) ≃ (Z ⟶ R.functionObject S) where
  toFun := R.curry S
  invFun := R.uncurry S
  left_inv := R.uncurry_curry S
  right_inv f := R.uncurry_injective S _ f (R.uncurry_curry S (R.uncurry S f))

end EffectiveTopos.Assembly.InternalEquivalence
