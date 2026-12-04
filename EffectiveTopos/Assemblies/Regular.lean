module

public import EffectiveTopos.Assemblies.Limits
public import Mathlib.CategoryTheory.RegularCategory.Basic

/-!
# Regularity of assemblies

A cover admits a uniform realizer-lifting program. Every morphism factors
through its image assembly as a cover followed by a mono. Covers are precisely
the regular epimorphisms, are coequalizers of their kernel pairs, and are stable
under pullback. These results instantiate mathlib's `CategoryTheory.Regular`.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

/-- A cover uniformly lifts every target realizer to a realizer of some preimage.
Underlying surjectivity alone does not express this computational requirement. -/
def Cover {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : Prop :=
  ∃ r, ∀ b y, Y.realizes b y →
    ∃ x a, f x = y ∧ a ∈ p.app r b ∧ X.realizes a x

theorem Cover.surjective {X Y : Assembly.{u, v} p} {f : X ⟶ Y} (hf : Cover f) :
    Function.Surjective f := by
  obtain ⟨r, hr⟩ := hf
  intro y
  obtain ⟨b, hb⟩ := Y.inhabited y
  obtain ⟨x, _, hxy, _, _⟩ := hr b y hb
  exact ⟨x, hxy⟩

theorem Cover.comp {X Y Z : Assembly.{u, v} p} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Cover f) (hg : Cover g) : Cover (f ≫ g) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨p.compose r s, fun c z hz => ?_⟩
  obtain ⟨y, b, hy, hb, hby⟩ := hs c z hz
  obtain ⟨x, a, hx, ha, hax⟩ := hr b y hby
  refine ⟨x, a, by simp [hx, hy], ?_, hax⟩
  rw [p.app_compose]
  exact Part.mem_bind_iff.mpr ⟨b, hb, ha⟩

theorem cover_of_isIso {X Y : Assembly.{u, v} p} (f : X ⟶ Y) [IsIso f] : Cover f := by
  obtain ⟨r, hr⟩ := (inv f).tracked
  refine ⟨r, fun b y hy => ?_⟩
  obtain ⟨a, ha, hax⟩ := hr b y hy
  refine ⟨inv f y, a, ?_, ha, hax⟩
  exact congrArg (fun k => k y) (IsIso.inv_hom_id f)

/-- The image retains realizers from the source, not arbitrary target realizers. -/
def image {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : Assembly.{u, v} p where
  Carrier := {y : Y // ∃ x, f x = y}
  realizes := fun a y => ∃ x, f x = y.val ∧ X.realizes a x
  inhabited := by
    rintro ⟨y, x, rfl⟩
    obtain ⟨a, ha⟩ := X.inhabited x
    exact ⟨a, x, rfl, ha⟩

def toImage {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : X ⟶ image f where
  toFun := fun x => ⟨f x, x, rfl⟩
  tracked := ⟨p.identity, fun a x hx => ⟨a, by simp, x, rfl, hx⟩⟩

def imageι {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : image f ⟶ Y where
  toFun := Subtype.val
  tracked := by
    obtain ⟨r, hr⟩ := f.tracked
    refine ⟨r, ?_⟩
    rintro a y ⟨x, hx, hax⟩
    obtain ⟨b, hb, hby⟩ := hr a x hax
    exact ⟨b, hb, hx ▸ hby⟩

@[simp] theorem toImage_apply {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (x : X) :
    (toImage f x).val = f x := rfl

@[simp] theorem imageι_apply {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (y : image f) :
    imageι f y = y.val := rfl

@[simp] theorem image_fac {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : toImage f ≫ imageι f = f := rfl

instance {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : Mono (imageι f) :=
  mono_of_injective _ Subtype.val_injective

theorem cover_toImage {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : Cover (toImage f) := by
  refine ⟨p.identity, ?_⟩
  rintro a y ⟨x, hx, hax⟩
  exact ⟨x, a, Subtype.ext hx, by simp, hax⟩

/-- Descent along a cover for a tracked function constant on its fibers. -/
def coverDesc {X Y Z : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) (g : X ⟶ Z)
    (hg : ∀ x x', f x = f x' → g x = g x') : Y ⟶ Z where
  toFun := fun y => g (Classical.choose (hf.surjective y))
  tracked := by
    have hlift := hf
    obtain ⟨r, hr⟩ := hlift
    obtain ⟨s, hs⟩ := g.tracked
    refine ⟨p.compose s r, fun b y hy => ?_⟩
    obtain ⟨x, a, hx, ha, hax⟩ := hr b y hy
    obtain ⟨c, hc, hcz⟩ := hs a x hax
    refine ⟨c, ?_, ?_⟩
    · rw [p.app_compose]
      exact Part.mem_bind_iff.mpr ⟨a, ha, hc⟩
    · change Z.realizes c (g (Classical.choose (hf.surjective y)))
      exact (hg x (Classical.choose (hf.surjective y))
        (hx.trans (Classical.choose_spec (hf.surjective y)).symm)) ▸ hcz

@[simp]
theorem coverDesc_fac {X Y Z : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) (g : X ⟶ Z)
    (hg : ∀ x x', f x = f x' → g x = g x') : f ≫ coverDesc f hf g hg = g :=
  Hom.ext fun x => hg _ x (Classical.choose_spec (hf.surjective (f x)))

/-- Every cover is the coequalizer of its explicit kernel pair. -/
def coverRegularEpi {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) : RegularEpi f where
  W := fiber f f
  left := fiberFst f f
  right := fiberSnd f f
  w := fiber_condition f f
  isColimit := Cofork.IsColimit.mk _
    (fun s => coverDesc f hf s.π fun x x' hx =>
      congrArg (fun k => k ⟨(x, x'), hx⟩) s.condition)
    (fun _ => coverDesc_fac _ _ _ _)
    (fun _ _ h => (epi_of_surjective f hf.surjective).left_cancellation _ _
      (h.trans (coverDesc_fac _ _ _ _).symm))

theorem isRegularEpi_of_cover {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Cover f) :
    IsRegularEpi f := isRegularEpi_of_regularEpi (coverRegularEpi f hf)

instance {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : IsRegularEpi (toImage f) :=
  isRegularEpi_of_cover _ (cover_toImage f)

/-- A regular epimorphism has a uniform realizer-lifting program. -/
theorem cover_of_isRegularEpi {X Y : Assembly.{u, v} p} (f : X ⟶ Y) [IsRegularEpi f] :
    Cover f := by
  have : IsIso (imageι f) := ExtremalEpi.isIso f (toImage f) (imageι f) (image_fac f)
  simpa only [image_fac] using (cover_toImage f).comp (cover_of_isIso (imageι f))

theorem isRegularEpi_iff_cover {X Y : Assembly.{u, v} p} (f : X ⟶ Y) :
    IsRegularEpi f ↔ Cover f :=
  ⟨fun _ => cover_of_isRegularEpi f, isRegularEpi_of_cover f⟩

/-- The explicit image factorization is a regular epi followed by a mono. -/
def imageFactorisation {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : StrongEpiMonoFactorisation f where
  I := image f
  e := toImage f
  m := imageι f

/-- Every kernel pair has a coequalizer, given by the image of its morphism. -/
theorem hasCoequalizer_of_isKernelPair {X Y R : Assembly.{u, v} p} {f : X ⟶ Y}
    {a b : R ⟶ X} (h : IsKernelPair f a b) : HasCoequalizer a b := by
  have h' : IsKernelPair (toImage f) a b :=
    IsKernelPair.cancel_right_of_mono (f₂ := imageι f) (by simpa only [image_fac] using h)
  exact HasColimit.mk ⟨Cofork.ofπ (toImage f) h'.w, h'.toCoequalizer'⟩

/-- Pulling back a cover preserves the uniform lifting of realizers. -/
theorem cover_fiberSnd {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : Cover f) : Cover (fiberSnd f g) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := g.tracked
  refine ⟨p.fanout (p.compose r s) p.identity, fun b y hy => ?_⟩
  obtain ⟨c, hc, hcz⟩ := hs b y hy
  obtain ⟨x, a, hx, ha, hax⟩ := hr c (g y) hcz
  refine ⟨⟨(x, y), hx⟩, p.pair a b, rfl, ?_, a, b, rfl, hax, hy⟩
  rw [p.app_fanout]
  apply Part.mem_bind_iff.mpr
  refine ⟨a, ?_, ?_⟩
  · rw [p.app_compose]
    exact Part.mem_bind_iff.mpr ⟨c, hc, ha⟩
  · exact Part.mem_map (p.pair a) (by simp)

/-- Regular epimorphisms are stable under arbitrary categorical pullbacks. -/
theorem regularEpiIsStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange (.regularEpi (Assembly.{u, v} p)) := by
  apply MorphismProperty.IsStableUnderBaseChange.of_forall_exists_isPullback
  intro X Y Z f g _ hg
  have : IsRegularEpi g := hg
  exact ⟨fiber g f, fiberSnd g f, fiberFst g f, (fiberIsPullback g f).flip,
    isRegularEpi_of_cover _ (cover_fiberSnd g f (cover_of_isRegularEpi g))⟩

/-- The category of assemblies over any PCA is regular. -/
instance : Regular (Assembly.{u, v} p) where
  hasCoequalizer_of_isKernelPair := hasCoequalizer_of_isKernelPair
  regularEpiIsStableUnderBaseChange := regularEpiIsStableUnderBaseChange

end

end EffectiveTopos.Assembly
