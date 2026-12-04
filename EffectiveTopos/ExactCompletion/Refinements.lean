module

public import EffectiveTopos.ExactCompletion.Presentations

/-!
# Assembly pullbacks and refinements
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem cover_of_quotientMap_regularEpi {X Y : Assembly.{u, v} p} (f : X ⟶ Y)
    [IsRegularEpi (quotientMap f)] : Cover f := by
  have h := RealizabilityObject.full_image_of_regularEpi (quotientMap f)
  obtain ⟨r, hr⟩ := (Quotient.eq.mp h).2
  refine ⟨p.compose p.first r, fun b y hy => ?_⟩
  obtain ⟨_, hn, x, a, c, rfl, ⟨hx, ha⟩, _⟩ := hr b (y, y) ⟨rfl, hy⟩
  exact ⟨x, a, hx, by rw [p.app_compose]; exact Part.mem_bind hn (by simp), ha⟩

theorem reflect_regularEpi {X Y : Assembly.{u, v} p} (f : X ⟶ Y)
    [IsRegularEpi (quotientMap f)] : IsRegularEpi f :=
  isRegularEpi_of_cover f (cover_of_quotientMap_regularEpi f)

end EffectiveTopos.Assembly

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

structure AssemblyPullback {X : RealizabilityObject.{u, v} p}
    {B C : Assembly.{u, v} p} (f : Assembly.quotientObject B ⟶ X)
    (g : Assembly.quotientObject C ⟶ X) where
  source : Assembly.{u, v} p
  left : source ⟶ B
  right : source ⟶ C
  isPullback : IsPullback (Assembly.quotientMap left) (Assembly.quotientMap right) f g

theorem exists_assemblyPullback {X : RealizabilityObject.{u, v} p}
    {B C : Assembly.{u, v} p} (f : Assembly.quotientObject B ⟶ X)
    (g : Assembly.quotientObject C ⟶ X) : Nonempty (AssemblyPullback f g) := by
  let a := pullback.fst f g
  let b := pullback.snd f g
  let k := pairLift a b ≫ (Assembly.productComparisonIso B C).inv
  have : Mono (pairLift a b) := pairLift_mono a b
    { right_cancellation := by intro T x y h₁ h₂; exact pullback.hom_ext h₁ h₂ }
  have : Mono k := by dsimp [k]; infer_instance
  obtain ⟨R, i, _, _⟩ := exists_assembly_subobject k
  let l := Assembly.embedding.preimage (i.hom ≫ a)
  let r := Assembly.embedding.preimage (i.hom ≫ b)
  refine ⟨⟨R, l, r, ?_⟩⟩
  rw [show Assembly.quotientMap l = i.hom ≫ a from Assembly.embedding.map_preimage _,
    show Assembly.quotientMap r = i.hom ≫ b from Assembly.embedding.map_preimage _]
  exact IsPullback.of_iso_pullback
    ⟨by simp only [Category.assoc, a, b, pullback.condition]⟩ i rfl rfl

noncomputable def assemblyPullback {X : RealizabilityObject.{u, v} p}
    {B C : Assembly.{u, v} p} (f : Assembly.quotientObject B ⟶ X)
    (g : Assembly.quotientObject C ⟶ X) : AssemblyPullback f g :=
  Classical.choice (exists_assemblyPullback f g)

instance {X : RealizabilityObject.{u, v} p} {B C : Assembly.{u, v} p}
    (f : Assembly.quotientObject B ⟶ X) (g : Assembly.quotientObject C ⟶ X)
    [IsRegularEpi g] : IsRegularEpi (assemblyPullback f g).left := by
  have : IsRegularEpi (Assembly.quotientMap (assemblyPullback f g).left) :=
    regularEpi_of_isPullback (assemblyPullback f g).isPullback.flip
  exact Assembly.reflect_regularEpi _

instance {X : RealizabilityObject.{u, v} p} {B C : Assembly.{u, v} p}
    (f : Assembly.quotientObject B ⟶ X) (g : Assembly.quotientObject C ⟶ X)
    [IsRegularEpi f] : IsRegularEpi (assemblyPullback f g).right := by
  have : IsRegularEpi (Assembly.quotientMap (assemblyPullback f g).right) :=
    regularEpi_of_isPullback (assemblyPullback f g).isPullback
  exact Assembly.reflect_regularEpi _

end EffectiveTopos.RealizabilityObject
