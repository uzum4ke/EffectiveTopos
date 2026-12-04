module

public import EffectiveTopos.Computability.Combinators
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Assemblies and tracked functions

An assembly over a PCA has an inhabited set of realizers for every element.
A morphism is an underlying function with a proof that one PCA element tracks
it uniformly. Trackers are witnesses, not part of morphism equality.
-/

@[expose] public section

universe u v

namespace EffectiveTopos

open Computability CategoryTheory

/-- A set equipped with a nonempty set of realizers for each element. -/
structure Assembly {A : Type u} (p : PartialCombinatoryAlgebra A) where
  Carrier : Type v
  realizes : A → Carrier → Prop
  inhabited : ∀ x, ∃ a, realizes a x

namespace Assembly

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

instance : CoeSort (Assembly.{u, v} p) (Type v) := ⟨Assembly.Carrier⟩

/-- A tracker must terminate on every realizer and return a realizer of the image. -/
def Tracks {X Y : Assembly.{u, v} p} (r : A) (f : X → Y) : Prop :=
  ∀ a x, X.realizes a x → ∃ b, b ∈ p.app r a ∧ Y.realizes b (f x)

/-- Tracked functions; the existential proof makes equality extensional. -/
structure Hom (X Y : Assembly.{u, v} p) where
  toFun : X → Y
  tracked : ∃ r, Tracks r toFun

instance {X Y : Assembly.{u, v} p} : FunLike (Hom X Y) X Y where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[ext]
theorem Hom.ext {X Y : Assembly.{u, v} p} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Identity is tracked by the identity combinator. -/
def Hom.id (X : Assembly.{u, v} p) : Hom X X where
  toFun := fun x => x
  tracked := ⟨p.identity, fun a x h => ⟨a, by simp, h⟩⟩

/-- Composition is tracked by composition of the two trackers. -/
def Hom.comp {X Y Z : Assembly.{u, v} p} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  toFun := g ∘ f
  tracked := by
    obtain ⟨r, hr⟩ := f.tracked
    obtain ⟨s, hs⟩ := g.tracked
    refine ⟨p.compose s r, fun a x hx => ?_⟩
    obtain ⟨b, hb, hby⟩ := hr a x hx
    obtain ⟨c, hc, hcz⟩ := hs b (f x) hby
    exact ⟨c, by rw [p.app_compose]; exact Part.mem_bind_iff.mpr ⟨b, hb, hc⟩, hcz⟩

instance : Category (Assembly.{u, v} p) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

instance : ConcreteCategory (Assembly.{u, v} p) Hom where
  hom f := f
  ofHom f := f

@[simp]
theorem id_apply (X : Assembly.{u, v} p) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp]
theorem comp_apply {X Y Z : Assembly.{u, v} p} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Constant functions are tracked by K applied to any realizer of their value. -/
noncomputable def const (X : Assembly.{u, v} p) {Y : Assembly.{u, v} p} (y : Y) : X ⟶ Y where
  toFun := fun _ => y
  tracked := by
    obtain ⟨b, hb⟩ := Y.inhabited y
    exact ⟨p.kApply b, fun _ _ _ => ⟨b, by simp, hb⟩⟩

@[simp]
theorem const_apply (X : Assembly.{u, v} p) {Y : Assembly.{u, v} p} (y : Y) (x : X) :
    const X y x = y := rfl

/-- Injective underlying functions give categorical monomorphisms. -/
theorem mono_of_injective {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono f where
  right_cancellation _ _ w := Hom.ext fun x => hf (congrArg (fun k => k x) w)

/-- Monomorphisms are exactly the injective tracked functions. -/
theorem mono_iff_injective {X Y : Assembly.{u, v} p} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x y h => ?_, mono_of_injective f⟩
  have hc : const X x ≫ f = const X y ≫ f := Hom.ext fun _ => h
  have he := (cancel_mono f).mp hc
  exact congrArg (fun k => k x) he

/-- Surjective underlying functions give categorical epimorphisms. -/
theorem epi_of_surjective {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (hf : Function.Surjective f) :
    Epi f where
  left_cancellation g h w := Hom.ext fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun k => k x) w

end Assembly

end EffectiveTopos
