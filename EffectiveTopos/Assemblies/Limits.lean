module

public import EffectiveTopos.Assemblies.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Finite limits of assemblies

Products use Church pairs of realizers. Subassemblies inherit their realizers,
so equalizers and pullbacks have the usual underlying sets. Every universal map
is tracked; no underlying function is promoted to a morphism without a tracker.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

/-- The singleton assembly, realized by every PCA element. -/
def unit (p : PartialCombinatoryAlgebra A) : Assembly.{u, v} p where
  Carrier := PUnit
  realizes := fun _ _ => True
  inhabited := fun _ => ⟨p.k, trivial⟩

/-- The unique morphism to the singleton assembly. -/
def toUnit (X : Assembly.{u, v} p) : X ⟶ unit p := const X PUnit.unit

def unitIsTerminal : IsTerminal (unit.{u, v} p) :=
  IsTerminal.ofUniqueHom toUnit fun _ _ => Hom.ext fun _ =>
    @Subsingleton.elim PUnit _ _ _

instance : HasTerminal (Assembly.{u, v} p) := unitIsTerminal.hasTerminal

/-- Restrict an assembly to a subset without changing its realizers. -/
def restrict (X : Assembly.{u, v} p) (P : X → Prop) : Assembly.{u, v} p where
  Carrier := {x : X // P x}
  realizes := fun a x => X.realizes a x.val
  inhabited := fun x => X.inhabited x.val

def inclusion (X : Assembly.{u, v} p) (P : X → Prop) : restrict X P ⟶ X where
  toFun := Subtype.val
  tracked := ⟨p.identity, fun a x hx => ⟨a, by simp, hx⟩⟩

@[simp]
theorem inclusion_apply (X : Assembly.{u, v} p) (P : X → Prop) (x : restrict X P) :
    inclusion X P x = x.val := rfl

instance (X : Assembly.{u, v} p) (P : X → Prop) : Mono (inclusion X P) :=
  mono_of_injective _ Subtype.val_injective

def restrictLift {X Y : Assembly.{u, v} p} (P : Y → Prop) (f : X ⟶ Y) (hf : ∀ x, P (f x)) :
    X ⟶ restrict Y P where
  toFun := fun x => ⟨f x, hf x⟩
  tracked := f.tracked

@[simp]
theorem restrictLift_apply {X Y : Assembly.{u, v} p} (P : Y → Prop) (f : X ⟶ Y)
    (hf : ∀ x, P (f x)) (x : X) : (restrictLift P f hf x).val = f x := rfl

/-- Realizers of a product are pairs of realizers of its components. -/
def product (X Y : Assembly.{u, v} p) : Assembly.{u, v} p where
  Carrier := X × Y
  realizes := fun r x => ∃ a b, r = p.pair a b ∧ X.realizes a x.1 ∧ Y.realizes b x.2
  inhabited := by
    rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨b, hb⟩ := Y.inhabited y
    exact ⟨p.pair a b, a, b, rfl, ha, hb⟩

def fst (X Y : Assembly.{u, v} p) : product X Y ⟶ X where
  toFun := Prod.fst
  tracked := by
    refine ⟨p.first, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, _⟩
    exact ⟨a, by simp, ha⟩

def snd (X Y : Assembly.{u, v} p) : product X Y ⟶ Y where
  toFun := Prod.snd
  tracked := by
    refine ⟨p.second, ?_⟩
    rintro _ x ⟨a, b, rfl, _, hb⟩
    exact ⟨b, by simp, hb⟩

@[simp] theorem fst_apply (X Y : Assembly.{u, v} p) (x : product X Y) : fst X Y x = x.1 := rfl
@[simp] theorem snd_apply (X Y : Assembly.{u, v} p) (x : product X Y) : snd X Y x = x.2 := rfl

def pairLift {X Y Z : Assembly.{u, v} p} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ product X Y where
  toFun := fun z => (f z, g z)
  tracked := by
    obtain ⟨r, hr⟩ := f.tracked
    obtain ⟨s, hs⟩ := g.tracked
    refine ⟨p.fanout r s, fun a z hz => ?_⟩
    obtain ⟨b, hb, hbx⟩ := hr a z hz
    obtain ⟨c, hc, hcy⟩ := hs a z hz
    refine ⟨p.pair b c, ?_, b, c, rfl, hbx, hcy⟩
    rw [p.app_fanout]
    exact Part.mem_bind_iff.mpr ⟨b, hb, Part.mem_map (p.pair b) hc⟩

@[simp]
theorem pairLift_apply {X Y Z : Assembly.{u, v} p} (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z) :
    pairLift f g z = (f z, g z) := rfl

@[simp] theorem pairLift_fst {X Y Z : Assembly.{u, v} p} (f : Z ⟶ X) (g : Z ⟶ Y) :
    pairLift f g ≫ fst X Y = f := Hom.ext fun _ => rfl

@[simp] theorem pairLift_snd {X Y Z : Assembly.{u, v} p} (f : Z ⟶ X) (g : Z ⟶ Y) :
    pairLift f g ≫ snd X Y = g := Hom.ext fun _ => rfl

def productIsLimit (X Y : Assembly.{u, v} p) : IsLimit (BinaryFan.mk (fst X Y) (snd X Y)) :=
  BinaryFan.IsLimit.mk _ pairLift
    (fun _ _ => Hom.ext fun _ => rfl)
    (fun _ _ => Hom.ext fun _ => rfl)
    (fun _ _ _ h₁ h₂ => Hom.ext fun x =>
      Prod.ext (congrArg (fun k => k x) h₁) (congrArg (fun k => k x) h₂))

instance (X Y : Assembly.{u, v} p) : HasBinaryProduct X Y :=
  HasLimit.mk ⟨_, productIsLimit X Y⟩

/-- The pullback has the usual fiber product as its underlying set. -/
def fiber {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) : Assembly.{u, v} p :=
  restrict (product X Y) (fun xy => f xy.1 = g xy.2)

def fiberFst {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) : fiber f g ⟶ X :=
  inclusion _ _ ≫ fst X Y

def fiberSnd {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) : fiber f g ⟶ Y :=
  inclusion _ _ ≫ snd X Y

@[simp]
theorem fiberFst_apply {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) (x : fiber f g) :
    fiberFst f g x = x.val.1 := rfl

@[simp]
theorem fiberSnd_apply {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) (x : fiber f g) :
    fiberSnd f g x = x.val.2 := rfl

theorem fiber_condition {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) :
    fiberFst f g ≫ f = fiberSnd f g ≫ g := Hom.ext fun x => x.property

def fiberLift {X Y Z W : Assembly.{u, v} p} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) : W ⟶ fiber f g :=
  restrictLift _ (pairLift a b) fun w => congrArg (fun k => k w) h

@[simp]
theorem fiberLift_apply {X Y Z W : Assembly.{u, v} p} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) (w : W) :
    (fiberLift a b h w).val = (a w, b w) := rfl

def fiberIsLimit {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (PullbackCone.mk (fiberFst f g) (fiberSnd f g) (fiber_condition f g)) :=
  PullbackCone.IsLimit.mk _ (fun s => fiberLift s.fst s.snd s.condition)
    (fun _ => Hom.ext fun _ => rfl) (fun _ => Hom.ext fun _ => rfl)
    (fun _ _ h₁ h₂ => Hom.ext fun x => Subtype.ext
      (Prod.ext (congrArg (fun k => k x) h₁) (congrArg (fun k => k x) h₂)))

theorem fiberIsPullback {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (fiberFst f g) (fiberSnd f g) f g :=
  ⟨⟨fiber_condition f g⟩, ⟨fiberIsLimit f g⟩⟩

instance {X Y Z : Assembly.{u, v} p} (f : X ⟶ Z) (g : Y ⟶ Z) : HasPullback f g :=
  HasLimit.mk ⟨_, fiberIsLimit f g⟩

instance : HasPullbacks (Assembly.{u, v} p) := hasPullbacks_of_hasLimit_cospan _

/-- Assemblies have all finite limits, with their full categorical universal properties. -/
instance : HasFiniteLimits (Assembly.{u, v} p) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

end

end EffectiveTopos.Assembly
