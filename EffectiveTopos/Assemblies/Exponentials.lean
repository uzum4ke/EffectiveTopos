module

public import EffectiveTopos.Assemblies.Limits
public import EffectiveTopos.Computability.Abstraction

/-!
# Tracked function assemblies

An exponential's elements are tracked functions, and its realizers are
exactly their trackers. Currying uses nested bracket abstraction, retaining
one uniform program for the entire family.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

abbrev exponential (X Y : Assembly.{u, max u v} p) : Assembly.{u, max u v} p where
  Carrier := Hom X Y
  realizes r f := Tracks r f
  inhabited f := f.tracked

def evaluation (X Y : Assembly.{u, max u v} p) : product (exponential X Y) X ⟶ Y where
  toFun fx := fx.1 fx.2
  tracked := by
    refine ⟨p.sApply p.first p.second, ?_⟩
    rintro _ ⟨f, x⟩ ⟨r, a, rfl, hr, ha⟩
    obtain ⟨b, hb, hby⟩ := hr a x ha
    exact ⟨b, by simpa only [p.app_sApply, p.first_pair, p.second_pair,
      Part.bind_some] using hb, hby⟩

noncomputable def curry {X Y Z : Assembly.{u, max u v} p}
    (h : product Z X ⟶ Y) : Z ⟶ exponential X Y := by
  classical
  let r := Classical.choose h.tracked
  have hr := Classical.choose_spec h.tracked
  refine {
    toFun z := {
      toFun x := h (z, x)
      tracked := by
        obtain ⟨a, ha⟩ := Z.inhabited z
        refine ⟨p.curryPairAt r a, fun b x hb => ?_⟩
        obtain ⟨c, hc, hcy⟩ := hr (p.pair a b) (z, x) ⟨a, b, rfl, ha, hb⟩
        exact ⟨c, by simpa only [p.app_curryPairAt] using hc, hcy⟩ }
    tracked := ⟨p.curryPair r, fun a z ha => ?_⟩ }
  refine ⟨p.curryPairAt r a, by simp, fun b x hb => ?_⟩
  obtain ⟨c, hc, hcy⟩ := hr (p.pair a b) (z, x) ⟨a, b, rfl, ha, hb⟩
  exact ⟨c, by simpa only [p.app_curryPairAt] using hc, hcy⟩

@[simp] theorem curry_apply {X Y Z : Assembly.{u, max u v} p}
    (h : product Z X ⟶ Y) (z : Z) (x : X) : curry h z x = h (z, x) := rfl

def uncurry {X Y Z : Assembly.{u, max u v} p} (f : Z ⟶ exponential X Y) :
    product Z X ⟶ Y := pairLift (fst Z X ≫ f) (snd Z X) ≫ evaluation X Y

@[simp] theorem uncurry_apply {X Y Z : Assembly.{u, max u v} p}
    (f : Z ⟶ exponential X Y) (z : Z) (x : X) : uncurry f (z, x) = f z x := rfl

noncomputable def exponentialHomEquiv (X Y Z : Assembly.{u, max u v} p) :
    (product Z X ⟶ Y) ≃ (Z ⟶ exponential X Y) where
  toFun := curry
  invFun := uncurry
  left_inv _ := Hom.ext fun _ => rfl
  right_inv _ := Hom.ext fun _ => Hom.ext fun _ => rfl

end EffectiveTopos.Assembly
