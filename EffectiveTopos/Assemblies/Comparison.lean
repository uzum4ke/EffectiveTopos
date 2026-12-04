module

public import EffectiveTopos.Computability.NumberingComparison
public import EffectiveTopos.Assemblies
public import EffectiveTopos.ExactCompletion.ExactCategory
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Equivalence of the native and reference assembly categories

Carriers, realization predicates and underlying functions are retained exactly.
Trackers are translated with the verified compiler or interpreter. The two
round trips are naturally isomorphic to the identity independently of whether
the translations return the original numerical program indices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p q : PartialCombinatoryAlgebra A}

def retarget (t : ApplicationTranslation p q) : Assembly.{u, v} p ⥤ Assembly.{u, v} q where
  obj X := {
    Carrier := X
    realizes := X.realizes
    inhabited := X.inhabited }
  map f := {
    toFun := f.toFun
    tracked := by
      obtain ⟨r, hr⟩ := f.tracked
      refine ⟨t.index r, fun a x ha => ?_⟩
      obtain ⟨b, hb, hy⟩ := hr a x ha
      exact ⟨b, by rwa [t.app_spec], hy⟩ }
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

@[simp] theorem retarget_realizes (t : ApplicationTranslation p q)
    (X : Assembly.{u, v} p) (a : A) (x : X) :
    ((retarget t).obj X).realizes a x ↔ X.realizes a x := Iff.rfl

@[simp] theorem retarget_map_apply (t : ApplicationTranslation p q)
    {X Y : Assembly.{u, v} p} (f : X ⟶ Y) (x : X) : (retarget t).map f x = f x := rfl

def retargetRoundTrip (t : ApplicationTranslation p q) (s : ApplicationTranslation q p) :
    retarget.{u, v} t ⋙ retarget s ≅ 𝟭 (Assembly.{u, v} p) :=
  NatIso.ofComponents (fun X => Iso.refl X) (by intro X Y f; exact Hom.ext fun _ => rfl)

def retargetEquivalence (t : ApplicationTranslation p q) (s : ApplicationTranslation q p) :
    Assembly.{u, v} p ≌ Assembly.{u, v} q :=
  CategoryTheory.Equivalence.mk (retarget t) (retarget s)
    (retargetRoundTrip t s).symm (retargetRoundTrip s t)

theorem retarget_cover (t : ApplicationTranslation p q) {X Y : Assembly.{u, v} p}
    (f : X ⟶ Y) (hf : Cover f) : Cover ((retarget t).map f) := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨t.index r, fun b y hy => ?_⟩
  obtain ⟨x, a, hxy, ha, hx⟩ := hr b y hy
  exact ⟨x, a, hxy, by rwa [t.app_spec], hx⟩

noncomputable def nativeReferenceEquivalence : NativeAssembly.{v} ≌ ReferenceAssembly.{v} :=
  retargetEquivalence NumberingComparison.toReference NumberingComparison.toNative

noncomputable instance : IsRegularFunctor nativeReferenceEquivalence.{v}.functor where
  map_regularEpi f := by
    intro hf
    exact isRegularEpi_of_cover _
      (retarget_cover NumberingComparison.toReference f (cover_of_isRegularEpi f))

noncomputable instance : IsRegularFunctor nativeReferenceEquivalence.{v}.inverse where
  map_regularEpi f := by
    intro hf
    exact isRegularEpi_of_cover _
      (retarget_cover NumberingComparison.toNative f (cover_of_isRegularEpi f))

end EffectiveTopos.Assembly
