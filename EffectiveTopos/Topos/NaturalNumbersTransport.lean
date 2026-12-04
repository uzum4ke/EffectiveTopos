module

public import EffectiveTopos.Topos.NaturalNumbersObject
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Transport of natural numbers objects

Equivalences preserve the full recursion and uniqueness property. Changing
the chosen terminal and numerical objects by isomorphisms also preserves it.
-/

@[expose] public section

universe u v u' v'

namespace EffectiveTopos

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace IsNaturalNumbersObject

noncomputable def mapTerminal (e : C ≌ D) {one : C} (h : IsTerminal one) :
    IsTerminal (e.functor.obj one) :=
  (isLimitMapConeEmptyConeEquiv e.functor _) (isLimitOfPreserves e.functor h)

theorem ofEquivalence (e : C ≌ D) {one N : C} {t : IsTerminal one}
    {zero : one ⟶ N} {succ : N ⟶ N} (h : IsNaturalNumbersObject t zero succ) :
    IsNaturalNumbersObject (mapTerminal e t) (e.functor.map zero) (e.functor.map succ) where
  recursion X z s := by
    let adj := e.toAdjunction
    let a := (adj.homEquiv one X) z
    obtain ⟨r, hr, hu⟩ := h.recursion (e.inverse.obj X) a (e.inverse.map s)
    let f := (adj.homEquiv N X).symm r
    have hf : e.functor.map zero ≫ f = z ∧ e.functor.map succ ≫ f = f ≫ s := by
      constructor
      · apply (adj.homEquiv one X).injective
        rw [adj.homEquiv_naturality_left]
        simpa only [f, Equiv.apply_symm_apply] using hr.1
      · apply (adj.homEquiv N X).injective
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
        simpa only [f, Equiv.apply_symm_apply] using hr.2
    refine ⟨f, hf, fun g hg => ?_⟩
    apply (adj.homEquiv N X).injective
    simp only [f, Equiv.apply_symm_apply]
    apply hu
    constructor
    · rw [← adj.homEquiv_naturality_left, hg.1]
    · rw [← adj.homEquiv_naturality_left, hg.2, adj.homEquiv_naturality_right]

theorem ofIso {one N : C} {t : IsTerminal one} {zero : one ⟶ N} {succ : N ⟶ N}
    (h : IsNaturalNumbersObject t zero succ) {one' N' : C} (i : one ≅ one') (j : N ≅ N') :
    IsNaturalNumbersObject (t.ofIso i) (i.inv ≫ zero ≫ j.hom) (j.inv ≫ succ ≫ j.hom) where
  recursion X z s := by
    obtain ⟨r, hr, hu⟩ := h.recursion X (i.hom ≫ z) s
    refine ⟨j.inv ≫ r, ?_, fun g hg => ?_⟩
    · constructor
      · simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [hr.1]
        simp
      · simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [hr.2]
    · have he : j.hom ≫ g = r := by
        apply hu
        constructor
        · have hz := congrArg (fun k => i.hom ≫ k) hg.1
          simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hz
        · have hs := congrArg (fun k => j.hom ≫ k) hg.2
          simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hs
      rw [← he]
      simp

end IsNaturalNumbersObject

namespace NaturalNumbersObject

noncomputable def mapEquivalence (M : NaturalNumbersObject C) (e : C ≌ D) :
    NaturalNumbersObject D where
  one := e.functor.obj M.one
  isTerminal := IsNaturalNumbersObject.mapTerminal e M.isTerminal
  N := e.functor.obj M.N
  zero := e.functor.map M.zero
  succ := e.functor.map M.succ
  isNaturalNumbersObject := M.isNaturalNumbersObject.ofEquivalence e

def ofIso (M : NaturalNumbersObject C) {one N : C} (i : M.one ≅ one) (j : M.N ≅ N) :
    NaturalNumbersObject C where
  one := one
  isTerminal := M.isTerminal.ofIso i
  N := N
  zero := i.inv ≫ M.zero ≫ j.hom
  succ := j.inv ≫ M.succ ≫ j.hom
  isNaturalNumbersObject := M.isNaturalNumbersObject.ofIso i j

end NaturalNumbersObject

end EffectiveTopos
