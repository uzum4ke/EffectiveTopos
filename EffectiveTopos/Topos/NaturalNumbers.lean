module

public import EffectiveTopos.Topos.Projective
public import EffectiveTopos.ExactCompletion
public import EffectiveTopos.Assemblies.NaturalNumbers

/-!
# The natural numbers object of the effective topos

Recursion lifts to a partitioned assembly presentation. Uniqueness follows
by descending the assembly induction principle to subobjects of the number
object. Thus the quotient completion retains the full recursion property.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev naturalNumbers : NativeExactCompletion.{v} :=
  Assembly.quotientObject Assembly.naturalNumbers

abbrev naturalOne : NativeExactCompletion.{v} :=
  Assembly.quotientObject (Assembly.partitionedUnit TuringMachine.nativeAlgebra)

def naturalOneIsTerminal : IsTerminal naturalOne.{v} :=
  (isLimitMapConeEmptyConeEquiv Assembly.embedding _)
    (isLimitOfPreserves Assembly.embedding Assembly.partitionedUnitIsTerminal)

def naturalZero : naturalOne.{v} ⟶ naturalNumbers.{v} := Assembly.quotientMap Assembly.naturalZero

def naturalSucc : naturalNumbers.{v} ⟶ naturalNumbers.{v} :=
  Assembly.quotientMap Assembly.naturalSucc

theorem natural_recursion_exists (X : NativeExactCompletion.{v})
    (z : naturalOne.{v} ⟶ X) (s : X ⟶ X) :
    ∃ f : naturalNumbers.{v} ⟶ X, naturalZero ≫ f = z ∧ naturalSucc ≫ f = f ≫ s := by
  let P := partitionedPresentation X
  obtain ⟨z', hz⟩ := exists_lift_of_partitioned P.quotient z
  obtain ⟨s', hs⟩ := exists_lift_of_partitioned P.quotient (P.quotient ≫ s)
  let a := Assembly.embedding.preimage z'
  let b := Assembly.embedding.preimage s'
  let r := Assembly.naturalRec a b
  have ha : Assembly.embedding.map a = z' := Assembly.embedding.map_preimage _
  have hb : Assembly.embedding.map b = s' := Assembly.embedding.map_preimage _
  refine ⟨Assembly.quotientMap r ≫ P.quotient, ?_, ?_⟩
  · rw [← Category.assoc]
    change (Assembly.embedding.map Assembly.naturalZero ≫ Assembly.embedding.map r) ≫ _ = _
    rw [← Assembly.embedding.map_comp, Assembly.naturalRec_zero, ha]
    exact hz
  · change Assembly.embedding.map Assembly.naturalSucc ≫
        Assembly.embedding.map r ≫ P.quotient = _
    rw [← Category.assoc, ← Assembly.embedding.map_comp, Assembly.naturalRec_succ,
      Assembly.embedding.map_comp, Category.assoc, hb, hs, Category.assoc]
    rfl

theorem natural_recursion_unique (X : NativeExactCompletion.{v})
    (z : naturalOne.{v} ⟶ X) (s : X ⟶ X) (f g : naturalNumbers.{v} ⟶ X)
    (hf₀ : naturalZero ≫ f = z) (hf₁ : naturalSucc ≫ f = f ≫ s)
    (hg₀ : naturalZero ≫ g = z) (hg₁ : naturalSucc ≫ g = g ≫ s) : f = g := by
  let i := equalizer.ι f g
  let a := equalizer.lift naturalZero (hf₀.trans hg₀.symm)
  have hi : i ≫ f = i ≫ g := equalizer.condition f g
  let b : equalizer f g ⟶ equalizer f g := equalizer.lift (f := f) (g := g) (i ≫ naturalSucc) (by
    rw [Category.assoc, hf₁, ← Category.assoc, hi,
      Category.assoc, ← hg₁, ← Category.assoc])
  obtain ⟨U, e, m, hm⟩ := exists_assembly_subobject i
  change e.hom ≫ i = Assembly.embedding.map m at hm
  let a' := Assembly.embedding.preimage (a ≫ e.inv)
  let b' := Assembly.embedding.preimage (e.hom ≫ b ≫ e.inv)
  have ha : Assembly.embedding.map a' = a ≫ e.inv := Assembly.embedding.map_preimage _
  have hb : Assembly.embedding.map b' = e.hom ≫ b ≫ e.inv := Assembly.embedding.map_preimage _
  have ham : a' ≫ m = Assembly.naturalZero := by
    apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, ha, ← hm, ← Category.assoc,
      Category.assoc a, e.inv_hom_id, Category.comp_id]
    exact equalizer.lift_ι _ _
  have hbm : b' ≫ m = m ≫ Assembly.naturalSucc := by
    apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, Assembly.embedding.map_comp, hb, ← hm]
    simp only [Category.assoc, e.inv_hom_id_assoc]
    rw [equalizer.lift_ι]
    rfl
  let r := Assembly.naturalRec a' b'
  have hrm : r ≫ m = 𝟙 Assembly.naturalNumbers := by
    have h₀ : Assembly.naturalZero ≫ (r ≫ m) = Assembly.naturalZero := by
      rw [← Category.assoc, Assembly.naturalRec_zero, ham]
    have h₁ : Assembly.naturalSucc ≫ (r ≫ m) = (r ≫ m) ≫ Assembly.naturalSucc := by
      rw [← Category.assoc, Assembly.naturalRec_succ, Category.assoc, hbm, Category.assoc]
    exact (Assembly.naturalRec_unique _ _ (r ≫ m) h₀ h₁).trans
      (Assembly.naturalRec_unique _ _ (𝟙 _) (by simp) (by simp)).symm
  have : IsSplitEpi i := IsSplitEpi.mk' ⟨Assembly.quotientMap r ≫ e.hom, by
    rw [Category.assoc, hm]
    exact (map_fac Assembly.embedding r m (𝟙 _) hrm).trans (Assembly.embedding.map_id _)⟩
  exact (cancel_epi i).mp (equalizer.condition (f := f) (g := g))

theorem naturalNumbers_isNNO :
    IsNaturalNumbersObject naturalOneIsTerminal naturalZero.{v} naturalSucc.{v} where
  recursion X z s := by
    obtain ⟨f, hf₀, hf₁⟩ := natural_recursion_exists X z s
    exact ⟨f, ⟨hf₀, hf₁⟩, fun g hg =>
      natural_recursion_unique X z s g f hg.1 hg.2 hf₀ hf₁⟩

def naturalNumbersObject : NaturalNumbersObject NativeExactCompletion.{v} where
  one := naturalOne
  isTerminal := naturalOneIsTerminal
  N := naturalNumbers
  zero := naturalZero
  succ := naturalSucc
  isNaturalNumbersObject := naturalNumbers_isNNO

instance : HasNaturalNumbersObject NativeExactCompletion.{v} := ⟨⟨naturalNumbersObject⟩⟩

end

end EffectiveTopos.RealizabilityObject
