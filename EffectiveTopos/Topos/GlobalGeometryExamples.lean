module

public import EffectiveTopos.Topos

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Global geometry integration checks -/

@[expose] public section

universe v

namespace EffectiveTopos.GlobalGeometryExamples

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

example : (globalSections : NativeEffectiveTopos.{v} ⥤ Type v) ⊣ constantObjects := globalAdjunction

example : PreservesFiniteLimits (globalSections : NativeEffectiveTopos.{v} ⥤ Type v) :=
  inferInstance

example : PreservesFiniteLimits
    (doubleNegationSheafification : NativeEffectiveTopos.{v} ⥤ _) := inferInstance

example : PreservesFiniteLimits
    (sheafReflector : NativeEffectiveTopos.{v} ⥤ _) := inferInstance

example : Type v ≌ DoubleNegationSheaves TuringMachine.nativeAlgebra := setsSheavesEquivalence _

example : NativeAssembly.{v} ≌ SeparatedObjects TuringMachine.nativeAlgebra :=
  assembliesSeparatedEquivalence _

example (X : NativeEffectiveTopos.{v}) :
    DoubleNegationSeparated X ↔
      ∃ P : NativeAssembly.{v}, Nonempty (X ≅ Assembly.quotientObject P) := separated_iff_assembly X

example (X : NativeEffectiveTopos.{v}) :
    DoubleNegationSheaf X ↔ IsIso (globalUnit X) := sheaf_iff_unit_iso

example {X Y : NativeEffectiveTopos.{v}} (h : DoubleNegationSheaf Y) (f : X ⟶ Y) :
    ∃! g : doubleNegationSheafification.obj X ⟶ Y, globalUnit X ≫ g = f := by
  obtain ⟨g, hg⟩ := (sheafification_unit_universal h).surjective f
  exact ⟨g, hg, fun k hk => (sheafification_unit_universal h).injective (hk.trans hg.symm)⟩

example : DoubleNegationSeparated naturalNumbers.{v} ∧ ¬ DoubleNegationSheaf naturalNumbers.{v} :=
  naturalNumbers_separated_not_sheaf

example : Function.Bijective (globalSections.map numericalToConstant.{v}) ∧
    ¬ IsIso numericalToConstant.{v} :=
  ⟨numericalToConstant_points_bijective, numericalToConstant_not_isIso⟩

end

end EffectiveTopos.GlobalGeometryExamples
