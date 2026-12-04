module

public import EffectiveTopos.Assemblies.Regular
public import EffectiveTopos.Computability.TuringMachine.Compiler.Complete

/-!
# Assemblies over Kleene's first PCA

The assembly construction and its regularity theorem work over any PCA.
`NativeAssembly` specializes them to the original finite-table machine model;
`ReferenceAssembly` uses the reference partial-recursive numbering.
-/

@[expose] public section

universe v

namespace EffectiveTopos

open CategoryTheory

/-- Assemblies tracked by programs in the original finite-table machine model. -/
abbrev NativeAssembly := Assembly.{0, v} Computability.TuringMachine.nativeAlgebra

/-- Assemblies tracked by the reference partial-recursive numbering. -/
abbrev ReferenceAssembly := Assembly.{0, v} Computability.Kleene.algebra

namespace Assembly

/-- The numerical assembly in which each natural number realizes itself. -/
def numerals (p : Computability.PartialCombinatoryAlgebra ℕ) : Assembly.{0, 0} p where
  Carrier := ℕ
  realizes := Eq
  inhabited n := ⟨n, rfl⟩

/-- Every total computable numerical function gives a morphism of native assemblies.
Its tracker is a native machine index supplied by the verified compiler. -/
def nativeNumeralMap (f : ℕ → ℕ) (hf : Computable f) :
    numerals Computability.TuringMachine.nativeAlgebra ⟶
      numerals Computability.TuringMachine.nativeAlgebra where
  toFun := f
  tracked := by
    obtain ⟨r, hr⟩ := Computability.TuringMachine.exists_total_native_index_of_reverse
      Computability.TuringMachine.reverseCompilerExists hf
    refine ⟨r, ?_⟩
    intro a x hax
    change a = x at hax
    subst a
    refine ⟨f x, ?_, rfl⟩
    rw [Computability.TuringMachine.nativeAlgebra_app]
    exact Part.eq_some_iff.mp (hr x)

end Assembly

end EffectiveTopos
