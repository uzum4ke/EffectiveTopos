module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Complete

/-!
# Translations of application programs

The input and output realizers are unchanged; only the index of the program
running on those realizers is translated. The native/reference translations
are computable and preserve the complete partial value, including divergence.
-/

@[expose] public section

namespace EffectiveTopos.Computability

structure ApplicationTranslation {A : Type*} (p q : PartialCombinatoryAlgebra A) where
  index : A → A
  app_spec (e a : A) : q.app (index e) a = p.app e a

namespace NumberingComparison

noncomputable section

def toReference : ApplicationTranslation TuringMachine.nativeAlgebra Kleene.algebra where
  index := TuringMachine.referenceIndex
  app_spec e a := by
    change Kleene.app (TuringMachine.referenceIndex e) a = TuringMachine.nativeAlgebra.app e a
    rw [TuringMachine.nativeAlgebra_app]
    exact TuringMachine.referenceIndex_spec e a

def toNative : ApplicationTranslation Kleene.algebra TuringMachine.nativeAlgebra where
  index := TuringMachine.reverseCompilerExists.choose
  app_spec e a := by
    rw [TuringMachine.nativeAlgebra_app]
    exact TuringMachine.reverseCompilerExists.choose_spec.2 e a

theorem toReference_computable : Computable toReference.index :=
  TuringMachine.referenceIndex_primrec.to_comp

theorem toNative_computable : Computable toNative.index :=
  TuringMachine.reverseCompilerExists.choose_spec.1

end

end NumberingComparison

end EffectiveTopos.Computability
