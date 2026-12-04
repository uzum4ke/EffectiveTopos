module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Complete
public import EffectiveTopos.Computability.Combinators

/-! # Distinct Boolean selectors in the native PCA -/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

theorem native_booleans_distinct : nativeAlgebra.k ≠ nativeAlgebra.falsehood := by
  intro h
  have he := nativeAlgebra.k_rule 0 1
  rw [h, nativeAlgebra.falsehood_rule] at he
  have : (1 : ℕ) = 0 := Part.some_injective he
  omega

end EffectiveTopos.Computability.TuringMachine
