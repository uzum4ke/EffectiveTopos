module

public import EffectiveTopos.Computability.TuringMachine.Compiler.NativeBody
public import EffectiveTopos.Computability.TuringMachine.Bridge

/-!
# The native computability comparison

A fixed verified register interpreter is compiled into the native finite-table
Post–Turing model. A primitive-recursive straight-line loader inserts its
reference index while preserving binary input. The resulting total computable
translation preserves complete partial values, and discharges the remaining
hypothesis in the native universality, s-m-n, and PCA constructions.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

open Compiler

/-- Uniform reverse compilation into the original fixed native machine model. -/
theorem reverseCompilerExists : ReverseCompilerExists := by
  obtain ⟨U⟩ := exists_universal_register_program
  obtain ⟨p, hp⟩ := U.exists_native_body
  let translate := fun e => Encodable.encode (Prefix.description p (Loader.actions U.bound e))
  have hc : Computable translate :=
    ((Prefix.code_primrec p).comp (Loader.actions_primrec U.bound)).to_comp
  refine ⟨translate, hc, fun e n => ?_⟩
  change universal (Encodable.encode (Prefix.description p (Loader.actions U.bound e))) n = _
  simp only [universal, Prefix.decode_code]
  rw [Prefix.eval_prefix]
  exact hp e n

/-- Every partial-recursive numerical function has an index in the native numbering. -/
theorem exists_native_index {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ e, universal e = f :=
  exists_native_index_of_reverse reverseCompilerExists hf

/-- The native parameter theorem includes a native index for its total specializer. -/
theorem native_smn :
    ∃ specialize : ℕ → ℕ → ℕ, Computable₂ specialize ∧
      (∀ e a b, universal (specialize e a) b = universal e (Nat.pair a b)) ∧
      ∃ s, ∀ e a, universal s (Nat.pair e a) = Part.some (specialize e a) :=
  native_smn_of_reverse reverseCompilerExists

/-- A genuine finite transition table is universal for the native numbering. -/
theorem native_universal :
    ∃ p : Program, ∀ e n, p.eval (Nat.pair e n) = universal e n :=
  native_universal_of_reverse reverseCompilerExists

/-- Kleene's first algebra in the original finite-table numbering. -/
theorem native_pca : ∃ p : PartialCombinatoryAlgebra ℕ, p.app = universal :=
  native_pca_of_reverse reverseCompilerExists


/-- The native PCA, with application fixed to the native machine evaluator. -/
noncomputable def nativeAlgebra : PartialCombinatoryAlgebra ℕ := native_pca.choose

@[simp]
theorem nativeAlgebra_app : nativeAlgebra.app = universal := native_pca.choose_spec

/-- Computable translations in both directions preserve values and divergence. -/
theorem computable_comparison : ∃ toReference toNative : ℕ → ℕ,
    Computable toReference ∧ Computable toNative ∧
      (∀ e n, Kleene.app (toReference e) n = universal e n) ∧
      (∀ e n, universal (toNative e) n = Kleene.app e n) := by
  obtain ⟨toNative, hn, hnative⟩ := reverseCompilerExists
  exact ⟨referenceIndex, toNative, referenceIndex_primrec.to_comp, hn,
    referenceIndex_spec, hnative⟩

end EffectiveTopos.Computability.TuringMachine
