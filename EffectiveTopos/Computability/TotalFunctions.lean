module

public import EffectiveTopos.Computability.TuringMachine.Compiler.Complete

/-!
# Total computable numerical functions

The native machine numbering represents precisely the total computable functions.
An index is a witness for a function, and is not part of function equality.
-/

@[expose] public section

namespace EffectiveTopos.Computability

/-- Ordinary numerical functions equipped with a proof of total computability. -/
structure TotalComputableFunction where
  toFun : ℕ → ℕ
  computable : Computable toFun

namespace TotalComputableFunction

instance : FunLike TotalComputableFunction ℕ ℕ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[ext] theorem ext {f g : TotalComputableFunction} (h : ∀ n, f n = g n) : f = g :=
  DFunLike.ext f g h

@[simp] theorem mk_apply (f : ℕ → ℕ) (hf : Computable f) (n : ℕ) :
    (⟨f, hf⟩ : TotalComputableFunction) n = f n := rfl

def id : TotalComputableFunction := ⟨_root_.id, Computable.id⟩

/-- Composition in categorical order: first `f`, then `g`. -/
def comp (f g : TotalComputableFunction) : TotalComputableFunction :=
  ⟨g ∘ f, g.computable.comp f.computable⟩

@[simp] theorem id_apply (n : ℕ) : id n = n := rfl

@[simp] theorem comp_apply (f g : TotalComputableFunction) (n : ℕ) :
    comp f g n = g (f n) := rfl

theorem computable_iff_native_index (f : ℕ → ℕ) :
    Computable f ↔ ∃ e, ∀ n, TuringMachine.universal e n = Part.some (f n) := by
  constructor
  · exact TuringMachine.exists_total_native_index_of_reverse TuringMachine.reverseCompilerExists
  · rintro ⟨e, he⟩
    exact (TuringMachine.universal_partrec.comp (Computable.const e) Computable.id).of_eq_tot
      (fun n => Part.eq_some_iff.mp (he n))

/-- One native index for a total computable function. All later results are
independent of this choice. -/
noncomputable def nativeIndex (f : TotalComputableFunction) : ℕ :=
  Classical.choose ((computable_iff_native_index f).mp f.computable)

theorem nativeIndex_spec (f : TotalComputableFunction) (n : ℕ) :
    TuringMachine.universal f.nativeIndex n = Part.some (f n) :=
  Classical.choose_spec ((computable_iff_native_index f).mp f.computable) n

end TotalComputableFunction

end EffectiveTopos.Computability
