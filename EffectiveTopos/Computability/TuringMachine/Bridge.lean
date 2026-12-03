module

public import EffectiveTopos.Computability.TuringMachine.ReferenceCode
public import EffectiveTopos.Computability.TuringMachine.Examples
public import EffectiveTopos.Computability.Kleene.Algebra

/-!
# Native constructions from a computable comparison

The explicit forward comparison is proved in `ReferenceCode.lean`. This file
isolates the reverse comparison, and proves that it
suffices for a native universal machine, native s-m-n, and the full native K1
PCA laws. The compiler in `Compiler/Complete.lean` discharges this hypothesis;
this module keeps the comparison-to-algebra argument independent of the compiler.
-/

@[expose] public section

namespace EffectiveTopos.Computability.TuringMachine

/-- The reverse compiler must be total computable and preserve full partial values. -/
def ReverseCompilerExists : Prop := ∃ translate : ℕ → ℕ,
  Computable translate ∧ ∀ e n, universal (translate e) n = Kleene.app e n

/-- The reverse comparison would make every partial-recursive function native. -/
theorem exists_native_index_of_reverse (h : ReverseCompilerExists)
    {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ e, universal e = f := by
  obtain ⟨translate, _, ht⟩ := h
  obtain ⟨e, he⟩ := Kleene.exists_index hf
  exact ⟨translate e, funext fun n => (ht e n).trans (congrFun he n)⟩

theorem exists_total_native_index_of_reverse (h : ReverseCompilerExists)
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ e, ∀ n, universal e n = Part.some (f n) := by
  obtain ⟨translate, _, ht⟩ := h
  obtain ⟨e, he⟩ := Kleene.exists_total_index hf
  exact ⟨translate e, fun n => (ht e n).trans (he n)⟩

/-- A reverse compiler suffices for s-m-n in the chosen finite-table numbering.
The specializer is itself computed by a native index, not just computable in Lean. -/
theorem native_smn_of_reverse (h : ReverseCompilerExists) :
    ∃ specialize : ℕ → ℕ → ℕ, Computable₂ specialize ∧
      (∀ e a b, universal (specialize e a) b = universal e (Nat.pair a b)) ∧
      ∃ s, ∀ e a, universal s (Nat.pair e a) = Part.some (specialize e a) := by
  obtain ⟨toNative, hc, hn⟩ := h
  let specialize := fun e a => toNative (Kleene.specialize (referenceIndex e) a)
  have hs : Computable₂ specialize := hc.comp
    (Kleene.specialize_primrec.to_comp.comp
      (referenceIndex_primrec.to_comp.comp Computable.fst) Computable.snd)
  have hspec (e a b : ℕ) :
      universal (specialize e a) b = universal e (Nat.pair a b) := by
    exact (hn _ _).trans ((Kleene.smn _ _ _).trans (referenceIndex_spec _ _))
  have htotal : Computable fun n : ℕ => specialize n.unpair.1 n.unpair.2 :=
    hs.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
  obtain ⟨s, hs'⟩ := exists_total_native_index_of_reverse ⟨toNative, hc, hn⟩ htotal
  exact ⟨specialize, hs, hspec, s, fun e a => by simpa using hs' (Nat.pair e a)⟩

/-- The computable comparison also supplies an actual finite universal table. -/
theorem native_universal_of_reverse (h : ReverseCompilerExists) :
    ∃ p : Program, ∀ e n, p.eval (Nat.pair e n) = universal e n := by
  obtain ⟨toNative, _, hn⟩ := h
  let u := Kleene.index referenceInterpreterCode
  have huniv (e n : ℕ) : universal (toNative u) (Nat.pair e n) = universal e n :=
    (hn _ _).trans (by simpa only [u, Kleene.app_index] using
      referenceInterpreterCode_eval e n)
  cases hp : Program.ofCode (toNative u) with
  | none =>
    have hhalt : 0 ∈ Examples.halt.eval 0 := Examples.halt.halts_iff_mem_eval.mp
      (Examples.halt.halts_iff_exists_runNat.mpr ⟨0, Examples.halt_runNat 0 0⟩)
    have hout : 0 ∈ universal (toNative u) (Nat.pair Examples.halt.code 0) := by
      rw [huniv, universal_code]
      exact hhalt
    simp [universal, hp] at hout
  | some p =>
    refine ⟨p, fun e n => ?_⟩
    have heq := huniv e n
    simpa [universal, hp] using heq

def nativeSBody (p : ℕ × ℕ × ℕ) : Part ℕ :=
  (universal p.1 p.2.2).bind fun ac =>
    (universal p.2.1 p.2.2).bind fun bc => universal ac bc

theorem nativeSBody_partrec : Partrec nativeSBody := by
  apply Partrec.bind
    (universal_partrec.comp Computable.fst (Computable.snd.comp Computable.snd))
  change Partrec (fun p : (ℕ × ℕ × ℕ) × ℕ =>
    (universal p.1.2.1 p.1.2.2).bind fun bc => universal p.2 bc)
  apply Partrec.bind
    (universal_partrec.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  change Partrec (fun p : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => universal p.1.2 p.2)
  exact universal_partrec.comp (Computable.snd.comp Computable.fst) Computable.snd

theorem exists_nativeSBody_of_reverse (h : ReverseCompilerExists) :
    ∃ d, ∀ a b c, universal d (Nat.pair a (Nat.pair b c)) = nativeSBody (a, b, c) := by
  have hp : Partrec fun n : ℕ => nativeSBody
      (n.unpair.1, n.unpair.2.unpair.1, n.unpair.2.unpair.2) :=
    nativeSBody_partrec.comp
      ((Computable.fst.comp Computable.unpair).pair
        (((Computable.fst.comp Computable.unpair).comp
          (Computable.snd.comp Computable.unpair)).pair
        ((Computable.snd.comp Computable.unpair).comp
          (Computable.snd.comp Computable.unpair))))
  obtain ⟨d, hd⟩ := exists_native_index_of_reverse h (Partrec.nat_iff.mp hp)
  exact ⟨d, fun a b c => by simpa using congrFun hd (Nat.pair a (Nat.pair b c))⟩

/-- Full native K1 laws follow from the computable comparison, including total first
two S stages and equality of partial values at the final stage. -/
theorem native_pca_of_reverse (h : ReverseCompilerExists) :
    ∃ p : PartialCombinatoryAlgebra ℕ, p.app = universal := by
  obtain ⟨toNative, hc, hn⟩ := h
  let constant := fun a => toNative (Kleene.constant a)
  have hconstant : Computable constant := hc.comp Kleene.constant_primrec.to_comp
  have hconstant_app (a b : ℕ) : universal (constant a) b = Part.some a :=
    (hn _ _).trans (Kleene.constant_app a b)
  obtain ⟨k, hk⟩ := exists_total_native_index_of_reverse ⟨toNative, hc, hn⟩ hconstant
  obtain ⟨specialize, hs, hsmn, _⟩ := native_smn_of_reverse ⟨toNative, hc, hn⟩
  obtain ⟨d, hd⟩ := exists_nativeSBody_of_reverse ⟨toNative, hc, hn⟩
  have hh : Computable fun n : ℕ => specialize (specialize d n.unpair.1) n.unpair.2 :=
    hs.comp (hs.comp (Computable.const d) (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  obtain ⟨g, hg⟩ := exists_total_native_index_of_reverse ⟨toNative, hc, hn⟩ hh
  have ht : Computable (specialize g) := hs.comp (Computable.const g) Computable.id
  obtain ⟨s, hfirst⟩ := exists_total_native_index_of_reverse ⟨toNative, hc, hn⟩ ht
  have hsecond (a b : ℕ) : universal (specialize g a) b =
      Part.some (specialize (specialize d a) b) := by
    rw [hsmn, hg]
    simp
  refine ⟨{
    app := universal
    k := k
    s := s
    k_total := fun a => by rw [hk]; trivial
    s_total₁ := fun a => by rw [hfirst]; trivial
    s_total₂ := ?_
    k_rule := ?_
    s_rule := ?_ }, rfl⟩
  · intro a b
    rw [hfirst, Part.bind_some, hsecond]
    trivial
  · intro a b
    rw [hk, Part.bind_some, hconstant_app]
  · intro a b c
    rw [hfirst, Part.bind_some, hsecond, Part.bind_some, hsmn, hsmn, hd]
    rfl

end EffectiveTopos.Computability.TuringMachine
