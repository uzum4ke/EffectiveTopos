module

public import EffectiveTopos.Realizability.MarkovSearch
public import EffectiveTopos.Realizability.AssemblyPredicates
public import EffectiveTopos.Assemblies.NaturalNumbers

/-!
# Markov's Principle for arbitrary numerical predicates

In any native assembly context, a uniformly decidable numerical predicate
satisfies `¬¬∃n P(n) → ∃n P(n)`. Decidability remains an internal premise.
The same search program works for every predicate and every parameter context.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Realizability

open Computability CategoryTheory

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

theorem doubleNegation_inhabited {I : Type v} (E P : Predicate (A := ℕ) I)
    {r : ℕ} {x : I}
    (h : meet PCA E (impPred PCA (meet PCA E (impPred PCA P botPred)) botPred) r x) :
    ∃ b, P b x := by
  classical
  obtain ⟨a, d, _, ha, hd⟩ := h
  by_contra hn
  have hneg : impPred PCA P botPred 0 x := fun b hb => False.elim (hn ⟨b, hb⟩)
  obtain ⟨_, _, hbot⟩ := hd ((PCA).pair a 0) ⟨a, 0, rfl, ha, hneg⟩
  exact hbot

def markovInput (z : ℕ) : Part (ℕ × ℕ) :=
  ((PCA).app (PCA).first z).bind fun dr =>
    ((PCA).app (PCA).first dr).bind fun a =>
      ((PCA).app (PCA).second dr).bind fun u =>
        ((PCA).app u (PCA).k).map fun d => (d, a)

theorem markovInput_partrec : Partrec markovInput := by
  unfold markovInput
  simp only [TuringMachine.nativeAlgebra_app]
  apply (TuringMachine.universal_partrec.comp (Computable.const (PCA).first) Computable.id).bind
  apply (TuringMachine.universal_partrec.comp (Computable.const (PCA).first) Computable.snd).bind
  apply (TuringMachine.universal_partrec.comp (Computable.const (PCA).second)
    (Computable.snd.comp Computable.fst)).bind
  apply (TuringMachine.universal_partrec.comp Computable.snd (Computable.const (PCA).k)).map
  exact Computable.snd.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))

def markovComputation (z : ℕ) : Part ℕ :=
  (markovInput z).bind fun da => decisionSearch da.1 da.2

theorem markovComputation_partrec : Partrec markovComputation :=
  markovInput_partrec.bind (decisionSearch_partrec.comp Computable.snd)

/-- An actual native machine index for the uniform Markov realizer. -/
def markovIndex : ℕ :=
  (TuringMachine.exists_native_index (Partrec.nat_iff.mp markovComputation_partrec)).choose

theorem markovIndex_spec : TuringMachine.universal markovIndex = markovComputation :=
  (TuringMachine.exists_native_index (Partrec.nat_iff.mp markovComputation_partrec)).choose_spec

theorem markov_principle (X : Assembly.{0, v} PCA)
    (P : AssemblyPredicates (Assembly.product X Assembly.naturalNumbers.{v})) :
    contextForall (Assembly.fst X Assembly.naturalNumbers) (P ⊔ Pᶜ) ⊓
        (contextExists (Assembly.fst X Assembly.naturalNumbers) P)ᶜᶜ ≤
      contextExists (Assembly.fst X Assembly.naturalNumbers) P := by
  rcases P with ⟨P, hP⟩
  induction P using Quotient.inductionOn with | _ P => ?_
  let E := (Assembly.product X Assembly.naturalNumbers.{v}).realizes
  let B := existsAlong (Assembly.fst X Assembly.naturalNumbers.{v}) P
  change Entails PCA
    (meet PCA
      (meet PCA X.realizes (forallAlong PCA (Assembly.fst X Assembly.naturalNumbers.{v})
        (impPred PCA E (joinPred PCA P (meet PCA E (impPred PCA P botPred))))))
      (meet PCA X.realizes (impPred PCA (meet PCA X.realizes (impPred PCA B botPred)) botPred))) B
  refine ⟨markovIndex, ?_⟩
  rintro _ x ⟨dr, nn, rfl, hdr, hnn⟩
  obtain ⟨a, u, rfl, ha, hu⟩ := hdr
  obtain ⟨d, hd, _⟩ := hu (x, ULift.up 0) rfl (PCA).k
  have hdecision (n : ℕ) :
      ∃ q, q ∈ (PCA).app d ((PCA).pair a n) ∧
        joinPred PCA P (meet PCA E (impPred PCA P botPred)) q (x, ULift.up n) := by
    obtain ⟨d', hd', himp⟩ := hu (x, ULift.up n) rfl (PCA).k
    have he : d = d' := Part.mem_unique hd hd'
    subst d'
    exact himp ((PCA).pair a n) ⟨a, n, rfl, ha, rfl⟩
  have hne : ∃ n b, P b (x, ULift.up n) := by
    obtain ⟨b, y, hy, hb⟩ := doubleNegation_inhabited X.realizes B hnn
    have hy' : y.1 = x := hy
    have he : y = (x, ULift.up y.2.down) := Prod.ext hy' (ULift.up_down y.2).symm
    exact ⟨y.2.down, b, he ▸ hb⟩
  obtain ⟨b, hb, n, hbn⟩ := decisionSearch_correct
    (fun r y => E r (y.1, ULift.up y.2)) (fun r y => P r (y.1, ULift.up y.2))
    d a x hdecision hne
  refine ⟨b, ?_, (x, ULift.up n), rfl, hbn⟩
  rw [TuringMachine.nativeAlgebra_app, markovIndex_spec]
  unfold markovComputation markovInput
  simp only [(PCA).first_pair, (PCA).second_pair, Part.bind_some]
  exact Part.mem_bind (Part.mem_map (fun d => (d, a)) hd) hb

end

end EffectiveTopos.Realizability
