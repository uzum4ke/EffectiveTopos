module

public import Mathlib.Computability.StateTransition

/-!
# Bounded execution of deterministic transition systems

`run f fuel a` permits at most `fuel` successful transitions, followed by a
halting check. In particular, zero fuel can recognize an already halted state.
`none` means that the budget was exhausted, not that the machine diverges.

The main theorem, `run_eq_some_iff`, relates this executable function to finite
transition sequences with an explicit bound. `exists_run_iff_mem_eval` connects
it to mathlib's unbounded partial semantics, including nontermination.
-/

@[expose] public section

namespace EffectiveTopos.Computability.Execution

universe u

variable {σ : Type u}

/-- Exactly `n` successful transitions, without inserting steps at a halted state. -/
inductive Steps (f : σ → Option σ) : ℕ → σ → σ → Prop
  | refl (a : σ) : Steps f 0 a a
  | head {n : ℕ} {a b c : σ} :
      f a = some b → Steps f n b c → Steps f (n + 1) a c

/-- Run for at most `fuel` transitions, returning only a terminal configuration. -/
def run (f : σ → Option σ) : ℕ → σ → Option σ
  | 0, a => match f a with
    | none => some a
    | some _ => none
  | fuel + 1, a => match f a with
    | none => some a
    | some b => run f fuel b

variable {f : σ → Option σ} {a b c : σ} {fuel n : ℕ}

/-- A terminal configuration is returned for every budget, including zero. -/
theorem run_of_halt (h : f a = none) (fuel : ℕ) : run f fuel a = some a := by
  cases fuel <;> simp [run, h]

/-- A successful bounded run reaches a terminal state within its budget. -/
theorem run_sound (h : run f fuel a = some b) :
    ∃ n ≤ fuel, Steps f n a b ∧ f b = none := by
  induction fuel generalizing a with
  | zero =>
    cases hs : f a with
    | none =>
      have hab : a = b := by simpa [run, hs] using h
      subst b
      exact ⟨0, le_rfl, Steps.refl a, hs⟩
    | some c => simp [run, hs] at h
  | succ fuel ih =>
    cases hs : f a with
    | none =>
      have hab : a = b := by simpa [run, hs] using h
      subst b
      exact ⟨0, Nat.zero_le _, Steps.refl a, hs⟩
    | some c =>
      obtain ⟨n, hn, hsteps, hhalt⟩ := ih (by simpa [run, hs] using h)
      exact ⟨n + 1, Nat.succ_le_succ hn, Steps.head hs hsteps, hhalt⟩

/-- A finite halting run is found by any sufficiently large budget. -/
theorem run_complete (h : Steps f n a b) (hhalt : f b = none) (hbudget : n ≤ fuel) :
    run f fuel a = some b := by
  induction h generalizing fuel with
  | refl a => exact run_of_halt hhalt fuel
  | @head n a c b hs hsteps ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simpa [run, hs] using ih hhalt (Nat.le_of_succ_le_succ hbudget)

/-- Exact correctness statement for bounded execution. -/
theorem run_eq_some_iff :
    run f fuel a = some b ↔ ∃ n ≤ fuel, Steps f n a b ∧ f b = none :=
  ⟨run_sound, fun ⟨_, hn, hsteps, hhalt⟩ => run_complete hsteps hhalt hn⟩

/-- Once a result is found, increasing the budget preserves that result. -/
theorem run_mono {fuel' : ℕ} (hle : fuel ≤ fuel') (h : run f fuel a = some b) :
    run f fuel' a = some b := by
  obtain ⟨n, hn, hsteps, hhalt⟩ := run_sound h
  exact run_complete hsteps hhalt (hn.trans hle)

/-- A step-preserving encoding also preserves bounded execution and halting checks. -/
theorem run_map {τ : Type*} (g : τ → Option τ) (encode : σ → τ)
    (h : ∀ a, g (encode a) = (f a).map encode) (fuel : ℕ) (a : σ) :
    run g fuel (encode a) = (run f fuel a).map encode := by
  induction fuel generalizing a with
  | zero => cases hs : f a <;> simp [run, h, hs]
  | succ fuel ih => cases hs : f a <;> simp [run, h, hs, ih]

/-- Bounded execution is total iteration followed by a terminal-state check. -/
theorem run_eq_iterate (f : σ → Option σ) (fuel : ℕ) (a : σ) :
    run f fuel a =
      let c := (fun s => (f s).getD s)^[fuel] a
      if (f c).isNone then some c else none := by
  induction fuel generalizing a with
  | zero => cases hs : f a <;> simp [run, hs]
  | succ fuel ih =>
    cases hs : f a with
    | none =>
      have hfix : ∀ k, (fun s => (f s).getD s)^[k] a = a := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => simp [Function.iterate_succ_apply', hk, hs]
      simp [run, hs, hfix]
    | some b =>
      simpa [run, hs, Function.iterate_succ_apply] using ih b

/-- An exact-length run gives a path in mathlib's transition relation. -/
theorem Steps.reaches (h : Steps f n a b) : StateTransition.Reaches f a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | head hs _ ih => exact ih.head hs

/-- Mathlib's finite reachability relation has an exact-length witness. -/
theorem reaches_iff_exists_steps :
    StateTransition.Reaches f a b ↔ ∃ n, Steps f n a b := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, Steps.refl _⟩
    | head hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Steps.head hs hn⟩
  · rintro ⟨_, h⟩
    exact h.reaches

/-- Bounded execution finds precisely the results of the unbounded partial semantics. -/
theorem exists_run_iff_mem_eval :
    (∃ fuel, run f fuel a = some b) ↔ b ∈ StateTransition.eval f a := by
  rw [StateTransition.mem_eval, reaches_iff_exists_steps]
  constructor
  · rintro ⟨fuel, h⟩
    obtain ⟨n, _, hsteps, hhalt⟩ := run_sound h
    exact ⟨⟨n, hsteps⟩, hhalt⟩
  · rintro ⟨⟨n, hsteps⟩, hhalt⟩
    exact ⟨n, run_complete hsteps hhalt le_rfl⟩

/-- A step-preserving encoding preserves the full partial semantics in both directions. -/
theorem eval_map {τ : Type*} (g : τ → Option τ) (encode : σ → τ)
    (h : ∀ a, g (encode a) = (f a).map encode) (a : σ) :
    StateTransition.eval g (encode a) = (StateTransition.eval f a).map encode := by
  apply Part.ext
  intro b
  rw [← exists_run_iff_mem_eval]
  simp only [Part.mem_map_iff, ← exists_run_iff_mem_eval]
  constructor
  · rintro ⟨fuel, hfuel⟩
    rw [run_map g encode h] at hfuel
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hfuel
    exact ⟨c, ⟨fuel, hc⟩, he⟩
  · rintro ⟨c, ⟨fuel, hc⟩, rfl⟩
    refine ⟨fuel, ?_⟩
    rw [run_map g encode h, hc]
    rfl

/-- Two terminating runs from the same configuration have the same final configuration. -/
theorem result_unique {fuel' : ℕ} (h : run f fuel a = some b)
    (h' : run f fuel' a = some c) : b = c :=
  Part.mem_unique (exists_run_iff_mem_eval.mp ⟨fuel, h⟩)
    (exists_run_iff_mem_eval.mp ⟨fuel', h'⟩)

/-- Divergence is equivalent to failure to find a result at every finite budget. -/
theorem eval_eq_none_iff :
    StateTransition.eval f a = Part.none ↔ ∀ fuel, run f fuel a = none := by
  rw [Part.eq_none_iff]
  constructor
  · intro h fuel
    cases hr : run f fuel a with
    | none => rfl
    | some b => exact False.elim (h b (exists_run_iff_mem_eval.mp ⟨fuel, hr⟩))
  · intro h b hb
    obtain ⟨fuel, hfuel⟩ := exists_run_iff_mem_eval.mpr hb
    simp [h fuel] at hfuel

end EffectiveTopos.Computability.Execution
