module

public import EffectiveTopos.Computability.TuringMachine.ToPartrec
public import EffectiveTopos.Computability.TuringMachine.Universal

/-!
# Uniform finite-table simulation

Descriptions use natural state numbers and lists of rows. Their interpretation
normalizes state numbers modulo the size of the finite control. Thus every
description denotes an actual finite-table machine, while every original
machine has a description that recovers its table exactly.

Unlike the fixed-program partial-recursiveness theorem, the interpreter in
this file is partial recursive jointly in the description and input.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace EffectiveTopos.Computability.TuringMachine

abbrev DescriptionConfig := ℕ × RawTape

def Description.step (d : Description) (c : DescriptionConfig) : Option DescriptionConfig :=
  ((d.2.getD (c.1 % (d.1 + 1)) DescriptionRow.empty).lookup c.2.1).map fun i =>
    (i.1 % (d.1 + 1), rawAction i.2 c.2)

def Description.toConfig (d : Description) (c : DescriptionConfig) : d.toProgram.Config :=
  ⟨⟨c.1 % (d.1 + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩, rawTape c.2⟩

theorem Description.step_correct (d : Description) (c : DescriptionConfig) :
    d.toProgram.step (d.toConfig c) = (d.step c).map d.toConfig := by
  rcases d with ⟨n, rows⟩
  rcases c with ⟨q, a, left, right⟩
  simp only [Program.step, Program.toTM0, Turing.TM0.step, Description.toConfig,
    Description.table_get, rawTape, Description.step, Option.map_map]
  simp only [DescriptionRow.toRow_lookup, Option.map_map]
  cases hi : (rows.getD (q % (n + 1)) DescriptionRow.empty).lookup a with
  | none =>
    simp
  | some i =>
    rcases i with ⟨q', action⟩
    cases action <;>
      simp [Description.toConfig, rawTape, rawAction, Action.toTM0,
        Turing.Tape.move, Turing.Tape.write]

def descriptionInit (n : ℕ) : DescriptionConfig :=
  (0, (encodeNat n).headI, [], (encodeNat n).tail)

@[simp]
theorem Description.init_correct (d : Description) (n : ℕ) :
    d.toConfig (descriptionInit n) = d.toProgram.init n := by
  rfl

/-- Carry the program data in the configuration of a single fixed interpreter. -/
def descriptionStep (s : Description × DescriptionConfig) :
    Option (Description × DescriptionConfig) :=
  (s.1.step s.2).map fun c => (s.1, c)

def descriptionEval (d : Description) (n : ℕ) : Part ℕ :=
  (StateTransition.eval descriptionStep (d, descriptionInit n)).map
    fun s => rawOutput s.2.2

theorem Description.eval_correct (d : Description) (n : ℕ) :
    descriptionEval d n = d.toProgram.eval n := by
  have hstep (c : DescriptionConfig) :
      descriptionStep (d, c) = (d.step c).map (fun c => (d, c)) := rfl
  have hcarry := Execution.eval_map descriptionStep (fun c => (d, c)) hstep
    (descriptionInit n)
  have hmachine := Execution.eval_map d.toProgram.step d.toConfig d.step_correct
    (descriptionInit n)
  simp only [descriptionEval, hcarry, Part.map_map, Function.comp_def]
  rw [Program.eval, ← d.init_correct, hmachine]
  rfl

theorem DescriptionRow.lookup_primrec : Primrec₂ DescriptionRow.lookup := by
  have hb : Primrec fun s : DescriptionRow × Symbol => s.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hz : Primrec fun s : DescriptionRow × Symbol => s.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ho : Primrec fun s : DescriptionRow × Symbol => s.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  refine (Primrec.cond
    ((Symbol.primrec fun a : Symbol => decide (a = .blank)).comp Primrec.snd)
    hb (Primrec.cond
      ((Symbol.primrec fun a : Symbol => decide (a = .zero)).comp Primrec.snd)
      hz ho)).of_eq ?_
  rintro ⟨row, a⟩
  cases a <;> rfl

/-- Uniformity includes the transition table: it is input data, not a fixed parameter. -/
theorem Description.step_primrec : Primrec₂ Description.step := by
  have hn : Primrec fun s : Description × DescriptionConfig => s.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hq : Primrec fun s : Description × DescriptionConfig => s.2.1 % (s.1.1 + 1) :=
    Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) hn
  have hl : Primrec fun s : Description × DescriptionConfig =>
      (s.1.2.getD (s.2.1 % (s.1.1 + 1)) DescriptionRow.empty).lookup s.2.2.1 :=
    DescriptionRow.lookup_primrec.comp
      ((Primrec.list_getD DescriptionRow.empty).comp
        (Primrec.snd.comp Primrec.fst) hq)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.option_map hl
    ((Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (hn.comp Primrec.fst)).pair
      (rawAction_primrec.comp
        ((Primrec.snd.comp Primrec.snd).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂

theorem descriptionStep_primrec : Primrec descriptionStep :=
  Primrec.option_map Description.step_primrec
    ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).to₂

/-- Uniform bounded execution of any primitive-recursive transition system. -/
theorem executionRun_primrec {σ : Type*} [Primcodable σ] {f : σ → Option σ}
    (hf : Primrec f) : Primrec fun s : ℕ × σ => Execution.run f s.1 s.2 := by
  have hn : Primrec fun c => (f c).getD c := Primrec.option_getD.comp hf Primrec.id
  have hi : Primrec fun s : ℕ × σ => (fun c => (f c).getD c)^[s.1] s.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (hn.comp Primrec.snd).to₂
  have h := Primrec.cond (Primrec.option_isSome.comp (hf.comp hi))
    (Primrec.const none) (Primrec.option_some.comp hi)
  refine h.of_eq fun s => ?_
  rw [Execution.run_eq_iterate]
  dsimp only
  cases f ((fun c => (f c).getD c)^[s.1] s.2) <;> rfl

theorem descriptionInit_primrec : Primrec descriptionInit :=
  (Primrec.const 0).pair
    ((Primrec.list_headI.comp encodeNat_primrec).pair
      ((Primrec.const []).pair (Primrec.list_tail.comp encodeNat_primrec)))

def descriptionRun (d : Description) (fuel n : ℕ) : Option ℕ :=
  (Execution.run descriptionStep fuel (d, descriptionInit n)).map fun s => rawOutput s.2.2

theorem descriptionRun_primrec : Primrec fun s : Description × ℕ × ℕ =>
    descriptionRun s.1 s.2.1 s.2.2 :=
  Primrec.option_map
    ((executionRun_primrec descriptionStep_primrec).comp
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.pair (descriptionInit_primrec.comp
          (Primrec.snd.comp Primrec.snd)))))
    (rawOutput_primrec.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂

theorem Description.run_correct (d : Description) (fuel n : ℕ) :
    descriptionRun d fuel n = d.toProgram.runNat fuel n := by
  have hstep (c : DescriptionConfig) :
      descriptionStep (d, c) = (d.step c).map (fun c => (d, c)) := rfl
  have hcarry := Execution.run_map descriptionStep (fun c => (d, c))
    hstep fuel (descriptionInit n)
  have hmachine := Execution.run_map d.toProgram.step d.toConfig d.step_correct
    fuel (descriptionInit n)
  rw [d.init_correct] at hmachine
  simp only [descriptionRun, hcarry, Option.map_map, Function.comp_def]
  rw [Program.runNat, Program.run, hmachine]
  rw [Option.map_map]
  rfl

/-- The original bounded universal interpreter is primitive recursive jointly in all inputs. -/
theorem simulate_primrec : Primrec fun s : ℕ × ℕ × ℕ => simulate s.1 s.2.1 s.2.2 := by
  have h := Primrec.option_bind ((Primrec.decode (α := Description)).comp Primrec.fst)
    (descriptionRun_primrec.comp
      (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  refine h.of_eq ?_
  rintro ⟨e, fuel, n⟩
  simp only [simulate, Program.ofCode_eq_description, Option.bind_map]
  cases Encodable.decode (α := Description) e with
  | none => rfl
  | some d => simp [Description.run_correct]

theorem descriptionExecution_partrec : Partrec (StateTransition.eval descriptionStep) := by
  have hnext : Primrec fun c : Description × DescriptionConfig =>
      (descriptionStep c).elim (Sum.inl c) Sum.inr :=
    (Primrec.option_casesOn descriptionStep_primrec Primrec.sumInl
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun c => by
        cases descriptionStep c <;> rfl
  exact Partrec.fix hnext.to_comp

theorem descriptionEval_partrec : Partrec₂ descriptionEval :=
  Partrec.map
    (descriptionExecution_partrec.comp
      (Primrec.fst.pair (descriptionInit_primrec.comp Primrec.snd)).to_comp)
    (rawOutput_primrec.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp.to₂

/-- A numerical numbering of the actual finite machines described above.
Numbers that do not decode as descriptions diverge. -/
def descriptionApp (e n : ℕ) : Part ℕ :=
  (Encodable.decode (α := Description) e : Part Description).bind fun d => descriptionEval d n

theorem descriptionApp_partrec : Partrec₂ descriptionApp :=
  Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.fst))
    (descriptionEval_partrec.comp Computable.snd
      (Computable.snd.comp Computable.fst)).to₂

def Program.descriptionIndex (p : Program) : ℕ := Encodable.encode p.description

@[simp]
theorem Program.descriptionIndex_eq_code (p : Program) : p.descriptionIndex = p.code := rfl

/-- The list-based simulation is the existing native numbering, including rejected codes. -/
theorem descriptionApp_eq_universal (e n : ℕ) : descriptionApp e n = universal e n := by
  unfold descriptionApp universal
  rw [Program.ofCode_eq_description]
  cases Encodable.decode (α := Description) e with
  | none => simp
  | some d => simp [Description.eval_correct]

theorem universal_partrec : Partrec₂ universal :=
  descriptionApp_partrec.of_eq fun p => descriptionApp_eq_universal p.1 p.2

@[simp]
theorem Program.descriptionApp_code (p : Program) (n : ℕ) :
    descriptionApp p.code n = p.eval n :=
  (descriptionApp_eq_universal p.code n).trans (universal_code p n)

@[simp]
theorem Program.descriptionApp_index (p : Program) (n : ℕ) :
    descriptionApp p.descriptionIndex n = p.eval n := by
  simp [descriptionApp, Program.descriptionIndex, Description.eval_correct]

/-- One fixed reference index simulates all finite tables and their binary I/O. -/
theorem exists_description_interpreter : ∃ u, ∀ e n,
    Kleene.app u (Nat.pair e n) = descriptionApp e n := by
  have h := ((show Partrec (fun p : ℕ × ℕ => descriptionApp p.1 p.2) from
    descriptionApp_partrec).comp
    ((Computable.fst.comp Computable.unpair).pair
      (Computable.snd.comp Computable.unpair)))
  obtain ⟨u, hu⟩ := Kleene.exists_index (Partrec.nat_iff.mp h)
  exact ⟨u, fun e n => by simpa using congrFun hu (Nat.pair e n)⟩

/-- A single total computable translation, rather than a separate choice for every program. -/
theorem exists_uniform_reference_compiler : ∃ translate : ℕ → ℕ,
    Computable translate ∧ ∀ e n, Kleene.app (translate e) n = descriptionApp e n := by
  obtain ⟨u, hu⟩ := exists_description_interpreter
  exact ⟨Kleene.specialize u,
    Kleene.specialize_primrec.to_comp.comp (Computable.const u) Computable.id,
    fun e n => (Kleene.smn u e n).trans (hu e n)⟩

/-- Uniform translation for the original finite-table numbering. -/
theorem exists_native_reference_compiler : ∃ translate : ℕ → ℕ,
    Computable translate ∧ ∀ e n, Kleene.app (translate e) n = universal e n := by
  obtain ⟨translate, hc, he⟩ := exists_uniform_reference_compiler
  exact ⟨translate, hc, fun e n => (he e n).trans (descriptionApp_eq_universal e n)⟩

end EffectiveTopos.Computability.TuringMachine
