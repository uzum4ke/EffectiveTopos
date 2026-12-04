module

public import EffectiveTopos.Topos.Partiality.BinaryStreams

/-!
# Programs for presenting and observing binary streams

Bounded simulation gives a total stream for every machine/input pair, even
invalid codes. In the other direction, a tracker of a stream compiles to a
machine searching for a positive bit. This compiler accepts a *tracker*, not
an extensional stream.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Computability.TuringMachine CategoryTheory

noncomputable section

local notation "PCA" => nativeAlgebra

/-- Assembly products use Church pairs, not the numerical Gödel pairing. -/
private theorem onChurchPair {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    ∃ t, ∀ a b, (PCA).app t ((PCA).pair a b) = Part.some (f a b) := by
  let run (z : ℕ) : Part ℕ := ((PCA).app (PCA).first z).bind fun a =>
    ((PCA).app (PCA).second z).map (f a)
  have hr : Partrec run := by
    unfold run
    simp only [nativeAlgebra_app]
    apply (universal_partrec.comp (Computable.const (PCA).first) Computable.id).bind
    apply (universal_partrec.comp (Computable.const (PCA).second) Computable.fst).map
    exact hf.comp (Computable.snd.comp Computable.fst) Computable.snd
  obtain ⟨t, ht⟩ := exists_native_index (Partrec.nat_iff.mp hr)
  exact ⟨t, fun a b => by rw [nativeAlgebra_app, ht]; simp only [run, (PCA).first_pair,
    (PCA).second_pair, Part.bind_some, Part.map_some]⟩

def packArguments :
    Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers ⟶
      Assembly.naturalNumbers.{v} where
  toFun x := ULift.up (Nat.pair x.1.down x.2.down)
  tracked := by
    obtain ⟨t, ht⟩ := onChurchPair Primrec₂.natPair.to_comp
    refine ⟨t, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, hb⟩
    exact ⟨Nat.pair a b, Part.eq_some_iff.mp (ht a b), congrArg₂ Nat.pair ha hb⟩

def boundedBit (k fuel : ℕ) : Bool := (simulate k.unpair.1 fuel k.unpair.2).isSome

private theorem boundedBit_computable : Computable₂ fun k fuel => (boundedBit k fuel).toNat := by
  have decode : Computable fun x : ℕ × ℕ => x.1.unpair :=
    Computable.unpair.comp Computable.fst
  have args := (Computable.fst.comp decode).pair (Computable.snd.pair (Computable.snd.comp decode))
  have sim := simulate_primrec.to_comp.comp args
  have bit := Primrec.option_isSome.to_comp.comp sim
  exact (Primrec.dom_bool Bool.toNat).to_comp.comp bit

def boundedTest :
    Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers ⟶ bits.{v} where
  toFun x := ULift.up (boundedBit x.1.down x.2.down)
  tracked := by
    obtain ⟨t, ht⟩ := onChurchPair boundedBit_computable
    refine ⟨t, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, hb⟩
    exact ⟨_, Part.eq_some_iff.mp (ht a b), congrArg₂ (fun k s => (boundedBit k s).toNat) ha hb⟩

/-- The s-th bit reports success within s steps. Currying supplies one uniform tracker. -/
def haltingStreams : Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers ⟶
    streams.{v} := packArguments ≫ Assembly.curry boundedTest

@[simp] theorem haltingStreams_bit (e n fuel : ℕ) :
    ((haltingStreams.{v} (ULift.up e, ULift.up n)) (ULift.up fuel)).down =
      (simulate e fuel n).isSome := by
  change (simulate (Nat.pair e n).unpair.1 fuel (Nat.pair e n).unpair.2).isSome = _
  rw [Nat.unpair_pair]

def searchOne (r : ℕ) : Part ℕ :=
  Nat.rfind fun n => ((PCA).app r n).map (· == 1)

theorem searchOne_partrec : Partrec searchOne := by
  unfold searchOne
  rw [nativeAlgebra_app]
  apply Partrec.rfind
  exact universal_partrec.map (Primrec.beq.to_comp.comp Computable.snd (Computable.const 1))

private theorem searchTest_eq {s : streams.{v}} {r : ℕ} (hr : streams.realizes r s) (n : ℕ) :
    ((PCA).app r n).map (· == 1) = Part.some (s (ULift.up n)).down := by
  obtain ⟨b, hb, hbit⟩ := hr n (ULift.up n) rfl
  change b = (s (ULift.up n)).down.toNat at hbit
  rw [Part.eq_some_iff.mpr hb, hbit, Part.map_some]
  cases (s (ULift.up n)).down <;> rfl

theorem searchOne_hit {s : streams.{v}} {r n : ℕ} (hr : streams.realizes r s)
    (hn : n ∈ searchOne r) : (s (ULift.up n)).down = true := by
  have ht := Nat.rfind_spec hn
  rw [searchTest_eq hr n] at ht
  exact (Part.mem_some_iff.mp ht).symm

theorem searchOne_dom {s : streams.{v}} {r : ℕ} (hr : streams.realizes r s) :
    (searchOne r).Dom ↔ ∃ n : ℕ, (s (ULift.up n)).down = true := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp h
    exact ⟨n, searchOne_hit hr hn⟩
  · rintro ⟨n, hn⟩
    apply Nat.rfind_dom.mpr
    exact ⟨n, by rw [searchTest_eq hr n, hn]; simp,
      fun {k} _ => by rw [searchTest_eq hr k]; exact Part.some_dom _⟩

def searchIndex : ℕ := (exists_native_index (Partrec.nat_iff.mp searchOne_partrec)).choose

theorem searchIndex_spec (r : ℕ) : (PCA).app searchIndex r = searchOne r := by
  rw [nativeAlgebra_app]
  exact congrFun (exists_native_index (Partrec.nat_iff.mp searchOne_partrec)).choose_spec r

/-- Delay the search: compiling a tracker terminates even for the all-zero stream. -/
def searchCode (r : ℕ) : ℕ := (PCA).curryPairAt ((PCA).compose searchIndex (PCA).first) r

theorem searchCode_spec (r dummy : ℕ) : (PCA).app (searchCode r) dummy = searchOne r := by
  simp only [searchCode, (PCA).app_curryPairAt, (PCA).app_compose, (PCA).first_pair,
    Part.bind_some, searchIndex_spec]

/-- Specialization is itself tracked on the cover of streams with a supplied tracker. -/
def compileStream : Assembly.partitionedCover streams.{v} ⟶ Assembly.naturalNumbers.{v} where
  toFun z := ULift.up (searchCode z.val.1)
  tracked := ⟨(PCA).curryPair ((PCA).compose searchIndex (PCA).first), fun r _ hr =>
    ⟨searchCode r, by simp [searchCode], congrArg searchCode hr⟩⟩

end
end EffectiveTopos.Partiality
