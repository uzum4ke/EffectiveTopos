module

public import EffectiveTopos.Topos.Partiality.RosoliniDominance
public import EffectiveTopos.Topos.Partiality.BitDecisions

/-!
# The logic of semidecision

Fair bounded simulation combines an internally indexed family of recognizers.
No simultaneous choice of a program for each external predicate is needed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

open TuringMachine

set_option maxHeartbeats 1600000 in
-- Elaborating bounded simulation inside the partial-recursive search needs a larger budget.
/-- Interleave the simulations of a computably indexed family. The output, not
just a signal of success, is returned by the first successful bounded run. -/
theorem exists_dovetail (program : ℕ → ℕ) (hp : Computable program)
    (arg : ℕ → ℕ → ℕ) (ha : Computable₂ arg) :
    ∃ d, ∀ a, (((PCA).app d a).Dom ↔ ∃ n, ((PCA).app (program n) (arg a n)).Dom) ∧
      ∀ b ∈ (PCA).app d a, ∃ n, b ∈ (PCA).app (program n) (arg a n) := by
  let step (a k : ℕ) := simulate (program k.unpair.1) k.unpair.2 (arg a k.unpair.1)
  have hk : Computable fun x : ℕ × ℕ => x.2.unpair := Computable.unpair.comp Computable.snd
  have hn := Computable.fst.comp hk
  have args := (hp.comp hn).pair ((Computable.snd.comp hk).pair (ha.comp Computable.fst hn))
  have hc : Computable₂ step := simulate_primrec.to_comp.comp args
  obtain ⟨d, hd⟩ := exists_native_index (Partrec.nat_iff.mp (Partrec.rfindOpt hc))
  refine ⟨d, fun a => ?_⟩
  rw [nativeAlgebra_app, hd]
  have found {b : ℕ} (h : b ∈ Nat.rfindOpt (step a)) :
      ∃ n, b ∈ universal (program n) (arg a n) := by
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec h
    exact ⟨k.unpair.1, exists_simulate_iff_mem_universal.mp ⟨k.unpair.2, hk⟩⟩
  refine ⟨⟨?_, ?_⟩, fun _ => found⟩
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
    obtain ⟨n, hn⟩ := found hb
    exact ⟨n, Part.dom_iff_mem.mpr ⟨b, hn⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hn
    obtain ⟨fuel, hf⟩ := exists_simulate_iff_mem_universal.mpr hb
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair n fuel, b, ?_⟩
    change step a (Nat.pair n fuel) = some b
    simpa only [step, Nat.unpair_pair] using hf

theorem rawPresentation {X : NativeAssembly.{v}} (S : Subobject (Assembly.quotientObject X)) :
    ∃ (P : Predicate (A := ℕ) X) (h : Entails PCA P X.realizes),
      contextDenote (⟨LogicalPredicates.mk P, h⟩ : AssemblyPredicates X) = S := by
  obtain ⟨⟨Q, hQ⟩, rfl⟩ := contextDenote_surjective X S
  induction Q using Quotient.inductionOn with | _ P => exact ⟨P, hQ, rfl⟩

theorem assembly_exists {X : NativeAssembly.{v}}
    (S : Subobject (Assembly.quotientObject (Assembly.product X Assembly.naturalNumbers.{v})))
    (hs : Semidecidable S) : Semidecidable
      ((Subobject.«exists» (Assembly.quotientMap
        (Assembly.fst X Assembly.naturalNumbers))).obj S) := by
  obtain ⟨P, hP, rfl⟩ := rawPresentation S
  obtain ⟨r, hr⟩ := recognizes_of_semidecidable P hs
  obtain ⟨d, hd⟩ := exists_dovetail (fun _ => r) (Computable.const r)
    (PCA).pair native_pair_computable
  rw [← contextDenote_exists]
  let E : Predicate (A := ℕ) X := fun b x => ∃ z : Assembly.product X Assembly.naturalNumbers,
    z.1 = x ∧ P b z
  apply semidecidable_of_recognizes (P := E) (r := d)
  intro a x ha
  constructor
  · rintro ⟨b, ⟨x, n⟩, rfl, h⟩
    exact (hd a).1.mpr ⟨n.down, (hr _ (x, n) ⟨_, _, rfl, ha, rfl⟩).1 ⟨b, h⟩⟩
  · intro b hb
    obtain ⟨n, hn⟩ := (hd a).2 b hb
    exact ⟨(x, ULift.up n), rfl, (hr _ (x, ULift.up n) ⟨_, _, rfl, ha, rfl⟩).2 b hn⟩

theorem semidecidable_exists_nat {X : NativeExactCompletion.{v}}
    (S : Subobject (product X naturalNumbers)) (hs : Semidecidable S) :
    Semidecidable ((Subobject.«exists» (productFst X naturalNumbers)).obj S) := by
  let q := (assemblyPresentation X).quotient
  apply semidecidable_of_cover q
  change Semidecidable ((Subobject.pullback q).obj _)
  rw [subobject_exists_beckChevalley (numericalCover_pullback q)]
  exact assembly_exists _ (semidecidable_substitute _ hs)

theorem assembly_sup {X : NativeAssembly.{v}} (S T : Subobject (Assembly.quotientObject X))
    (hs : Semidecidable S) (ht : Semidecidable T) : Semidecidable (S ⊔ T) := by
  obtain ⟨P, hP, rfl⟩ := rawPresentation S
  obtain ⟨Q, hQ, rfl⟩ := rawPresentation T
  obtain ⟨r, hr⟩ := recognizes_of_semidecidable P hs
  obtain ⟨s, ht⟩ := recognizes_of_semidecidable Q ht
  let tag (b t : ℕ) := (PCA).fanout ((PCA).kApply b) t
  have tag_eq (b t a : ℕ) : (PCA).app (tag b t) a = ((PCA).app t a).map ((PCA).pair b) := by
    simp only [tag, (PCA).app_fanout, (PCA).app_kApply, Part.bind_some]
  let prog (n : ℕ) := cond (n == 0) (tag (PCA).k r) (tag (PCA).falsehood s)
  have hc : Computable prog := Computable.cond
    (Primrec.beq.to_comp.comp Computable.id (Computable.const 0))
    (Computable.const _) (Computable.const _)
  obtain ⟨d, hd⟩ := exists_dovetail prog hc (fun a _ => a) Computable.fst
  rw [← contextDenote_sup]
  apply semidecidable_of_recognizes (P := joinPred PCA P Q) (r := d)
  intro a x ha
  constructor
  · rintro ⟨_, ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩⟩
    · apply (hd a).1.mpr
      refine ⟨0, ?_⟩
      change ((PCA).app (tag _ r) a).Dom
      rw [tag_eq]
      exact (hr a x ha).1 ⟨b, hb⟩
    · apply (hd a).1.mpr
      refine ⟨1, ?_⟩
      change ((PCA).app (tag _ s) a).Dom
      rw [tag_eq]
      exact (ht a x ha).1 ⟨b, hb⟩
  · intro b hb
    obtain ⟨n, hn⟩ := (hd a).2 b hb
    cases n with
    | zero =>
      change b ∈ (PCA).app (tag _ r) a at hn
      rw [tag_eq, Part.mem_map_iff] at hn
      obtain ⟨v, hv, rfl⟩ := hn
      exact Or.inl ⟨v, rfl, (hr a x ha).2 v hv⟩
    | succ n =>
      change b ∈ (PCA).app (tag _ s) a at hn
      rw [tag_eq, Part.mem_map_iff] at hn
      obtain ⟨v, hv, rfl⟩ := hn
      exact Or.inr ⟨v, rfl, (ht a x ha).2 v hv⟩

theorem semidecidable_sup {X : NativeExactCompletion.{v}} {P Q : Subobject X}
    (hP : Semidecidable P) (hQ : Semidecidable Q) : Semidecidable (P ⊔ Q) := by
  let q := (assemblyPresentation X).quotient
  apply semidecidable_of_cover q
  rw [substitute_sup]
  exact assembly_sup _ _ (semidecidable_substitute _ hP) (semidecidable_substitute _ hQ)

theorem semidecidable_inf {X : NativeExactCompletion.{v}} {P Q : Subobject X}
    (hP : Semidecidable P) (hQ : Semidecidable Q) : Semidecidable (P ⊓ Q) := by
  let R := (Subobject.pullback Q.arrow).obj P
  have hR : Semidecidable (Subobject.mk R.arrow) := by
    rw [Subobject.mk_arrow]; exact semidecidable_substitute _ hP
  have H := semidecidable_comp R.arrow Q.arrow hR (by simpa only [Subobject.mk_arrow] using hQ)
  have he := Subobject.exists_pullback_eq_inf_of_mono Q.arrow P
  rw [Subobject.exists_iso_map, Subobject.mk_arrow] at he
  have hmap := Subobject.map_mk R.arrow Q.arrow
  rw [Subobject.mk_arrow] at hmap
  rwa [← hmap, he] at H


end
end EffectiveTopos.Partiality
