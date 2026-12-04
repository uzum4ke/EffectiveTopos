module

public import EffectiveTopos.Topos.Partiality.SemidecidableLogic

/-!
# The strict distinctions between decidable, semidecidable and arbitrary domains

The diagonal argument is over the numerical object, not over global truth values.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

def diagonalPredicate : AssemblyPredicates Assembly.naturalNumbers.{v} :=
  ⟨LogicalPredicates.mk (fun a n => a = n.down ∧ ((PCA).app n.down n.down).Dom),
    Entails.of_imp fun _ _ h => h.1⟩

def diagonalHalting : Subobject naturalNumbers.{v} := contextDenote diagonalPredicate

theorem diagonalHalting_semidecidable : Semidecidable diagonalHalting.{v} := by
  let self := (PCA).sApply (PCA).identity (PCA).identity
  apply semidecidable_of_recognizes (r := (PCA).sApply (PCA).k self)
    (P := fun a (n : Assembly.naturalNumbers.{v}) => a = n.down ∧ ((PCA).app n.down n.down).Dom)
  rintro a ⟨n⟩ ha
  change a = n at ha
  subst a
  simp only [(PCA).app_sApply, self, (PCA).app_identity, (PCA).kApply_spec, Part.bind_some]
  constructor
  · rintro ⟨b, _, h⟩
    obtain ⟨c, hc⟩ := Part.dom_iff_mem.mp h
    exact Part.dom_iff_mem.mpr ⟨n, Part.mem_bind hc (by simp)⟩
  · intro b hb
    obtain ⟨c, hc, hv⟩ := Part.mem_bind_iff.mp hb
    exact ⟨by simpa only [(PCA).app_kApply, Part.mem_some_iff] using hv,
      Part.dom_iff_mem.mpr ⟨c,hc⟩⟩

theorem cohalting_not_semidecidable : ¬ Semidecidable diagonalHalting.{v}ᶜ := by
  intro h
  rw [diagonalHalting, ← contextDenote_compl] at h
  let P : Predicate (A := ℕ) Assembly.naturalNumbers.{v} :=
    fun a n => a = n.down ∧ ((PCA).app n.down n.down).Dom
  let Q := meet PCA Assembly.naturalNumbers.{v}.realizes (impPred PCA P botPred)
  obtain ⟨r, hr⟩ := recognizes_of_semidecidable Q h
  obtain ⟨complete, sound⟩ := hr r (ULift.up r) rfl
  have neg : ¬ ((PCA).app r r).Dom := by
    intro hd
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨_, k, _, _, hk⟩ := sound b hb
    obtain ⟨_, _, hfalse⟩ := hk r ⟨rfl, hd⟩
    exact hfalse
  exact neg (complete ⟨(PCA).pair r (PCA).identity, r, _, rfl, rfl,
    fun _ hP => (neg hP.2).elim⟩)

theorem halting_not_decidable : ¬ (⊤ ≤ diagonalHalting.{v} ⊔ diagonalHaltingᶜ) := by
  intro h
  apply cohalting_not_semidecidable.{v}
  apply semidecidable_of_decidable
  exact h.trans (sup_le (le_compl_compl.trans le_sup_right) le_sup_left)

theorem bitInSigma_not_iso : ¬ IsIso bitInSigma.{v} := by
  intro _
  obtain ⟨s, hs⟩ := diagonalHalting_semidecidable.{v}
  let d := s ≫ inv bitInSigma
  have he : substitute d (Subobject.mk (bitPoint true)) = diagonalHalting := by
    rw [← bitTruth_classifies]
    change (Subobject.pullback d).obj (classifiedSubobject bitTruth) = _
    rw [← classifiedSubobject_comp]
    dsimp only [d]
    rw [← bitInSigma_arrow, Category.assoc, IsIso.inv_hom_id_assoc]
    exact hs
  exact halting_not_decidable.{v} ((he ▸ bit_decidable d).ge)

theorem sigmaInOmega_not_iso : ¬ IsIso semidecidableTruth.{v}.arrow := by
  intro _
  let P : Subobject naturalNumbers.{v} := diagonalHaltingᶜ
  apply cohalting_not_semidecidable.{v}
  change Semidecidable P
  apply (admissible_iff_factor ..).mpr
  exact ⟨truthRepresentation.homEquiv.symm P ≫ inv semidecidableTruth.arrow, by simp⟩

end
end EffectiveTopos.Partiality
