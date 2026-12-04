module

public import EffectiveTopos.Topos.Partiality.Semidecidable
public import EffectiveTopos.Topos.Partiality.StreamPrograms

/-!
# The halting presentation of Σ

The native halting predicate on N × N factors through Σ. Already its restriction
to input zero covers Σ by a regular epimorphism. A stream need not determine a
particular search program: we construct the program on its cover by trackers.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Computability.TuringMachine CategoryTheory CategoryTheory.Limits
open RealizabilityObject

noncomputable section

local notation "PCA" => nativeAlgebra

/-- On a stream, mere positivity and positivity with a supplied position
classify the same subobject: a tracker can recover a position on demand. -/
theorem streamObservation_support :
    streamObservation.{v} = truthFunction (fun s : streams.{v} =>
      ULift.up {_r | ∃ n : ℕ, (s (ULift.up n)).down = true}) := by
  apply (truthFunction_eq_iff _ _).mpr
  let compile := (PCA).curryPair ((PCA).compose searchIndex (PCA).first)
  refine ⟨(PCA).fanout ((PCA).kApply (PCA).identity) compile, fun a s ha =>
    ⟨(PCA).pair (PCA).identity (searchCode a), ?_, (PCA).identity, searchCode a, rfl, ?_, ?_⟩⟩
  · simp [compile, searchCode, (PCA).app_fanout]
  · intro n hn
    exact ⟨n, by simp, n, hn⟩
  · intro dummy h
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp ((searchOne_dom ha).mpr h)
    exact ⟨n, (searchCode_spec a dummy).symm ▸ hn, searchOne_hit ha hn⟩

/-- Machine convergence as an internal Σ-valued family, on the categorical product. -/
def halting : product naturalNumbers.{v} naturalNumbers ⟶ sigmaObject.{v} :=
  (Assembly.productComparisonIso _ _).inv ≫ Assembly.quotientMap haltingStreams ≫ presentStream

theorem haltingStreams_positive (e n : ℕ) :
    (∃ fuel : ℕ, ((haltingStreams.{v} (ULift.up e, ULift.up n)) (ULift.up fuel)).down = true) ↔
      (universal e n).Dom := by
  refine (exists_congr fun fuel => iff_of_eq (congrArg (· = true)
    (haltingStreams_bit.{v} e n fuel))).trans ?_
  simp only [Option.isSome_iff_exists, Part.dom_iff_mem,
    ← exists_simulate_iff_mem_universal]
  exact exists_comm

/-- Removing the Σ factor recovers convergence of the original partial evaluator
in the whole two-variable assembly context, not just after testing closed points. -/
theorem halting_classifies :
    (Assembly.productComparisonIso Assembly.naturalNumbers.{v} Assembly.naturalNumbers).hom ≫
        halting ≫ semidecidableTruth.arrow =
      truthFunction (fun x : Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers =>
        ULift.up {_r | (universal x.1.down x.2.down).Dom}) := by
  simp only [halting, Category.assoc, Iso.hom_inv_id_assoc, presentStream_arrow]
  rw [streamObservation_support, truthFunction_precomp]
  apply congrArg truthFunction
  funext x
  obtain ⟨⟨e⟩, ⟨n⟩⟩ := x
  exact ULift.ext (Set.ext fun _ => haltingStreams_positive.{v} e n)

def atZero : Assembly.naturalNumbers.{v} ⟶
    Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers :=
  Assembly.pairLift (𝟙 _) (Assembly.const _ (ULift.up 0))

def haltingAtZero : naturalNumbers.{v} ⟶ sigmaObject.{v} :=
  Assembly.quotientMap atZero ≫ (Assembly.productComparisonIso _ _).hom ≫ halting

@[reassoc]
theorem haltingAtZero_classifies :
    haltingAtZero.{v} ≫ semidecidableTruth.arrow =
      truthFunction (fun e : Assembly.naturalNumbers.{v} =>
        ULift.up {_r | (universal e.down 0).Dom}) := by
  simp only [haltingAtZero, Category.assoc, halting_classifies, truthFunction_precomp]
  rfl

/-- The two presentations agree on the regular cover of streams with a tracker. -/
theorem compileStream_halting :
    Assembly.quotientMap compileStream.{v} ≫ haltingAtZero =
      Assembly.quotientMap (Assembly.partitionedπ streams) ≫ presentStream := by
  apply (cancel_mono semidecidableTruth.arrow).mp
  rw [Category.assoc, haltingAtZero_classifies, Category.assoc, presentStream_arrow,
    streamObservation_support, truthFunction_precomp, truthFunction_precomp]
  apply congrArg truthFunction
  funext z
  apply ULift.ext
  apply Set.ext
  intro _
  change (universal (searchCode z.val.1) 0).Dom ↔ _
  rw [← nativeAlgebra_app, searchCode_spec]
  exact searchOne_dom z.property

/-- Every generalized semidecidable truth value has, locally, a native index.
No section of this regular epimorphism is used or asserted. -/
@[instance] theorem haltingAtZero_regularEpi : IsRegularEpi haltingAtZero.{v} := by
  have : StrongEpi (Assembly.quotientMap compileStream.{v} ≫ haltingAtZero) := by
    rw [compileStream_halting]
    change StrongEpi (Assembly.embedding.map (Assembly.partitionedπ streams) ≫ presentStream)
    infer_instance
  have := strongEpi_of_strongEpi (Assembly.quotientMap compileStream.{v}) haltingAtZero
  infer_instance

theorem haltingAtZero_image :
    imageSubobject (haltingAtZero.{v} ≫ semidecidableTruth.arrow) = semidecidableTruth := by
  rw [imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]

/-- Numerical indices and streams give the same cover-local criterion for a subobject. -/
theorem semidecidable_iff_locally_halting {X : NativeExactCompletion.{v}} (P : Subobject X) :
    Semidecidable P ↔ ∃ (U : NativeExactCompletion.{v}) (q : U ⟶ X), IsRegularEpi q ∧
      ∃ e : U ⟶ naturalNumbers, classifiedSubobject (e ≫ haltingAtZero ≫ semidecidableTruth.arrow) =
        substitute q P :=
  semidecidable_iff_locally_presented haltingAtZero P

end
end EffectiveTopos.Partiality
