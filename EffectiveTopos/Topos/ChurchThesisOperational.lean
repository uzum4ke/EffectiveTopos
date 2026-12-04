module

public import EffectiveTopos.Topos.ChurchThesis
public import EffectiveTopos.Computability.SimulationSearch

/-!
# Church's Thesis with explicit finite execution witnesses

The application atom is internally equivalent to existence of a bounded run.
Thus the closed thesis can use the primitive-recursive simulation predicate:
`∀ f : N^N, ∃ e : N, ∀ n : N, ∃ fuel : N, simulate(e,fuel,n) = some(f(n))`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

def churchTraceContext := Assembly.product churchApplicationContext.{v} Assembly.naturalNumbers.{v}

def churchTrace : AssemblyPredicates churchTraceContext.{v} :=
  ⟨LogicalPredicates.mk (fun a x => churchTraceContext.realizes a x ∧
      TuringMachine.simulate x.1.1.2.down x.2.down x.1.2.down =
        some (x.1.1.1.down x.1.2.down)), Entails.of_imp fun _ _ h => h.1⟩

theorem churchApplication_trace :
    churchApplication.{v} = contextExists
      (Assembly.fst churchApplicationContext Assembly.naturalNumbers) churchTrace := by
  apply le_antisymm
  · refine ⟨(PCA).fanout (PCA).identity TuringMachine.contextSimulationIndex, ?_⟩
    rintro a x ⟨ha, happ⟩
    obtain ⟨b, n, rfl, hb, hn⟩ := ha
    obtain ⟨f, e, rfl, hf, he⟩ := hb
    change n = x.2.down at hn
    change e = x.1.2.down at he
    subst n
    subst e
    obtain ⟨fuel, hmem, hsim⟩ := TuringMachine.simulationFuel_correct happ
    refine ⟨(PCA).pair ((PCA).pair ((PCA).pair f x.1.2.down) x.2.down) fuel, ?_,
      (x, ULift.up fuel), rfl, ?_, hsim⟩
    · rw [(PCA).app_fanout, (PCA).app_identity, Part.bind_some]
      apply Part.mem_map
      rw [TuringMachine.nativeAlgebra_app, TuringMachine.contextSimulationIndex_spec]
      exact hmem
    · exact ⟨_, fuel, rfl, ⟨_, _, rfl, ⟨f, _, rfl, hf, rfl⟩, rfl⟩, rfl⟩
  · apply (context_exists_adj _ _ _).mpr
    refine ⟨(PCA).fanout (PCA).identity (PCA).first, ?_⟩
    rintro a x ⟨ha, hsim⟩
    obtain ⟨b, fuel, rfl, hb, hf⟩ := ha
    refine ⟨(PCA).pair ((PCA).pair b fuel) b, by simp [(PCA).app_fanout],
      _, b, rfl, ⟨b, fuel, rfl, hb, hf⟩, hb, ?_⟩
    exact TuringMachine.exists_simulate_iff_mem_universal.mp ⟨x.2.down, hsim⟩

def operationalChurchBody : AssemblyPredicates churchFunctions.{v} :=
  contextExists (Assembly.fst churchFunctions Assembly.naturalNumbers)
    (contextForall (Assembly.fst churchIndexContext Assembly.naturalNumbers)
      (contextExists (Assembly.fst churchApplicationContext Assembly.naturalNumbers) churchTrace))

theorem operationalChurchBody_eq : operationalChurchBody.{v} = churchBody := by
  simp only [operationalChurchBody, ← churchApplication_trace, churchBody]

def operationalChurchThesisOnExponential :
    Subobject ((ihom naturalNumbers.{v}).obj naturalNumbers) :=
  substitute computableFunctionObjectIso.inv (contextDenote operationalChurchBody)

theorem operational_church_thesis_valid :
    InternalLogic.Valid operationalChurchThesisOnExponential.{v} := by
  simpa only [operationalChurchThesisOnExponential, operationalChurchBody_eq,
    churchThesisOnExponential] using church_thesis_on_exponential.{v}

end

end EffectiveTopos.RealizabilityObject
