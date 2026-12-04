module

public import EffectiveTopos.Topos.Logic
public import EffectiveTopos.Topos.NumericalMeaning

/-!
# Internal Church's Thesis

The formula is `∀ f : N^N, ∃ e : N, ∀ n : N, App(e,n,f(n))`.
`App` uses the native partial evaluator, with its verified finite-machine
operational semantics. The existential index is extracted uniformly from the
input realizer of `f`; no map choosing an index from a function is asserted.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

def churchFunctions : Assembly.{0, v} TuringMachine.nativeAlgebra :=
  Assembly.computableFunctions

def churchIndexContext := Assembly.product churchFunctions.{v} Assembly.naturalNumbers.{v}

def churchApplicationContext :=
  Assembly.product churchIndexContext.{v} Assembly.naturalNumbers.{v}

/-- The application graph, evaluated at `f(n)`, in context `(f,e,n)`. -/
def churchApplication : AssemblyPredicates churchApplicationContext.{v} :=
  ⟨LogicalPredicates.mk (fun a x => (churchApplicationContext.{v}).realizes a x ∧
      x.1.1.down x.2.down ∈ TuringMachine.universal x.1.2.down x.2.down),
    Entails.of_imp fun _ _ h => h.1⟩

def churchBody : AssemblyPredicates churchFunctions.{v} :=
  contextExists (Assembly.fst churchFunctions.{v} Assembly.naturalNumbers.{v})
    (contextForall (Assembly.fst churchIndexContext Assembly.naturalNumbers) churchApplication)

private def indexedFunction : AssemblyPredicates churchIndexContext.{v} :=
  ⟨LogicalPredicates.mk (fun a x => (churchIndexContext.{v}).realizes a x ∧
      ∀ n, TuringMachine.universal x.2.down n = Part.some (x.1.down n)),
    Entails.of_imp fun _ _ h => h.1⟩

private theorem indexedFunction_total :
    (⊤ : AssemblyPredicates churchFunctions.{v}) ≤
      contextExists (Assembly.fst churchFunctions Assembly.naturalNumbers) indexedFunction := by
  refine ⟨(PCA).fanout (PCA).identity (PCA).identity, fun a f ha => ?_⟩
  refine ⟨(PCA).pair a a, by simp [(PCA).app_fanout], (f, ULift.up a), rfl, ?_⟩
  exact ⟨⟨a, a, rfl, ha, rfl⟩, ha⟩

private theorem indexedFunction_correct :
    indexedFunction ≤ contextForall
      (Assembly.fst churchIndexContext.{v} Assembly.naturalNumbers) churchApplication := by
  apply (context_forall_adj _ _ _).mp
  refine ⟨(PCA).first, ?_⟩
  rintro _ x ⟨a, b, rfl, ha, hb⟩
  refine ⟨a, by simp, ha, ?_⟩
  exact Part.eq_some_iff.mp (hb.2 x.2.down)

theorem churchBody_valid : (⊤ : AssemblyPredicates churchFunctions.{v}) ≤ churchBody :=
  indexedFunction_total.trans ((contextExists _).monotone indexedFunction_correct)

/-- The internally quantified numerical formula, initially in an assembly
presentation of the genuine exponential `N^N`. -/
def churchThesis : Subobject (Assembly.quotientObject (Assembly.unit.{0, v} PCA)) :=
  forallSubobject (Assembly.quotientMap (Assembly.toUnit churchFunctions.{v}))
    (contextDenote churchBody)

theorem church_thesis_valid : InternalLogic.Valid churchThesis.{v} := by
  apply (pullback_forall_adj _ _ _).mp
  simpa only [Subobject.pullback_top, contextDenote_top] using
    (contextDenote_le_iff _ _).mpr churchBody_valid

/-- The same body transported to the categorical function object. -/
def churchThesisOnExponential : Subobject ((CategoryTheory.ihom naturalNumbers.{v}).obj
    naturalNumbers.{v}) :=
  substitute computableFunctionObjectIso.inv (contextDenote churchBody)

theorem church_thesis_on_exponential :
    InternalLogic.Valid churchThesisOnExponential.{v} := by
  have h : ⊤ ≤ contextDenote churchBody.{v} := by
    simpa only [contextDenote_top] using
      (contextDenote_le_iff _ _).mpr churchBody_valid.{v}
  simp only [InternalLogic.Valid, churchThesisOnExponential, top_le_iff.mp h,
    substitute_top, le_refl]

theorem churchApplication_operational (x : churchApplicationContext.{v}) (a : ℕ) :
    ((churchApplicationContext.{v}).realizes a x ∧ x.1.1.down x.2.down ∈
      TuringMachine.universal x.1.2.down x.2.down) ↔
    ((churchApplicationContext.{v}).realizes a x ∧ ∃ fuel,
      TuringMachine.simulate x.1.2.down fuel x.2.down = some (x.1.1.down x.2.down)) := by
  rw [TuringMachine.exists_simulate_iff_mem_universal]

end

end EffectiveTopos.RealizabilityObject
