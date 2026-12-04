module

public import EffectiveTopos.Topos.Partiality.HaltingPresentation

/-!
# Recognition on assemblies

A successful computation must return evidence in the fiber, not merely certify
that the underlying subset is inhabited. This lets dependent tests compose.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

variable {X : NativeAssembly.{v}}

/-- On valid inputs a recognizer terminates exactly on the predicate and
returns a realizer of that predicate whenever it terminates. -/
def Recognizes (r : ℕ) (P : Predicate (A := ℕ) X) : Prop :=
  ∀ a x, X.realizes a x →
    ((∃ b, P b x) → ((PCA).app r a).Dom) ∧ (∀ b ∈ (PCA).app r a, P b x)

/-- Delay an application until the resulting program receives a dummy argument. -/
def delay (r a : ℕ) := (PCA).curryPairAt ((PCA).compose r (PCA).first) a

theorem delay_spec (r a n : ℕ) : (PCA).app (delay r a) n = (PCA).app r a := by
  simp only [delay, (PCA).app_curryPairAt, (PCA).app_compose, (PCA).first_pair, Part.bind_some]

def delayMap (X : NativeAssembly.{v}) (r : ℕ) :
    Assembly.partitionedCover X ⟶ Assembly.naturalNumbers.{v} where
  toFun z := ULift.up (delay r z.val.1)
  tracked := ⟨(PCA).curryPair ((PCA).compose r (PCA).first), fun a z ha =>
    ⟨delay r a, by simp [delay], congrArg (delay r) ha⟩⟩

theorem semidecidable_of_recognizes {P : Predicate (A := ℕ) X} {r : ℕ} (hr : Recognizes r P) :
    Semidecidable (denoteRaw P) := by
  let q := Assembly.quotientMap (Assembly.partitionedπ X)
  apply (semidecidable_iff_locally_halting _).mpr
  refine ⟨_, q, inferInstanceAs (IsRegularEpi (Assembly.embedding.map (Assembly.partitionedπ X))),
    Assembly.quotientMap (delayMap X r), ?_⟩
  change classifiedSubobject _ = (Subobject.pullback q).obj (classifiedSubobject _)
  rw [← classifiedSubobject_comp, haltingAtZero_classifies]
  unfold q
  rw [truthFunction_precomp, truthFunction_precomp]
  apply congrArg classifiedSubobject
  apply (truthFunction_eq_iff _ _).mpr
  refine ⟨(PCA).fanout ((PCA).curryPair ((PCA).compose r (PCA).first))
    ((PCA).kApply (PCA).identity), fun a z ha => ?_⟩
  change a = z.val.1 at ha
  subst a
  obtain ⟨hc, hs⟩ := hr z.val.1 z.val.2 z.property
  refine ⟨(PCA).pair (delay r z.val.1) (PCA).identity, ?_, _, _, rfl, ?_, ?_⟩
  · simp [delay, (PCA).app_fanout]
  · intro n hn
    change (TuringMachine.universal (delay r z.val.1) 0).Dom at hn
    rw [← TuringMachine.nativeAlgebra_app, delay_spec] at hn
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hn
    exact ⟨b, (delay_spec _ _ _).symm ▸ hb, hs b hb⟩
  · intro b hb
    refine ⟨b, by simp, ?_⟩
    change (TuringMachine.universal (delay r z.val.1) 0).Dom
    rw [← TuringMachine.nativeAlgebra_app, delay_spec]
    exact hc ⟨b, hb⟩

theorem recognizes_of_semidecidable (P : Predicate (A := ℕ) X) (h : Semidecidable (denoteRaw P)) :
    ∃ r, Recognizes r P := by
  obtain ⟨s, hs⟩ := h
  let π := Assembly.partitionedπ X
  obtain ⟨k, hk⟩ := exists_lift_of_partitioned haltingAtZero (Assembly.quotientMap π ≫ s)
  obtain ⟨f, rfl⟩ := Assembly.embedding_full k
  have he : Assembly.quotientMap f ≫ haltingAtZero ≫ semidecidableTruth.arrow =
      Assembly.quotientMap π ≫ truthFunction (predicateTruth P) := by
    rw [← Category.assoc, hk, Category.assoc]
    exact congrArg _ ((classifiedSubobject_injective _ ) hs)
  rw [haltingAtZero_classifies, truthFunction_precomp, truthFunction_precomp] at he
  obtain ⟨d, hd⟩ := (truthFunction_eq_iff _ _).mp he
  obtain ⟨t, ht⟩ := f.tracked
  let run := (PCA).sApply t ((PCA).kApply 0)
  refine ⟨(PCA).sApply ((PCA).compose (PCA).first d) run, fun a x ha => ?_⟩
  let z : Assembly.partitionedCover X := ⟨(a, x), ha⟩
  obtain ⟨_, hpair, forward, backward, rfl, hforward, hback⟩ := hd a z rfl
  obtain ⟨code, hcode, hc⟩ := ht a z rfl
  change code = (f z).down at hc
  subst code
  have eqn : (PCA).app ((PCA).sApply ((PCA).compose (PCA).first d) run) a =
      ((PCA).app (f z).down 0).bind ((PCA).app forward) := by
    simp only [run, (PCA).app_sApply, (PCA).app_compose, Part.eq_some_iff.mpr hpair,
      (PCA).first_pair, Part.eq_some_iff.mpr hcode, (PCA).app_kApply, Part.bind_some]
  rw [eqn]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨_, _, hdom⟩ := hback b hb
    change (TuringMachine.universal (f z).down 0).Dom at hdom
    rw [← TuringMachine.nativeAlgebra_app] at hdom
    obtain ⟨c, hc⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨v, hv, _⟩ := hforward c (TuringMachine.nativeAlgebra_app ▸ hdom)
    exact Part.dom_iff_mem.mpr ⟨v, Part.mem_bind hc hv⟩
  · intro b hb
    obtain ⟨c, hc, hv⟩ := Part.mem_bind_iff.mp hb
    have hdom := (Part.dom_iff_mem.mpr ⟨c, hc⟩)
    obtain ⟨v, hv', hP⟩ := hforward c (TuringMachine.nativeAlgebra_app ▸ hdom)
    exact Part.mem_unique hv' hv ▸ hP

theorem semidecidable_iff_recognizes (P : Predicate (A := ℕ) X) :
    Semidecidable (denoteRaw P) ↔ ∃ r, Recognizes r P :=
  ⟨recognizes_of_semidecidable P, fun ⟨_, h⟩ => semidecidable_of_recognizes h⟩

theorem semidecidable_of_cover {X Y : NativeExactCompletion.{v}} (q : X ⟶ Y) [IsRegularEpi q]
    (P : Subobject Y) (h : Semidecidable (substitute q P)) : Semidecidable P := by
  obtain ⟨s, hs⟩ := h
  apply (semidecidable_iff_locally_presented (𝟙 sigmaObject) P).mpr
  exact ⟨_, q, inferInstance, s, by rw [Category.id_comp]; exact hs⟩

end
end EffectiveTopos.Partiality
