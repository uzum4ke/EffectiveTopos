module

public import EffectiveTopos.Realizability.Predicates
public import EffectiveTopos.Computability.Abstraction

/-!
# Programs for intuitionistic predicate logic

All entailments use one program for the whole context. Disjunction is tagged,
implication is tracked application, and universal quantification is delayed
application, so that empty fibers impose no termination requirement.
-/

@[expose] public section

universe u v w

namespace EffectiveTopos.Realizability

open Computability

variable {A : Type u} (p : PartialCombinatoryAlgebra A)
variable {I : Type v} {J : Type w}

def topPred : Predicate (A := A) I := fun _ _ => True

def botPred : Predicate (A := A) I := fun _ _ => False

def joinPred (P Q : Predicate (A := A) I) : Predicate (A := A) I :=
  fun r i => (∃ a, r = p.pair p.k a ∧ P a i) ∨
    (∃ b, r = p.pair p.falsehood b ∧ Q b i)

def impPred (P Q : Predicate (A := A) I) : Predicate (A := A) I :=
  fun r i => ∀ a, P a i → ∃ b, b ∈ p.app r a ∧ Q b i

def reindexPred (f : I → J) (P : Predicate (A := A) J) : Predicate (A := A) I :=
  fun a i => P a (f i)

def existsAlong (f : I → J) (P : Predicate (A := A) I) : Predicate (A := A) J :=
  fun a j => ∃ i, f i = j ∧ P a i

/-- A function producing a fiber realizer on any dummy input. In an empty
fiber it need not terminate. This formulation works for arbitrary functions. -/
def forallAlong (f : I → J) (P : Predicate (A := A) I) : Predicate (A := A) J :=
  fun r j => ∀ i, f i = j → ∀ a, ∃ b, b ∈ p.app r a ∧ P b i

theorem entails_top (P : Predicate (A := A) I) : Entails p P topPred :=
  Entails.of_imp fun _ _ _ => trivial

theorem bot_entails (P : Predicate (A := A) I) : Entails p botPred P :=
  Entails.of_imp fun _ _ h => h.elim

theorem join_left (P Q : Predicate (A := A) I) : Entails p P (joinPred p P Q) :=
  ⟨p.fanout (p.kApply p.k) p.identity, fun a i ha =>
    ⟨p.pair p.k a, by simp [p.app_fanout], Or.inl ⟨a, rfl, ha⟩⟩⟩

theorem join_right (P Q : Predicate (A := A) I) : Entails p Q (joinPred p P Q) :=
  ⟨p.fanout (p.kApply p.falsehood) p.identity, fun a i ha =>
    ⟨p.pair p.falsehood a, by simp [p.app_fanout], Or.inr ⟨a, rfl, ha⟩⟩⟩

def caseCode (r s : A) : A :=
  let x : PartialCombinatoryAlgebra.Term A Unit := .var ()
  p.abstract () (fun _ => p.k) (.app
    (.app (.app (.app (.atom p.first) x) (.atom r)) (.atom s))
    (.app (.atom p.second) x))

theorem caseCode_left (r s a : A) : p.app (caseCode p r s) (p.pair p.k a) = p.app r a := by
  simp [caseCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, p.kApply_spec]

theorem caseCode_right (r s a : A) :
    p.app (caseCode p r s) (p.pair p.falsehood a) = p.app s a := by
  simp [caseCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    PartialCombinatoryAlgebra.falsehood]

theorem join_elim {P Q R : Predicate (A := A) I}
    (h : Entails p P R) (k : Entails p Q R) : Entails p (joinPred p P Q) R := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨caseCode p r s, ?_⟩
  rintro a i (⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩)
  · simpa only [caseCode_left] using hr b i hb
  · simpa only [caseCode_right] using hs b i hb

theorem imp_adj (P Q R : Predicate (A := A) I) :
    Entails p R (impPred p P Q) ↔ Entails p (meet p R P) Q := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨p.sApply (p.compose r p.first) p.second, ?_⟩
    rintro _ i ⟨a, b, rfl, ha, hb⟩
    obtain ⟨c, hc, hcp⟩ := hr a i ha
    obtain ⟨d, hd, hdQ⟩ := hcp b hb
    refine ⟨d, ?_, hdQ⟩
    simp only [p.app_sApply, p.app_compose, p.first_pair, p.second_pair, Part.bind_some]
    exact Part.mem_bind hc hd
  · rintro ⟨r, hr⟩
    refine ⟨p.curryPair r, fun a i ha => ⟨p.curryPairAt r a, by simp, ?_⟩⟩
    intro b hb
    simpa only [p.app_curryPairAt] using hr (p.pair a b) i ⟨a, b, rfl, ha, hb⟩

theorem imp_mono {P P' Q Q' : Predicate (A := A) I}
    (h : Entails p P' P) (k : Entails p Q Q') :
    Entails p (impPred p P Q) (impPred p P' Q') := by
  apply (imp_adj p P' Q' _).mpr
  apply Entails.trans _ k
  apply Entails.trans (meet_intro p (meet_left p _ _) ((meet_right p _ _).trans h))
  exact (imp_adj p P Q _).mp (Entails.refl _)

theorem exists_adj (f : I → J) (P : Predicate (A := A) I) (Q : Predicate (A := A) J) :
    Entails p (existsAlong f P) Q ↔ Entails p P (reindexPred f Q) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun a i ha => hr a (f i) ⟨i, rfl, ha⟩⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rintro a j ⟨i, rfl, ha⟩
    exact hr a i ha

theorem forall_adj (f : I → J) (P : Predicate (A := A) I) (Q : Predicate (A := A) J) :
    Entails p (reindexPred f Q) P ↔ Entails p Q (forallAlong p f P) := by
  constructor
  · rintro ⟨r, hr⟩
    let body : PartialCombinatoryAlgebra.Term A (Fin 2) := .app (.atom r) (.var 0)
    refine ⟨p.lambda₂ body, fun a j ha => ⟨p.lambda₂At body a, by simp, ?_⟩⟩
    intro i hi b
    have hQ : Q a (f i) := hi ▸ ha
    obtain ⟨c, hc, hP⟩ := hr a i hQ
    refine ⟨c, ?_, hP⟩
    simpa [p.app_lambda₂At, body, PartialCombinatoryAlgebra.evaluate] using hc
  · rintro ⟨r, hr⟩
    refine ⟨p.sApply r (p.kApply p.k), fun a i ha => ?_⟩
    obtain ⟨b, hb, hforall⟩ := hr a (f i) ha
    obtain ⟨c, hc, hP⟩ := hforall i rfl p.k
    refine ⟨c, ?_, hP⟩
    simp only [p.app_sApply, p.app_kApply, Part.bind_some]
    exact Part.mem_bind hb hc

theorem reindex_meet (f : I → J) (P Q : Predicate (A := A) J) :
    reindexPred f (meet p P Q) = meet p (reindexPred f P) (reindexPred f Q) := rfl

theorem reindex_join (f : I → J) (P Q : Predicate (A := A) J) :
    reindexPred f (joinPred p P Q) = joinPred p (reindexPred f P) (reindexPred f Q) := rfl

theorem reindex_imp (f : I → J) (P Q : Predicate (A := A) J) :
    reindexPred f (impPred p P Q) = impPred p (reindexPred f P) (reindexPred f Q) := rfl

end EffectiveTopos.Realizability
