module

public import EffectiveTopos.ExactCompletion.Category
public import EffectiveTopos.Assemblies.Regular

/-!
# The assembly embedding

An assembly embeds as its diagonal realizability relation. Tracked functions
embed as graphs whose realizers are source realizers. The target realizer is
computed by the function's tracker, rather than supplied by ambient choice.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability Realizability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

def diagonalPred (X : Assembly.{u, v} p) : Predicate (A := A) (X × X) :=
  fun a xy => xy.1 = xy.2 ∧ X.realizes a xy.1

def diagonal (X : Assembly.{u, v} p) : Realizability.Relation p X X :=
  Realizability.Relation.mk (diagonalPred X)

theorem diagonal_symmetric (X : Assembly.{u, v} p) : (diagonal X).dagger = diagonal X := by
  apply Quotient.sound
  constructor
  · apply Entails.of_imp
    intro a ⟨x, y⟩ h
    change y = x ∧ X.realizes a y at h
    change x = y ∧ X.realizes a x
    exact ⟨h.1.symm, h.1 ▸ h.2⟩
  · apply Entails.of_imp
    intro a ⟨x, y⟩ h
    change x = y ∧ X.realizes a x at h
    change y = x ∧ X.realizes a y
    exact ⟨h.1.symm, h.1 ▸ h.2⟩

theorem diagonal_idempotent (X : Assembly.{u, v} p) :
    (diagonal X).comp (diagonal X) = diagonal X := by
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, ⟨hxy, hx⟩, ⟨hyz, _⟩⟩
    exact ⟨a, by simp, hxy.trans hyz, hx⟩
  · refine ⟨p.fanout p.identity p.identity, ?_⟩
    rintro a ⟨x, z⟩ ⟨hxz, hx⟩
    exact ⟨p.pair a a, by simp [p.app_fanout], x, a, a, rfl, ⟨rfl, hx⟩, hxz, hx⟩

abbrev quotientObject (X : Assembly.{u, v} p) : RealizabilityObject p where
  Carrier := X
  equality := diagonal X
  symmetric := diagonal_symmetric X
  idempotent := diagonal_idempotent X

def graphPred {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : Predicate (A := A) (X × Y) :=
  fun a xy => f xy.1 = xy.2 ∧ X.realizes a xy.1

def graph {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : Realizability.Relation p X Y :=
  Realizability.Relation.mk (graphPred f)

def quotientMap {X Y : Assembly.{u, v} p} (f : X ⟶ Y) : quotientObject X ⟶ quotientObject Y where
  relation := graph f
  left := by
    apply Quotient.sound
    constructor
    · refine ⟨p.second, ?_⟩
      rintro _ ⟨x, y⟩ ⟨x', a, b, rfl, ⟨hxx, _⟩, ⟨hxy, hx⟩⟩
      change x = x' at hxx
      subst x'
      exact ⟨b, by simp, hxy, hx⟩
    · refine ⟨p.fanout p.identity p.identity, ?_⟩
      rintro a ⟨x, y⟩ ⟨hxy, hx⟩
      exact ⟨p.pair a a, by simp [p.app_fanout], x, a, a, rfl, ⟨rfl, hx⟩, hxy, hx⟩
  right := by
    obtain ⟨r, hr⟩ := f.tracked
    apply Quotient.sound
    constructor
    · refine ⟨p.first, ?_⟩
      rintro _ ⟨x, y⟩ ⟨y', a, b, rfl, ⟨hxy, hx⟩, ⟨hyy, _⟩⟩
      exact ⟨a, by simp, hxy.trans hyy, hx⟩
    · refine ⟨p.fanout p.identity r, ?_⟩
      rintro a ⟨x, y⟩ ⟨hxy, hx⟩
      obtain ⟨b, hb, hy⟩ := hr a x hx
      refine ⟨p.pair a b, ?_, f x, a, b, rfl, ⟨rfl, hx⟩, hxy, hy⟩
      rw [p.app_fanout, p.app_identity, Part.bind_some]
      exact Part.mem_map _ hb
  total := by
    refine ⟨p.fanout p.identity p.identity, ?_⟩
    rintro a ⟨x, x'⟩ ⟨hxx, hx⟩
    refine ⟨p.pair a a, by simp [p.app_fanout], f x, a, a, rfl, ⟨rfl, hx⟩, ?_⟩
    exact ⟨congrArg f hxx.symm, hxx ▸ hx⟩
  single := by
    obtain ⟨r, hr⟩ := f.tracked
    refine ⟨p.compose r p.first, ?_⟩
    rintro _ ⟨y, y'⟩ ⟨x, a, b, rfl, ⟨hxy, hx⟩, ⟨hxy', _⟩⟩
    change f x = y at hxy
    change f x = y' at hxy'
    obtain ⟨c, hc, hy⟩ := hr a x hx
    refine ⟨c, ?_, hxy.symm.trans hxy', ?_⟩
    · simpa only [p.app_compose, p.first_pair, Part.bind_some] using hc
    · change Y.realizes c y
      exact hxy ▸ hy

theorem graph_comp {X Y Z : Assembly.{u, v} p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (graph f).comp (graph g) = graph (f ≫ g) := by
  obtain ⟨r, hr⟩ := f.tracked
  apply Quotient.sound
  constructor
  · refine ⟨p.first, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a, b, rfl, ⟨hxy, hx⟩, ⟨hyz, _⟩⟩
    exact ⟨a, by simp, (congrArg g hxy).trans hyz, hx⟩
  · refine ⟨p.fanout p.identity r, ?_⟩
    rintro a ⟨x, z⟩ ⟨hxz, hx⟩
    obtain ⟨b, hb, hy⟩ := hr a x hx
    refine ⟨p.pair a b, ?_, f x, a, b, rfl, ⟨rfl, hx⟩, hxz, hy⟩
    rw [p.app_fanout, p.app_identity, Part.bind_some]
    exact Part.mem_map _ hb

/-- The canonical embedding of assemblies in the category of quotient presentations. -/
def embedding : Assembly.{u, v} p ⥤ RealizabilityObject.{u, v} p where
  obj := quotientObject
  map := quotientMap
  map_id _ := RealizabilityObject.Hom.ext rfl
  map_comp f g := RealizabilityObject.Hom.ext (graph_comp f g).symm

instance : (embedding (p := p)).Faithful where
  map_injective := by
    intro X Y f g h
    have he : graph f = graph g := congrArg RealizabilityObject.Hom.relation h
    obtain ⟨r, hr⟩ := (Quotient.eq.mp he).1
    apply Hom.ext
    intro x
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨_, _, hg, _⟩ := hr a (x, f x) ⟨rfl, ha⟩
    exact hg.symm

/-- Every functional relation between embedded assemblies is the graph of a
tracked function. Its tracker is recovered uniformly from totality and support. -/
theorem embedding_full {X Y : Assembly.{u, v} p}
    (h : quotientObject X ⟶ quotientObject Y) : ∃ f : X ⟶ Y, quotientMap f = h := by
  classical
  rcases h with ⟨F, hL, hR, hT, hS⟩
  induction F using Quotient.inductionOn with | _ P => ?_
  obtain ⟨rt, ht⟩ := hT
  obtain ⟨rs, hs⟩ := hS
  obtain ⟨rl, hl⟩ := (Quotient.eq.mp hL).2
  obtain ⟨rr, hr⟩ := (Quotient.eq.mp hR).2
  have unique (x : X) (y y' : Y) (a b : A) (ha : P a (x, y)) (hb : P b (x, y')) :
      y = y' := by
    obtain ⟨_, _, he, _⟩ := hs (p.pair a b) (y, y') ⟨x, a, b, rfl, ha, hb⟩
    exact he
  have existsP (x : X) : ∃ y : Y, ∃ b, P b (x, y) := by
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨_, _, y, b, _, _, hb, _⟩ := ht a (x, x) ⟨rfl, ha⟩
    exact ⟨y, b, hb⟩
  let f : X → Y := fun x => Classical.choose (existsP x)
  have spec (x : X) : ∃ b, P b (x, f x) := Classical.choose_spec (existsP x)
  have value (x : X) (y : Y) (b : A) (hb : P b (x, y)) : f x = y := by
    obtain ⟨a, ha⟩ := spec x
    exact unique x (f x) y a b ha hb
  let g : X ⟶ Y := {
    toFun := f
    tracked := by
      refine ⟨p.compose p.second (p.compose rr (p.compose p.first rt)), fun a x hx => ?_⟩
      obtain ⟨_, hn, y, b, c, rfl, hb, _⟩ := ht a (x, x) ⟨rfl, hx⟩
      obtain ⟨_, hm, y', b', d, rfl, _, hyy, hy⟩ := hr b (x, y) hb
      have step₁ : b ∈ p.app (p.compose p.first rt) a := by
        rw [p.app_compose]
        exact Part.mem_bind hn (by simp)
      have step₂ : p.pair b' d ∈ p.app (p.compose rr (p.compose p.first rt)) a := by
        rw [p.app_compose]
        exact Part.mem_bind step₁ hm
      refine ⟨d, ?_, ?_⟩
      · rw [p.app_compose]
        exact Part.mem_bind step₂ (by simp)
      · change y' = y at hyy
        exact (hyy.trans (value x y b hb).symm) ▸ hy }
  refine ⟨g, RealizabilityObject.Hom.ext ?_⟩
  apply Quotient.sound
  constructor
  · refine ⟨p.compose p.first rt, ?_⟩
    rintro a ⟨x, y⟩ ⟨hxy, hx⟩
    obtain ⟨_, hn, y', b, c, rfl, hb, _⟩ := ht a (x, x) ⟨rfl, hx⟩
    refine ⟨b, ?_, ?_⟩
    · rw [p.app_compose]
      exact Part.mem_bind hn (by simp)
    · change f x = y at hxy
      exact ((value x y' b hb).symm.trans hxy) ▸ hb
  · refine ⟨p.compose p.first rl, ?_⟩
    intro a xy ha
    obtain ⟨_, hn, x', b, c, rfl, ⟨_, hx⟩, _⟩ := hl a xy ha
    refine ⟨b, ?_, value xy.1 xy.2 a ha, hx⟩
    rw [p.app_compose]
    exact Part.mem_bind hn (by simp)

instance : (embedding (p := p)).Full where
  map_surjective := embedding_full

end EffectiveTopos.Assembly
