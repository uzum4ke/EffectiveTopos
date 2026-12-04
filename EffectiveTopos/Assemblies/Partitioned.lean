module

public import EffectiveTopos.Assemblies.Regular

/-!
# Partitioned assemblies and projective covers

A partitioned assembly has exactly one realizer for each element. Every
assembly has a regular cover by one, and such assemblies lift through all
regular epimorphisms.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

class IsPartitioned (X : Assembly.{u, v} p) : Prop where
  unique_realizer : ∀ x a b, X.realizes a x → X.realizes b x → a = b

noncomputable def realizer (X : Assembly.{u, v} p) (x : X) : A :=
  Classical.choose (X.inhabited x)

theorem realizer_spec (X : Assembly.{u, v} p) (x : X) : X.realizes (realizer X x) x :=
  Classical.choose_spec (X.inhabited x)

theorem realizer_eq {X : Assembly.{u, v} p} [IsPartitioned X] {a : A} {x : X}
    (h : X.realizes a x) : a = realizer X x :=
  IsPartitioned.unique_realizer x a _ h (realizer_spec X x)

abbrev partitionedCover (X : Assembly.{u, v} p) : Assembly.{u, max u v} p where
  Carrier := {ax : A × X // X.realizes ax.1 ax.2}
  realizes := fun a ax => a = ax.val.1
  inhabited ax := ⟨ax.val.1, rfl⟩

instance (X : Assembly.{u, v} p) : IsPartitioned (partitionedCover X) where
  unique_realizer _ _ _ h k := h.trans k.symm

def partitionedπ (X : Assembly.{u, max u v} p) : partitionedCover X ⟶ X where
  toFun ax := ax.val.2
  tracked := ⟨p.identity, fun a ax h => ⟨a, by simp, h.symm ▸ ax.property⟩⟩

theorem cover_partitionedπ (X : Assembly.{u, max u v} p) : Cover (partitionedπ X) := by
  refine ⟨p.identity, fun a x h => ⟨⟨(a, x), h⟩, a, rfl, by simp, rfl⟩⟩

instance (X : Assembly.{u, max u v} p) : IsRegularEpi (partitionedπ X) :=
  isRegularEpi_of_cover _ (cover_partitionedπ X)

abbrev partitionedUnit (p : PartialCombinatoryAlgebra A) : Assembly.{u, v} p where
  Carrier := PUnit
  realizes a _ := a = p.k
  inhabited _ := ⟨p.k, rfl⟩

instance : IsPartitioned (partitionedUnit.{u, v} p) where
  unique_realizer _ _ _ h k := h.trans k.symm

def partitionedUnitIsTerminal : IsTerminal (partitionedUnit.{u, v} p) :=
  IsTerminal.ofUniqueHom (fun X => {
    toFun := fun _ => PUnit.unit
    tracked := ⟨p.kApply p.k, fun _ _ _ => ⟨p.k, by simp, rfl⟩⟩ })
    (fun _ _ => Hom.ext fun _ => @Subsingleton.elim PUnit _ _ _)

/-- Every partitioned assembly lifts through a uniform cover. -/
theorem exists_lift_of_partitioned {P X Y : Assembly.{u, v} p} [IsPartitioned P]
    (e : X ⟶ Y) (he : Cover e) (f : P ⟶ Y) : ∃ g : P ⟶ X, g ≫ e = f := by
  classical
  obtain ⟨s, hs⟩ := f.tracked
  obtain ⟨r, hr⟩ := he
  have lifts (x : P) : ∃ (y : X) (b c : A), e y = f x ∧
      b ∈ p.app s (realizer P x) ∧ c ∈ p.app r b ∧ X.realizes c y := by
    obtain ⟨b, hb, hby⟩ := hs (realizer P x) x (realizer_spec P x)
    obtain ⟨y, c, hy, hc, hcy⟩ := hr b (f x) hby
    exact ⟨y, b, c, hy, hb, hc, hcy⟩
  choose g b c hg hb hc hcx using lifts
  refine ⟨⟨g, p.compose r s, ?_⟩, Hom.ext hg⟩
  intro a x ha
  rw [realizer_eq ha]
  exact ⟨c x, by rw [p.app_compose]; exact Part.mem_bind (hb x) (hc x), hcx x⟩

instance (X Y : Assembly.{u, v} p) [IsPartitioned X] [IsPartitioned Y] :
    IsPartitioned (product X Y) where
  unique_realizer := by
    rintro xy _ _ ⟨a, b, rfl, ha, hb⟩ ⟨c, d, rfl, hc, hd⟩
    exact congrArg₂ p.pair (IsPartitioned.unique_realizer xy.1 _ _ ha hc)
      (IsPartitioned.unique_realizer xy.2 _ _ hb hd)

end EffectiveTopos.Assembly
