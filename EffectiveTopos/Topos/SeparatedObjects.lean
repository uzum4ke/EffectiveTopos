module

public import EffectiveTopos.Topos.GlobalAdjunction
public import EffectiveTopos.Topos.DoubleNegationDense

/-!
# Double-negation separated objects are assemblies

Separatedness means uniqueness of extension along every double-negation dense
monomorphism. It is equivalent to global points separating maps into the
object, and to monicity of the global-sections unit. A monic unit exhibits the
object as a subobject of an embedded constant assembly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : RealizabilityObject.{u, max u v} p}

noncomputable section

def DoubleNegationSeparated (X : RealizabilityObject.{u, max u v} p) : Prop :=
  ∀ ⦃U V : RealizabilityObject.{u, max u v} p⦄ (m : U ⟶ V) [Mono m],
    DoubleNegationDense (Subobject.mk m) → Function.Injective (fun f : V ⟶ X => m ≫ f)

def GlobalPointsSeparate (X : RealizabilityObject.{u, max u v} p) : Prop :=
  ∀ ⦃Y : RealizabilityObject.{u, max u v} p⦄ (f g : Y ⟶ X),
    (∀ a : globalOne p ⟶ Y, a ≫ f = a ≫ g) → f = g

theorem assembly_globalPointsSeparate (P : Assembly.{u, max u v} p) :
    GlobalPointsSeparate (Assembly.quotientObject P) := by
  intro Y f g h
  let C := assemblyPresentation Y
  apply (cancel_epi C.quotient).mp
  let a := Assembly.embedding.preimage (C.quotient ≫ f)
  let b := Assembly.embedding.preimage (C.quotient ≫ g)
  have he : a = b := by
    apply Assembly.Hom.ext
    intro x
    apply assemblyPoint_injective P
    have hh := h (assemblyPoint C.base x ≫ C.quotient)
    change (assemblyPoint C.base x ≫ C.quotient) ≫ f =
      (assemblyPoint C.base x ≫ C.quotient) ≫ g at hh
    rw [Category.assoc, Category.assoc] at hh
    have ha : Assembly.quotientMap a = C.quotient ≫ f := Assembly.embedding.map_preimage _
    have hb : Assembly.quotientMap b = C.quotient ≫ g := Assembly.embedding.map_preimage _
    rw [← ha, ← hb, assemblyPoint_natural, assemblyPoint_natural] at hh
    exact hh
  exact (Assembly.embedding.map_preimage _).symm.trans
    ((congrArg Assembly.embedding.map he).trans (Assembly.embedding.map_preimage _))

theorem separated_iff_globalPointsSeparate :
    DoubleNegationSeparated X ↔ GlobalPointsSeparate X := by
  constructor
  · intro h Y f g he
    have hd : DoubleNegationDense (Subobject.mk (equalizer.ι f g)) := by
      apply (dense_mono_iff _).mpr
      intro a
      refine ⟨equalizer.lift a (he a), ?_⟩
      change equalizer.lift a (he a) ≫ equalizer.ι f g = a
      exact equalizer.lift_ι _ _
    exact h (equalizer.ι f g) hd (equalizer.condition f g)
  · intro h U V m _ hd f g he
    change m ≫ f = m ≫ g at he
    apply h f g
    intro a
    obtain ⟨b, hb⟩ := (dense_mono_iff m).mp hd a
    change (globalOne p ⟶ U) at b
    change b ≫ m = a at hb
    rw [← hb, Category.assoc, Category.assoc, he]

theorem globalPointsSeparate_iff_unit_mono : GlobalPointsSeparate X ↔ Mono (globalUnit X) := by
  constructor
  · intro h
    constructor
    intro Y f g he
    apply h f g
    intro a
    apply (globalUnit_points_bijective X).injective
    change (a ≫ f) ≫ globalUnit X = (a ≫ g) ≫ globalUnit X
    rw [Category.assoc, Category.assoc, he]
  · intro h Y f g he
    apply (cancel_mono (globalUnit X)).mp
    apply hom_ext_toConstant
    intro a
    rw [← Category.assoc, ← Category.assoc, globalUnit_point, globalUnit_point]
    exact he a

theorem separated_iff_unit_mono : DoubleNegationSeparated X ↔ Mono (globalUnit X) :=
  separated_iff_globalPointsSeparate.trans globalPointsSeparate_iff_unit_mono

theorem assembly_separated (P : Assembly.{u, max u v} p) :
    DoubleNegationSeparated (Assembly.quotientObject P) :=
  separated_iff_globalPointsSeparate.mpr (assembly_globalPointsSeparate P)

theorem globalPointsSeparate_of_iso (e : X ≅ Y) (h : GlobalPointsSeparate Y) :
    GlobalPointsSeparate X := by
  intro Z f g he
  apply (cancel_mono e.hom).mp
  apply h
  intro a
  rw [← Category.assoc, ← Category.assoc, he a]

theorem separated_iff_assembly (X : RealizabilityObject.{u, max u v} p) :
    DoubleNegationSeparated X ↔
      ∃ P : Assembly.{u, max u v} p, Nonempty (X ≅ Assembly.quotientObject P) := by
  constructor
  · intro h
    have : Mono (globalUnit X) := separated_iff_unit_mono.mp h
    obtain ⟨P, e, _, _⟩ := exists_assembly_subobject (globalUnit X)
    exact ⟨P, ⟨e.symm⟩⟩
  · rintro ⟨P, ⟨e⟩⟩
    exact separated_iff_globalPointsSeparate.mpr
      (globalPointsSeparate_of_iso e (assembly_globalPointsSeparate P))

theorem separated_iff_subobject_constant (X : RealizabilityObject.{u, max u v} p) :
    DoubleNegationSeparated X ↔
      ∃ (S : Type (max u v)) (m : X ⟶ constantObjects.obj S), Mono m := by
  constructor
  · intro h
    exact ⟨globalSections.obj X, globalUnit X, separated_iff_unit_mono.mp h⟩
  · rintro ⟨S, m, hm⟩
    obtain ⟨P, e, _, _⟩ := exists_assembly_subobject m
    exact (separated_iff_assembly X).mpr ⟨P, ⟨e.symm⟩⟩

end

end EffectiveTopos.RealizabilityObject
