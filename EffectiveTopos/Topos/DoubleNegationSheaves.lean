module

public import EffectiveTopos.Topos.SeparatedObjects

/-!
# Double-negation sheaves are constant objects

A sheaf has unique extension along every double-negation dense monomorphism.
Constant objects satisfy this condition. Conversely, a sheaf's unit into the
constant object on its global sections is a dense monomorphism and an isomorphism.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p}

noncomputable section

def DoubleNegationSheaf (X : RealizabilityObject.{u, max u v} p) : Prop :=
  ∀ ⦃U V : RealizabilityObject.{u, max u v} p⦄ (m : U ⟶ V) [Mono m],
    DoubleNegationDense (Subobject.mk m) → Function.Bijective (fun f : V ⟶ X => m ≫ f)

theorem DoubleNegationSheaf.separated (h : DoubleNegationSheaf X) :
    DoubleNegationSeparated X := by
  intro U V m _ hd
  exact (h m hd).injective

theorem constantObject_sheaf (S : Type (max u v)) :
    DoubleNegationSheaf (constantObjects.obj S : RealizabilityObject.{u, max u v} p) := by
  intro U V m _ hd
  constructor
  · exact assembly_separated (Assembly.constant p S) m hd
  · intro f
    have hb : Function.Bijective (globalSections.map m) :=
      ⟨fun a b h => (cancel_mono m).mp h, (dense_mono_iff m).mp hd⟩
    let e := Equiv.ofBijective (globalSections.map m) hb
    refine ⟨extendGlobal (fun a => constantValue (e.symm a ≫ f)), ?_⟩
    apply hom_ext_toConstant
    intro a
    rw [← Category.assoc, extendGlobal_point]
    change constantValue (e.symm (e a) ≫ f) = _
    rw [e.symm_apply_apply]

theorem sheaf_of_iso (e : X ≅ Y) (h : DoubleNegationSheaf Y) : DoubleNegationSheaf X := by
  intro U V m _ hd
  constructor
  · intro f g he
    change m ≫ f = m ≫ g at he
    apply (cancel_mono e.hom).mp
    apply (h m hd).injective
    change m ≫ (f ≫ e.hom) = m ≫ (g ≫ e.hom)
    rw [← Category.assoc, ← Category.assoc, he]
  · intro f
    obtain ⟨g, hg⟩ := (h m hd).surjective (f ≫ e.hom)
    change m ≫ g = f ≫ e.hom at hg
    refine ⟨g ≫ e.inv, ?_⟩
    change m ≫ (g ≫ e.inv) = f
    rw [← Category.assoc, hg, Category.assoc, e.hom_inv_id, Category.comp_id]

theorem sheaf_unit_isIso (h : DoubleNegationSheaf X) : IsIso (globalUnit X) := by
  have : Mono (globalUnit X) := separated_iff_unit_mono.mp h.separated
  have hd : DoubleNegationDense (Subobject.mk (globalUnit X)) :=
    (dense_mono_iff _).mpr (globalUnit_points_bijective X).surjective
  obtain ⟨r, hr⟩ := (h (globalUnit X) hd).surjective (𝟙 X)
  change globalUnit X ≫ r = 𝟙 X at hr
  have hi : r ≫ globalUnit X = 𝟙 _ := by
    apply (constantObject_sheaf (globalSections.obj X) (globalUnit X) hd).injective
    change globalUnit X ≫ (r ≫ globalUnit X) = globalUnit X ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  exact ⟨⟨r, hr, hi⟩⟩

theorem sheaf_iff_unit_iso : DoubleNegationSheaf X ↔ IsIso (globalUnit X) := by
  refine ⟨sheaf_unit_isIso, fun h => ?_⟩
  exact sheaf_of_iso (asIso (globalUnit X)) (constantObject_sheaf (globalSections.obj X))

theorem sheaf_iff_constant (X : RealizabilityObject.{u, max u v} p) :
    DoubleNegationSheaf X ↔
      ∃ S : Type (max u v), Nonempty (X ≅ constantObjects.obj S) := by
  constructor
  · intro h
    have := sheaf_unit_isIso h
    exact ⟨globalSections.obj X, ⟨asIso (globalUnit X)⟩⟩
  · rintro ⟨S, ⟨e⟩⟩
    exact sheaf_of_iso e (constantObject_sheaf S)

end

end EffectiveTopos.RealizabilityObject
