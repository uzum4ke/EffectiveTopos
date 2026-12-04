module

public import EffectiveTopos.Topos.Partiality.Lifting

/-!
# Definedness, totality, and nowhere-defined maps

The generic domain is the unit itself. In particular the lift of the terminal
object is the object of admissible truth values.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Partiality

open Computability CategoryTheory CategoryTheory.Limits RealizabilityObject
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

noncomputable section

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {S : Subobject (truthValues.{u, v} p)} (dom : IsDominance truthRepresentation S)
variable {U W X Y : RealizabilityObject.{u, max u v} p}

@[simp] theorem unrestricted_locus (Y : RealizabilityObject.{u, max u v} p) :
    liftLocus ⊤ Y = singletonLocus (memberBase Y) := by
  rw [liftLocus, Subobject.pullback_top, inf_top_eq]

/-- Forget admissibility without changing the partial graph. -/
def toUnrestricted (Y : RealizabilityObject.{u, max u v} p) : Lift S Y ⟶ Lift ⊤ Y :=
  Subobject.ofLE _ _ (by rw [unrestricted_locus]; exact inf_le_left)

instance (Y : RealizabilityObject.{u, max u v} p) : Mono (toUnrestricted (S := S) Y) :=
  inferInstanceAs (Mono (Subobject.ofLE _ _ _))

theorem toUnrestricted_family (f : X ⟶ Lift S Y) :
    Lift.family (f ≫ toUnrestricted Y) = Lift.family f := by
  simp only [Lift.family, toUnrestricted, Category.assoc, Subobject.ofLE_arrow]

def liftExtent (Y : RealizabilityObject.{u, max u v} p) :
    Lift S Y ⟶ (S : RealizabilityObject.{u, max u v} p) := (unit_domain dom Y).choose

theorem liftExtent_classifies (Y : RealizabilityObject.{u, max u v} p) :
    classifiedSubobject (liftExtent dom Y ≫ S.arrow) = Subobject.mk (liftUnit dom Y) :=
  (unit_domain dom Y).choose_spec

theorem Names.extent {g : X ⟶ Lift S Y} {m : U ⟶ X} [Mono m] {f : U ⟶ Y} (h : Names g m f) :
    classifiedSubobject (g ≫ liftExtent dom Y ≫ S.arrow) = Subobject.mk m := by
  rw [classifiedSubobject_comp, liftExtent_classifies, Subobject.pullback_obj_mk (h.isPullback dom)]

theorem total_iff {g : X ⟶ Lift S Y} :
    (∃ f, g = f ≫ liftUnit dom Y) ↔ classifiedSubobject (g ≫ liftExtent dom Y ≫ S.arrow) = ⊤ := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ((liftUnit_names dom f).extent dom).trans (Subobject.top_eq_id _).symm
  · intro hg
    obtain ⟨D, m, hm, v, _, h⟩ := exists_named_span g
    have : IsIso m := (Subobject.isIso_iff_mk_eq_top _).mpr ((h.extent dom).symm.trans hg)
    exact ⟨inv m ≫ v, by rw [Category.assoc, (h.isPullback dom).w, IsIso.inv_hom_id_assoc]⟩

theorem liftExtent_one_mono : Mono (liftExtent dom (⊤_ (RealizabilityObject.{u, max u v} p))) := by
  refine ⟨fun {X} f g he => ?_⟩
  obtain ⟨U, m, hm, v, _, hf⟩ := exists_named_span f
  obtain ⟨V, n, hn, w, _, hg⟩ := exists_named_span g
  have e : Subobject.mk m = Subobject.mk n := by
    rw [← hf.extent dom, ← hg.extent dom, ← Category.assoc, he, Category.assoc]
  let i := Subobject.isoOfMkEqMk _ _ e
  apply hf.unique
  rw [Names, hg]
  apply Subobject.mk_eq_mk_of_comm _ _ i.symm
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    exact Limits.terminalIsTerminal.hom_ext _ _
  · simp only [Category.assoc, lift_snd]
    exact Subobject.ofMkLEMk_comp e.ge

def liftOneIso :
    Lift S (⊤_ (RealizabilityObject.{u, max u v} p)) ≅
      (S : RealizabilityObject.{u, max u v} p) := by
  let D := classifiedSubobject S.arrow
  have hD : Admissible truthRepresentation S (Subobject.mk D.arrow) :=
    ⟨𝟙 _, by rw [Category.id_comp, Subobject.mk_arrow]; rfl⟩
  let k := classifySpan D.arrow (terminal.from _) hD
  have h := (classifySpan_names D.arrow (terminal.from _) hD).extent dom
  have hk : k ≫ liftExtent dom (⊤_ _) = 𝟙 _ := by
    apply (cancel_mono S.arrow).mp
    rw [Category.assoc, Category.id_comp]
    apply classifiedSubobject_injective
    exact h.trans (Subobject.mk_arrow _)
  have := liftExtent_one_mono dom
  exact ⟨_, k, (cancel_mono (liftExtent dom (⊤_ _))).mp
    (by rw [Category.assoc, hk, Category.comp_id, Category.id_comp]), hk⟩

/-- The empty graph is a partial singleton with empty support. -/
def nowhere (hbot : ∀ X : RealizabilityObject.{u, max u v} p,
      Admissible truthRepresentation S (⊥ : Subobject X))
    (X Y : RealizabilityObject.{u, max u v} p) : X ⟶ Lift S Y := by
  let R : Subobject (Y ⊗ X) := ⊥
  have hm : Mono (R.arrow ≫ snd _ _) := by
    refine ⟨fun {W} a b _ => ?_⟩
    have h : (⊤ : Subobject W) ≤ ⊥ := by
      have H := (factors_iff_top R (a ≫ R.arrow)).mp (Subobject.factors_comp_arrow a)
      simpa only [show (Subobject.pullback (a ≫ R.arrow)).obj R = ⊥ from substitute_bot _] using H
    have fac := (factors_iff_top (equalizerSubobject a b) (𝟙 W)).mpr
      (h.trans bot_le)
    simpa only [Category.id_comp] using (equalizerSubobject_factors_iff ..).mp fac
  have hs : imageSubobject (R.arrow ≫ snd _ _) = ⊥ := by
    rw [← Subobject.exists_eq_imageSubobject]
    exact (exists_pullback_adj _).l_bot
  apply (liftLocus S Y).factorThru (powerClassify R)
  rw [liftLocus_factors]
  let good (D : Subobject (Y ⊗ X)) := Mono (D.arrow ≫ snd _ _) ∧
    Admissible truthRepresentation S (imageSubobject (D.arrow ≫ snd _ _))
  change good (powerFamily (powerClassify R))
  rw [powerFamily_classify]
  exact ⟨hm, hs.symm ▸ hbot X⟩

theorem nowhere_empty_graph (hbot : ∀ X : RealizabilityObject.{u, max u v} p,
      Admissible truthRepresentation S (⊥ : Subobject X))
    (X Y : RealizabilityObject.{u, max u v} p) : Lift.family (nowhere hbot X Y) = ⊥ := by
  simp only [Lift.family, nowhere, Subobject.factorThru_arrow, powerFamily_classify]

end
end EffectiveTopos.Partiality
