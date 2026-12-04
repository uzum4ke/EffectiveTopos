module

public import EffectiveTopos.Realizability.DoubleNegation
public import EffectiveTopos.Topos.ConstantObjects
public import EffectiveTopos.Topos.Logic

/-!
# Double-negation density and global points

A monomorphism is double-negation dense exactly when every global point of
its target lifts. The proof first computes double negation in assembly
contexts, then descends the result along regular assembly covers.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p}

noncomputable section

def DoubleNegationDense (S : Subobject X) : Prop := ⊤ ≤ Sᶜᶜ

theorem globalSections_mk_surjective (m : X ⟶ Y) [Mono m] :
    Function.Surjective (globalSections.map (Subobject.mk m).arrow) ↔
      Function.Surjective (globalSections.map m) := by
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h a
    exact ⟨b ≫ (Subobject.underlyingIso m).hom, by
      change (b ≫ _) ≫ m = a
      rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
      exact hb⟩
  · intro h a
    obtain ⟨b, hb⟩ := h a
    exact ⟨b ≫ (Subobject.underlyingIso m).inv, by
      change (b ≫ _) ≫ (Subobject.mk m).arrow = a
      rw [Category.assoc, Subobject.underlyingIso_arrow]
      exact hb⟩

theorem globalSections_assembly_surjective {U V : Assembly.{u, max u v} p} (m : U ⟶ V) :
    Function.Surjective (globalSections.map (Assembly.quotientMap m)) ↔
      Function.Surjective m := by
  constructor
  · intro h x
    obtain ⟨b, hb⟩ := h (assemblyPoint V x)
    obtain ⟨y, rfl⟩ := assemblyPoint_surjective U b
    refine ⟨y, assemblyPoint_injective V ?_⟩
    exact (assemblyPoint_natural m y).symm.trans hb
  · intro h b
    obtain ⟨x, rfl⟩ := assemblyPoint_surjective V b
    obtain ⟨y, rfl⟩ := h x
    exact ⟨assemblyPoint U y, assemblyPoint_natural m y⟩

theorem assembly_dense_iff (U : Assembly.{u, max u v} p)
    (S : Subobject (Assembly.quotientObject U)) :
    DoubleNegationDense S ↔ Function.Surjective (globalSections.map S.arrow) := by
  obtain ⟨Q, rfl⟩ := contextDenote_surjective U S
  rcases Q with ⟨Q, hQ⟩
  induction Q using Quotient.inductionOn with | _ P => ?_
  let R : AssemblyPredicates U := ⟨LogicalPredicates.mk P, hQ⟩
  have hd : DoubleNegationDense (contextDenote R) ↔ ∀ x, ∃ b, P b x := by
    change ⊤ ≤ (contextDenote R)ᶜᶜ ↔ _
    rw [← contextDenote_compl, ← contextDenote_compl, ← contextDenote_top,
      contextDenote_le_iff]
    exact context_doubleNegation_valid_iff U P hQ
  have hs : contextDenote R =
      Subobject.mk (Assembly.quotientMap (membershipInclusion (predicateTruth P))) :=
    classifiedSubobject_truthFunction _
  change DoubleNegationDense (contextDenote R) ↔
    Function.Surjective (globalSections.map (contextDenote R).arrow)
  rw [hd]
  erw [hs, globalSections_mk_surjective, globalSections_assembly_surjective]
  constructor
  · intro h x
    exact ⟨⟨x, h x⟩, rfl⟩
  · intro h x
    obtain ⟨y, hy⟩ := h x
    exact hy ▸ y.property

theorem dense_iff_globalSections_surjective (S : Subobject X) :
    DoubleNegationDense S ↔ Function.Surjective (globalSections.map S.arrow) := by
  let C := assemblyPresentation X
  let T := (Subobject.pullback C.quotient).obj S
  have hd : DoubleNegationDense S ↔ DoubleNegationDense T := by
    change ⊤ ≤ Sᶜᶜ ↔ ⊤ ≤ Tᶜᶜ
    rw [entailment_on_cover C.quotient]
    simp only [substitute_top, substitute_compl]
    rfl
  rw [hd, assembly_dense_iff C.base T]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := globalSections_surjective C.quotient a
    obtain ⟨c, hc⟩ := h b
    refine ⟨c ≫ Subobject.pullbackπ C.quotient S, ?_⟩
    change (c ≫ _) ≫ S.arrow = a
    rw [Category.assoc, (Subobject.isPullback C.quotient S).w,
      ← Category.assoc, show c ≫ T.arrow = b from hc]
    exact hb
  · intro h b
    obtain ⟨a, ha⟩ := h (b ≫ C.quotient)
    exact ⟨(Subobject.isPullback C.quotient S).lift a b ha, by
      exact (Subobject.isPullback C.quotient S).lift_snd _ _ _⟩

theorem dense_mono_iff (m : X ⟶ Y) [Mono m] :
    DoubleNegationDense (Subobject.mk m) ↔ Function.Surjective (globalSections.map m) := by
  rw [dense_iff_globalSections_surjective, globalSections_mk_surjective]

end

end EffectiveTopos.RealizabilityObject
