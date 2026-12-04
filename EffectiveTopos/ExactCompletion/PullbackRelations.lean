module

public import EffectiveTopos.ExactCompletion.CongruenceRegular
public import EffectiveTopos.ExactCompletion.Limits

/-!
# Relational calculus of categorical pullbacks

The pullback equation is proved from assembly spans and the categorical
universal property. It applies to any chosen pullback square.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z W : RealizabilityObject.{u, v} p}

theorem pullback_relation_le (a : W ⟶ X) (b : W ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : a ≫ f = b ≫ g) :
    a.relation.dagger.comp b.relation ≤ f.relation.comp g.relation.dagger := by
  have he : a.relation.comp f.relation = b.relation.comp g.relation :=
    congrArg Hom.relation h
  calc
    _ = a.relation.dagger.comp (b.relation.comp Y.equality) := by rw [b.right]
    _ ≤ a.relation.dagger.comp
        (b.relation.comp (g.relation.comp g.relation.dagger)) :=
      Realizability.Relation.comp_mono le_rfl
        (Realizability.Relation.comp_mono le_rfl g.total)
    _ = (a.relation.dagger.comp a.relation).comp
        (f.relation.comp g.relation.dagger) := by
      rw [← Realizability.Relation.comp_assoc b.relation, ← he]
      simp only [Realizability.Relation.comp_assoc]
    _ ≤ X.equality.comp (f.relation.comp g.relation.dagger) :=
      Realizability.Relation.comp_mono a.single le_rfl
    _ = _ := by rw [← Realizability.Relation.comp_assoc, f.left]

theorem isPullback_relation {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    a.relation.dagger.comp b.relation = f.relation.comp g.relation.dagger := by
  apply le_antisymm (pullback_relation_le a b f g h.w)
  obtain ⟨V, c, d, hcd⟩ := exists_assembly_span (f.relation.comp g.relation.dagger)
    (by rw [← Realizability.Relation.comp_assoc, f.left])
    (by rw [Realizability.Relation.comp_assoc, g.dagger_left])
  have hdc : d.relation.dagger.comp c.relation = g.relation.comp f.relation.dagger := by
    simpa only [Realizability.Relation.dagger_comp, Realizability.Relation.dagger_dagger]
      using congrArg Realizability.Relation.dagger hcd
  have hw : c ≫ f = d ≫ g := by
    apply Hom.eq_of_le
    change c.relation.comp f.relation ≤ d.relation.comp g.relation
    calc
      _ = (V.quotientObject.equality.comp c.relation).comp f.relation := by rw [c.left]
      _ ≤ ((d.relation.comp d.relation.dagger).comp c.relation).comp f.relation :=
        Realizability.Relation.comp_mono
          (Realizability.Relation.comp_mono d.total le_rfl) le_rfl
      _ = d.relation.comp (g.relation.comp (f.relation.dagger.comp f.relation)) := by
        rw [Realizability.Relation.comp_assoc d.relation, hdc]
        simp only [Realizability.Relation.comp_assoc]
      _ ≤ d.relation.comp (g.relation.comp Z.equality) :=
        Realizability.Relation.comp_mono le_rfl
          (Realizability.Relation.comp_mono le_rfl f.single)
      _ = _ := by rw [g.right]
  let l := h.lift c d hw
  have ha : l.relation.comp a.relation = c.relation :=
    congrArg Hom.relation (h.lift_fst c d hw)
  have hb : l.relation.comp b.relation = d.relation :=
    congrArg Hom.relation (h.lift_snd c d hw)
  calc
    _ = c.relation.dagger.comp d.relation := hcd.symm
    _ = a.relation.dagger.comp ((l.relation.dagger.comp l.relation).comp b.relation) := by
      rw [← ha, ← hb, Realizability.Relation.dagger_comp]
      simp only [Realizability.Relation.comp_assoc]
    _ ≤ a.relation.dagger.comp (W.equality.comp b.relation) :=
      Realizability.Relation.comp_mono le_rfl
        (Realizability.Relation.comp_mono l.single le_rfl)
    _ = _ := by rw [b.left]

theorem isPullback_joint_kernel {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    a.relation.comp a.relation.dagger ⊓ b.relation.comp b.relation.dagger = W.equality := by
  have : Mono (pairLift a b) := {
    right_cancellation c d he := by
      apply h.hom_ext
      · simpa only [Category.assoc, pairLift_fst] using
          congrArg (fun k => k ≫ productFst X Y) he
      · simpa only [Category.assoc, pairLift_snd] using
          congrArg (fun k => k ≫ productSnd X Y) he }
  exact (Realizability.Relation.fork_kernel a.relation b.relation).symm.trans
    (kernel_of_mono (pairLift a b))

end EffectiveTopos.RealizabilityObject
