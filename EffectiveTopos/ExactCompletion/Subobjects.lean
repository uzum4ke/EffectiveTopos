module

public import EffectiveTopos.ExactCompletion.Covers
public import EffectiveTopos.ExactCompletion.RegularEmbedding

/-!
# Embedded assemblies are closed under subobjects

An assembly span presents a subobject; its assembly image is isomorphic to
that subobject. This supplies assembly presentations of all kernel relations
of assembly covers.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

theorem exists_assembly_subobject {X : RealizabilityObject.{u, v} p}
    {Y : Assembly.{u, v} p} (f : X ⟶ Assembly.quotientObject Y) [Mono f] :
    ∃ (Z : Assembly.{u, v} p) (i : Assembly.quotientObject Z ≅ X)
      (m : Z ⟶ Y), i.hom ≫ f = Assembly.quotientMap m := by
  obtain ⟨W, a, b, hab⟩ := exists_assembly_span f.relation f.left f.right
  have : IsRegularEpi a := span_cover a b f hab
  let B : W ⟶ Y := Assembly.embedding.preimage b
  have hB : Assembly.quotientMap B = b := Assembly.embedding.map_preimage b
  let Z := Assembly.image B
  let e := Assembly.quotientMap (Assembly.toImage B)
  let m := Assembly.quotientMap (Assembly.imageι B)
  have : IsRegularEpi e := by
    change IsRegularEpi (Assembly.embedding.map (Assembly.toImage B))
    infer_instance
  have hem : e ≫ m = b := by
    change Assembly.embedding.map (Assembly.toImage B) ≫
      Assembly.embedding.map (Assembly.imageι B) = b
    rw [← Assembly.embedding.map_comp, Assembly.image_fac]
    exact hB
  have haf : a ≫ f = b := span_fac a b f hab
  have hkernel : e.relation.comp e.relation.dagger = a.relation.comp a.relation.dagger := by
    calc
      _ = (e.relation.comp m.relation).comp (e.relation.comp m.relation).dagger := by
        rw [Realizability.Relation.dagger_comp, Realizability.Relation.comp_assoc,
          ← Realizability.Relation.comp_assoc m.relation, kernel_of_mono m, e.dagger_right]
      _ = (a.relation.comp f.relation).comp (a.relation.comp f.relation).dagger := by
        exact congrArg (fun h => h.relation.comp h.relation.dagger) (hem.trans haf.symm)
      _ = _ := by
        rw [Realizability.Relation.dagger_comp, Realizability.Relation.comp_assoc,
          ← Realizability.Relation.comp_assoc f.relation, kernel_of_mono f, a.dagger_right]
  let c := kernelComparisonIso e (full_image_of_regularEpi e)
  let d := (kernelCongruence e).desc a (by
    change (e.relation.comp e.relation.dagger).comp a.relation = a.relation
    rw [hkernel]
    exact kernel_saturated a)
  let k : Assembly.quotientObject Z ⟶ X := c.inv ≫ d
  have hek : e ≫ k = a := by
    have hfactor : e ≫ c.inv = (kernelCongruence e).projection := by
      apply (cancel_mono c.hom).mp
      rw [Category.assoc, c.inv_hom_id, Category.comp_id]
      exact (kernel_factorization e).symm
    rw [show k = c.inv ≫ d from rfl, ← Category.assoc, hfactor]
    exact (kernelCongruence e).projection_desc _ _
  have hkf : k ≫ f = m := (cancel_epi e).mp (by
    rw [← Category.assoc, hek, haf, hem])
  have : Mono k := {
    right_cancellation u v h := by
      apply (cancel_mono m).mp
      exact (Category.assoc u k f).symm.trans
        ((congrArg (fun v => v ≫ f) h).trans (Category.assoc v k f))
        |> fun he => by simpa only [hkf] using he }
  have hkimage : k.relation.dagger.comp k.relation = X.equality := by
    have hefull := full_image_of_regularEpi e
    have hafull := full_image_of_regularEpi a
    rw [← congrArg Hom.relation hek] at hafull
    change (e.relation.comp k.relation).dagger.comp (e.relation.comp k.relation) =
      X.equality at hafull
    simp only [Realizability.Relation.dagger_comp, Realizability.Relation.comp_assoc,
      ← Realizability.Relation.comp_assoc e.relation.dagger, hefull] at hafull
    change k.relation.dagger.comp
      ((Assembly.quotientObject Z).equality.comp k.relation) = X.equality at hafull
    rwa [k.left] at hafull
  have : IsRegularEpi k := regularEpi_of_full_image k hkimage
  have : IsIso k := isIso_of_regularEpi_of_mono k (IsRegularEpi.getStruct k)
  exact ⟨Z, asIso k, Assembly.imageι B, hkf⟩

end

end EffectiveTopos.RealizabilityObject
