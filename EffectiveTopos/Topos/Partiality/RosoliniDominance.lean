module

public import EffectiveTopos.Topos.Partiality.Recognizers

/-!
# The Rosolini dominance

Compose recognizers by passing the first domain witness to the second. Pullback
and regular-cover descent transport the result to arbitrary quotient objects.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

/-- Semidecidability of an embedded mono means a recognizer actually returns
a realizer of its (unique) preimage. -/
theorem assembly_domain_iff {U X : NativeAssembly.{v}} (m : U ⟶ X) [Mono m] :
    Semidecidable (Subobject.mk (Assembly.quotientMap m)) ↔
      ∃ r, Recognizes r (fun b x => ∃ u, U.realizes b u ∧ m u = x) := by
  rw [← classified_fiberTruth m]
  exact semidecidable_iff_recognizes _

theorem assembly_domain_comp {U V X : NativeAssembly.{v}}
    (m : U ⟶ V) (n : V ⟶ X) [Mono m] [Mono n]
    (hm : Semidecidable (Subobject.mk (Assembly.quotientMap m)))
    (hn : Semidecidable (Subobject.mk (Assembly.quotientMap n))) :
    Semidecidable (Subobject.mk (Assembly.quotientMap (m ≫ n))) := by
  obtain ⟨r, hr⟩ := (assembly_domain_iff m).mp hm
  obtain ⟨s, hs⟩ := (assembly_domain_iff n).mp hn
  apply (assembly_domain_iff _).mpr
  refine ⟨(PCA).compose r s, fun a x ha => ?_⟩
  rw [(PCA).app_compose]
  obtain ⟨outer, sound⟩ := hs a x ha
  constructor
  · rintro ⟨b, u, hu, rfl⟩
    obtain ⟨v, hv⟩ := V.inhabited (m u)
    obtain ⟨c, hc⟩ := Part.dom_iff_mem.mp (outer ⟨v, m u, hv, rfl⟩)
    obtain ⟨y, hy, he⟩ := sound c hc
    have ey : y = m u := (Assembly.mono_iff_injective n).mp inferInstance he
    obtain ⟨d, hd⟩ := Part.dom_iff_mem.mp ((hr c y hy).1 ⟨b, u, hu, ey.symm⟩)
    exact Part.dom_iff_mem.mpr ⟨d, Part.mem_bind hc hd⟩
  · intro b hb
    obtain ⟨c, hc, hd⟩ := Part.mem_bind_iff.mp hb
    obtain ⟨y, hy, he⟩ := sound c hc
    obtain ⟨u, hu, hm⟩ := (hr c y hy).2 b hd
    exact ⟨u, hu, (congrArg n hm).trans he⟩

/-- Present the base change of an arbitrary mono to an assembly by an assembly mono. -/
theorem exists_assembly_baseChange {V X : NativeExactCompletion.{v}} (m : V ⟶ X) [Mono m]
    {A : NativeAssembly.{v}} (q : Assembly.quotientObject A ⟶ X) :
    ∃ (B : NativeAssembly.{v}) (b : B ⟶ A) (_ : Mono b) (k : Assembly.quotientObject B ⟶ V),
      IsPullback k (Assembly.quotientMap b) m q := by
  obtain ⟨B, i, b, hb⟩ := exists_assembly_subobject (pullback.snd m q)
  have hm : Mono (Assembly.quotientMap b) := by rw [← hb]; infer_instance
  refine ⟨B, b, Assembly.embedding.mono_of_mono_map hm, i.hom ≫ pullback.fst _ _, ?_⟩
  apply IsPullback.of_iso_pullback _ i rfl hb
  exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hb]⟩

theorem semidecidable_comp {U V X : NativeExactCompletion.{v}} (m : U ⟶ V) (n : V ⟶ X)
    [Mono m] [Mono n] (hm : Semidecidable (Subobject.mk m)) (hn : Semidecidable (Subobject.mk n)) :
    Semidecidable (Subobject.mk (m ≫ n)) := by
  let C := assemblyPresentation X
  obtain ⟨B, b, hb, k, outer⟩ := exists_assembly_baseChange n C.quotient
  obtain ⟨A, a, ha, l, inner⟩ := exists_assembly_baseChange m k
  have localDomain {D Y Z W : NativeExactCompletion.{v}} {i : D ⟶ Y} {j : Z ⟶ W}
      [Mono i] [Mono j] {f : Z ⟶ D} {g : W ⟶ Y} (sq : IsPullback f j i g)
      (h : Semidecidable (Subobject.mk i)) : Semidecidable (Subobject.mk j) := by
    rw [← Subobject.pullback_obj_mk sq]
    exact semidecidable_substitute g h
  apply semidecidable_of_cover C.quotient
  change Semidecidable ((Subobject.pullback C.quotient).obj (Subobject.mk (m ≫ n)))
  rw [Subobject.pullback_obj_mk (inner.paste_vert outer)]
  change Semidecidable (Subobject.mk (Assembly.embedding.map a ≫ Assembly.embedding.map b))
  have he := Subobject.mk_eq_mk_of_comm (Assembly.embedding.map (a ≫ b))
    (Assembly.embedding.map a ≫ Assembly.embedding.map b) (Iso.refl _) (by simp)
  rw [← he]
  exact assembly_domain_comp a b (localDomain inner hm) (localDomain outer hn)

theorem rosoliniDominance : IsDominance truthRepresentation semidecidableTruth.{v} where
  total := semidecidable_top
  comp := semidecidable_comp

end
end EffectiveTopos.Partiality
