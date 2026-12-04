module

public import EffectiveTopos.Topos.DoubleNegationSheaves
public import EffectiveTopos.Topos.NaturalNumbers

/-!
# A separated object that is not a double-negation sheaf

The numerical assembly embeds densely in the constant object on its carrier.
A sheaf extension of its identity would recover every natural number from one
fixed input realizer. Determinism makes this impossible already at zero and one.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

def toConstant (X : Assembly.{u, v} p) : X ⟶ constant p X where
  toFun := id
  tracked := ⟨p.identity, fun a _ _ => ⟨a, by simp, trivial⟩⟩

instance (X : Assembly.{u, v} p) : Mono (toConstant X) :=
  mono_of_injective _ (fun _ _ h => h)

end EffectiveTopos.Assembly

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

noncomputable section

theorem assembly_toConstant_dense {A : Type u} {p : PartialCombinatoryAlgebra A}
    (X : Assembly.{u, max u v} p) :
    DoubleNegationDense (Subobject.mk (Assembly.quotientMap (Assembly.toConstant X))) :=
  (dense_mono_iff _).mpr ((globalSections_assembly_surjective _).mpr (fun x => ⟨x, rfl⟩))

theorem naturalNumbers_not_sheaf : ¬ DoubleNegationSheaf naturalNumbers.{v} := by
  intro h
  let N := Assembly.naturalNumbers.{v}
  let m := Assembly.quotientMap (Assembly.toConstant N)
  have hd : DoubleNegationDense (Subobject.mk m) := assembly_toConstant_dense N
  obtain ⟨f, hf⟩ := (h m hd).surjective (𝟙 naturalNumbers.{v})
  let g : Assembly.constant TuringMachine.nativeAlgebra N ⟶ N := Assembly.embedding.preimage f
  have hg : Assembly.toConstant N ≫ g = 𝟙 N := by
    apply Assembly.embedding.map_injective
    have he : Assembly.embedding.map g = f := Assembly.embedding.map_preimage _
    exact (Assembly.embedding.map_comp _ _).trans
      ((congrArg (fun k => m ≫ k) he).trans (hf.trans (Assembly.embedding.map_id N).symm))
  have hv (n : ℕ) : g.toFun (ULift.up n) = ULift.up n :=
    congrArg (fun k => k.toFun (ULift.up n)) hg
  obtain ⟨r, hr⟩ := g.tracked
  obtain ⟨b, hb, hbn⟩ := hr 0 (ULift.up 0) trivial
  obtain ⟨c, hc, hcn⟩ := hr 0 (ULift.up 1) trivial
  change b = (g.toFun (ULift.up 0)).down at hbn
  change c = (g.toFun (ULift.up 1)).down at hcn
  have h0 : b = 0 := hbn.trans (congrArg ULift.down (hv 0))
  have h1 : c = 1 := hcn.trans (congrArg ULift.down (hv 1))
  have he := Part.mem_unique hb hc
  omega

theorem naturalNumbers_separated_not_sheaf :
    DoubleNegationSeparated naturalNumbers.{v} ∧ ¬ DoubleNegationSheaf naturalNumbers.{v} :=
  ⟨assembly_separated Assembly.naturalNumbers, naturalNumbers_not_sheaf⟩

def numericalToConstant : naturalNumbers.{v} ⟶
    constantObjects.obj Assembly.naturalNumbers.{v} :=
  Assembly.quotientMap (Assembly.toConstant Assembly.naturalNumbers)

instance : Mono numericalToConstant.{v} := by
  dsimp [numericalToConstant]
  infer_instance

theorem numericalToConstant_points_bijective :
    Function.Bijective (globalSections.map numericalToConstant.{v}) :=
  ⟨fun _ _ h => (cancel_mono numericalToConstant).mp h,
    (dense_mono_iff _).mp (assembly_toConstant_dense _)⟩

theorem numericalToConstant_not_isIso : ¬ IsIso numericalToConstant.{v} := by
  intro h
  exact naturalNumbers_not_sheaf
    (sheaf_of_iso (asIso numericalToConstant) (constantObject_sheaf _))

end

end EffectiveTopos.RealizabilityObject
