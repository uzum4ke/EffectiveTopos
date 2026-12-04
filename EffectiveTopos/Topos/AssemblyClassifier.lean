module

public import EffectiveTopos.Topos.TruthSeparation

/-!
# Classification of subobjects of embedded assemblies
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {U P : Assembly.{u, max u v} p}

def fiberTruth (m : U ⟶ P) (x : P) : ULift.{v} (Set A) :=
  ULift.up {a | ∃ u, U.realizes a u ∧ m u = x}

noncomputable def membershipOfMono (m : U ⟶ P) : U ⟶ membershipAssembly (fiberTruth m) where
  toFun u := ⟨m u, by obtain ⟨a, ha⟩ := U.inhabited u; exact ⟨a, u, ha, rfl⟩⟩
  tracked := by
    obtain ⟨r, hr⟩ := m.tracked
    refine ⟨p.fanout r p.identity, fun a u ha => ?_⟩
    obtain ⟨b, hb, hbP⟩ := hr a u ha
    exact ⟨p.pair b a, by rw [p.app_fanout]; exact Part.mem_bind hb (by simp),
      b, a, rfl, hbP, u, ha, rfl⟩

theorem membershipOfMono_fac (m : U ⟶ P) :
    membershipOfMono m ≫ membershipInclusion (fiberTruth m) = m := Assembly.Hom.ext fun _ => rfl

instance (m : U ⟶ P) [Mono m] : Mono (membershipOfMono m) :=
  Assembly.mono_of_injective _ (fun _x _y h => (Assembly.mono_iff_injective m).mp
    inferInstance (congrArg Subtype.val h))

theorem membershipOfMono_cover (m : U ⟶ P) : Assembly.Cover (membershipOfMono m) := by
  refine ⟨p.second, ?_⟩
  rintro _ x ⟨a, b, rfl, _, u, hu, hux⟩
  exact ⟨u, b, Subtype.ext hux, by simp, hu⟩

instance (m : U ⟶ P) : IsRegularEpi (membershipOfMono m) :=
  Assembly.isRegularEpi_of_cover _ (membershipOfMono_cover m)

theorem classified_fiberTruth (m : U ⟶ P) [Mono m] :
    classifiedSubobject (truthFunction (fiberTruth m)) = Subobject.mk (Assembly.quotientMap m) := by
  rw [classifiedSubobject_truthFunction]
  have : IsIso (membershipOfMono m) :=
    isIso_of_regularEpi_of_mono _ (IsRegularEpi.getStruct (membershipOfMono m))
  exact (Subobject.mk_eq_mk_of_comm (Assembly.quotientMap m)
    (Assembly.quotientMap (membershipInclusion (fiberTruth m)))
    (Assembly.embedding.mapIso (asIso (membershipOfMono m)))
    (map_fac Assembly.embedding _ _ _ (membershipOfMono_fac m))).symm

theorem classifiedSubobject_surjective_assembly (P : Assembly.{u, max u v} p)
    (S : Subobject (Assembly.quotientObject P)) :
    ∃ f : Assembly.quotientObject P ⟶ truthValues.{u, v} p, classifiedSubobject f = S := by
  obtain ⟨U, e, m, hm⟩ := exists_assembly_subobject S.arrow
  change e.hom ≫ S.arrow = Assembly.embedding.map m at hm
  have : Mono (Assembly.embedding.map m) := by rw [← hm]; infer_instance
  have : Mono m := {
    right_cancellation a b h := by
      apply Assembly.embedding.map_injective
      apply (cancel_mono (Assembly.embedding.map m)).mp
      exact (Assembly.embedding.map_comp a m).symm.trans
        ((congrArg Assembly.embedding.map h).trans (Assembly.embedding.map_comp b m)) }
  refine ⟨truthFunction (fiberTruth m), (classified_fiberTruth m).trans ?_⟩
  exact Subobject.mk_eq_of_comm _ e hm

end EffectiveTopos.RealizabilityObject
