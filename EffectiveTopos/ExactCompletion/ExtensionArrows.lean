module

public import EffectiveTopos.ExactCompletion.FunctorQuotients

/-!
# Interpreting arrows from assemblies by quotient descent
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

namespace AssemblyPullback

variable {X : RealizabilityObject.{u, v} p} {B C U : Assembly.{u, v} p}
variable {f : Assembly.quotientObject B ⟶ X} {g : Assembly.quotientObject C ⟶ X}

noncomputable def lift (V : AssemblyPullback f g) (a : U ⟶ B) (b : U ⟶ C)
    (h : Assembly.quotientMap a ≫ f = Assembly.quotientMap b ≫ g) : U ⟶ V.source :=
  Assembly.embedding.preimage (V.isPullback.lift
    (Assembly.quotientMap a) (Assembly.quotientMap b) h)

theorem lift_left (V : AssemblyPullback f g) (a : U ⟶ B) (b : U ⟶ C)
    (h : Assembly.quotientMap a ≫ f = Assembly.quotientMap b ≫ g) :
    V.lift a b h ≫ V.left = a := by
  apply Assembly.embedding.map_injective
  rw [Assembly.embedding.map_comp, lift, Assembly.embedding.map_preimage]
  exact V.isPullback.lift_fst _ _ _

theorem lift_right (V : AssemblyPullback f g) (a : U ⟶ B) (b : U ⟶ C)
    (h : Assembly.quotientMap a ≫ f = Assembly.quotientMap b ≫ g) :
    V.lift a b h ≫ V.right = b := by
  apply Assembly.embedding.map_injective
  rw [Assembly.embedding.map_comp, lift, Assembly.embedding.map_preimage]
  exact V.isPullback.lift_snd _ _ _

theorem kernel_condition (V : AssemblyPullback f g) :
    Assembly.quotientMap (Assembly.fiberFst V.left V.left ≫ V.right) ≫ g =
      Assembly.quotientMap (Assembly.fiberSnd V.left V.left ≫ V.right) ≫ g := by
  have h := congrArg (fun k => Assembly.embedding.map k ≫ f)
    (Assembly.fiber_condition V.left V.left)
  have hw : Assembly.embedding.map V.left ≫ f = Assembly.embedding.map V.right ≫ g :=
    V.isPullback.w
  change Assembly.embedding.map (Assembly.fiberFst V.left V.left ≫ V.right) ≫ g =
    Assembly.embedding.map (Assembly.fiberSnd V.left V.left ≫ V.right) ≫ g
  simpa only [Assembly.embedding.map_comp, Category.assoc, hw] using h

end AssemblyPullback

variable {D : Type w} [Category.{w'} D] [ExactCategory D]
variable (F : Assembly.{u, v} p ⥤ D) [IsRegularFunctor F]

noncomputable section

def extensionArrow {X : RealizabilityObject.{u, v} p} {B : Assembly.{u, v} p}
    (m : Assembly.quotientObject B ⟶ X) : F.obj B ⟶ extensionObj F X :=
  let P := assemblyPresentation X
  let V := assemblyPullback m P.quotient
  (IsKernelPair.toCoequalizer' ((Assembly.fiberIsPullback V.left V.left).map F)).desc
    (Cofork.ofπ (F.map V.right ≫ extensionπ F X) (by
      simpa only [← F.map_comp_assoc] using
        presentation_balanced F _ _ V.kernel_condition))

theorem extensionArrow_fac {X : RealizabilityObject.{u, v} p} {B : Assembly.{u, v} p}
    (m : Assembly.quotientObject B ⟶ X) :
    F.map (assemblyPullback m (assemblyPresentation X).quotient).left ≫ extensionArrow F m =
      F.map (assemblyPullback m (assemblyPresentation X).quotient).right ≫ extensionπ F X :=
  Cofork.IsColimit.π_desc
    (IsKernelPair.toCoequalizer'
      ((Assembly.fiberIsPullback (assemblyPullback m (assemblyPresentation X).quotient).left
        (assemblyPullback m (assemblyPresentation X).quotient).left).map F))

theorem extensionArrow_fac_any {X : RealizabilityObject.{u, v} p}
    {B U : Assembly.{u, v} p} (m : Assembly.quotientObject B ⟶ X)
    (a : U ⟶ B) (b : U ⟶ (assemblyPresentation X).base)
    (h : Assembly.quotientMap a ≫ m =
      Assembly.quotientMap b ≫ (assemblyPresentation X).quotient) :
    F.map a ≫ extensionArrow F m = F.map b ≫ extensionπ F X := by
  let V := assemblyPullback m (assemblyPresentation X).quotient
  let k := V.lift a b h
  calc
    _ = F.map k ≫ F.map V.left ≫ extensionArrow F m := by
      rw [← F.map_comp_assoc, V.lift_left]
    _ = F.map k ≫ F.map V.right ≫ extensionπ F X := by rw [extensionArrow_fac]
    _ = _ := by rw [← F.map_comp_assoc, V.lift_right]

theorem extensionArrow_naturality {X : RealizabilityObject.{u, v} p}
    {B U : Assembly.{u, v} p} (a : U ⟶ B) (m : Assembly.quotientObject B ⟶ X) :
    F.map a ≫ extensionArrow F m = extensionArrow F (Assembly.quotientMap a ≫ m) := by
  let V := assemblyPullback (Assembly.quotientMap a ≫ m) (assemblyPresentation X).quotient
  apply (cancel_epi (F.map V.left)).mp
  calc
    _ = F.map (V.left ≫ a) ≫ extensionArrow F m := by rw [← F.map_comp_assoc]
    _ = F.map V.right ≫ extensionπ F X := extensionArrow_fac_any F m _ _ (by
      change Assembly.embedding.map (V.left ≫ a) ≫ m = _
      rw [Assembly.embedding.map_comp, Category.assoc]
      exact V.isPullback.w)
    _ = _ := (extensionArrow_fac F _).symm

theorem extensionArrow_quotient (X : RealizabilityObject.{u, v} p) :
    extensionArrow F (assemblyPresentation X).quotient = extensionπ F X := by
  simpa only [F.map_id, Category.id_comp] using
    extensionArrow_fac_any F (assemblyPresentation X).quotient (𝟙 _) (𝟙 _)
      (by rfl)

end

end EffectiveTopos.RealizabilityObject
