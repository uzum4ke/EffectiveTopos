module

public import EffectiveTopos.Topos.ConstantObjects

/-!
# Maps to constant objects

Every function on global sections extends uniquely to a morphism to a constant
object. The construction descends a tracked map from an assembly presentation.
Thus the adjunction applies to all quotient objects, not only assemblies.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y : RealizabilityObject.{u, max u v} p} {S : Type (max u v)}

noncomputable section

theorem hom_ext_toConstant (f g : X ⟶ constantObjects.obj S)
    (h : ∀ a : globalOne p ⟶ X, constantValue (a ≫ f) = constantValue (a ≫ g)) : f = g := by
  let C := assemblyPresentation X
  apply (cancel_epi C.quotient).mp
  let a : C.base ⟶ Assembly.constant p S := Assembly.embedding.preimage (C.quotient ≫ f)
  let b : C.base ⟶ Assembly.constant p S := Assembly.embedding.preimage (C.quotient ≫ g)
  have he : a = b := by
    apply Assembly.Hom.ext
    intro x
    have hh := h (assemblyPoint C.base x ≫ C.quotient)
    rw [Category.assoc, Category.assoc,
      ← Assembly.embedding.map_preimage (C.quotient ≫ f),
      ← Assembly.embedding.map_preimage (C.quotient ≫ g)] at hh
    change constantValue (assemblyPoint C.base x ≫ Assembly.quotientMap a) =
      constantValue (assemblyPoint C.base x ≫ Assembly.quotientMap b) at hh
    rw [assemblyPoint_natural, assemblyPoint_natural] at hh
    change constantValue (assemblyPoint (Assembly.constant p S) (a x)) =
      constantValue (assemblyPoint (Assembly.constant p S) (b x)) at hh
    rw [constantValue_point, constantValue_point] at hh
    change @Eq S (a.toFun x) (b.toFun x) at hh ⊢
    exact hh
  exact (Assembly.embedding.map_preimage _).symm.trans
    ((congrArg Assembly.embedding.map he).trans (Assembly.embedding.map_preimage _))

def presentationConstantMap (C : AssemblyPresentation X)
    (f : (globalOne p ⟶ X) → S) : C.base ⟶ Assembly.constant p S where
  toFun x := f (assemblyPoint C.base x ≫ C.quotient)
  tracked := ⟨p.identity, fun a _ _ => ⟨a, by simp, trivial⟩⟩

theorem presentationConstantMap_coherent (C : AssemblyPresentation X)
    (f : (globalOne p ⟶ X) → S) :
    Assembly.quotientMap C.equivalence.left ≫
        Assembly.quotientMap (presentationConstantMap C f) =
      Assembly.quotientMap C.equivalence.right ≫
        Assembly.quotientMap (presentationConstantMap C f) := by
  change Assembly.embedding.map _ ≫ Assembly.embedding.map _ =
    Assembly.embedding.map _ ≫ Assembly.embedding.map _
  rw [← Assembly.embedding.map_comp, ← Assembly.embedding.map_comp]
  apply congrArg Assembly.embedding.map
  apply Assembly.Hom.ext
  intro x
  change f (assemblyPoint C.base (C.equivalence.left x) ≫ C.quotient) =
    f (assemblyPoint C.base (C.equivalence.right x) ≫ C.quotient)
  apply congrArg f
  rw [← assemblyPoint_natural, ← assemblyPoint_natural, Category.assoc,
    Category.assoc, C.kernelPair.w]

def extendGlobal (f : (globalOne p ⟶ X) → S) : X ⟶ constantObjects.obj S :=
  (IsKernelPair.toCoequalizer' (assemblyPresentation X).kernelPair).desc
    (Cofork.ofπ (Assembly.quotientMap (presentationConstantMap (assemblyPresentation X) f))
      (presentationConstantMap_coherent _ f))

theorem extendGlobal_fac (f : (globalOne p ⟶ X) → S) :
    (assemblyPresentation X).quotient ≫ extendGlobal f =
      Assembly.quotientMap (presentationConstantMap (assemblyPresentation X) f) := by
  unfold extendGlobal
  exact Cofork.IsColimit.π_desc (IsKernelPair.toCoequalizer' (assemblyPresentation X).kernelPair)

@[simp] theorem extendGlobal_point (f : (globalOne p ⟶ X) → S)
    (a : globalOne p ⟶ X) : constantValue (a ≫ extendGlobal f) = f a := by
  let C := assemblyPresentation X
  obtain ⟨b, hb⟩ := globalSections_surjective C.quotient a
  obtain ⟨x, rfl⟩ := assemblyPoint_surjective C.base b
  change assemblyPoint C.base x ≫ C.quotient = a at hb
  rw [← hb, Category.assoc, extendGlobal_fac, assemblyPoint_natural]
  exact constantValue_point _

@[simp] theorem extendGlobal_value (f : X ⟶ constantObjects.obj S) :
    extendGlobal (fun a => constantValue (a ≫ f)) = f := by
  apply hom_ext_toConstant
  intro a
  exact extendGlobal_point _ a

theorem extendGlobal_natural (l : Y ⟶ X) (f : (globalOne p ⟶ X) → S) :
    l ≫ extendGlobal f = extendGlobal (fun a => f (a ≫ l)) := by
  apply hom_ext_toConstant
  intro a
  rw [← Category.assoc, extendGlobal_point, extendGlobal_point]

def globalHomEquiv (X : RealizabilityObject.{u, max u v} p) (S : Type (max u v)) :
    (globalSections.obj X ⟶ S) ≃ (X ⟶ constantObjects.obj S) where
  toFun f := extendGlobal f
  invFun f := TypeCat.ofHom (fun a => constantValue (a ≫ f))
  left_inv f := TypeCat.homEquiv.injective (funext fun a => extendGlobal_point f a)
  right_inv := extendGlobal_value

end

end EffectiveTopos.RealizabilityObject
