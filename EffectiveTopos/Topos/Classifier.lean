module

public import EffectiveTopos.Topos.AssemblyClassifier

/-!
# The subobject classifier

Every subobject is classified locally on an assembly cover. Uniqueness of
truth values supplies descent along the cover's kernel pair, and regular
epimorphisms reflect equality of subobjects after pullback. This represents
the complete subobject presheaf and yields mathlib's subobject classifier.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

theorem classifiedSubobject_surjective (X : RealizabilityObject.{u, max u v} p)
    (S : Subobject X) : ∃ f : X ⟶ truthValues.{u, v} p, classifiedSubobject f = S := by
  let P := assemblyPresentation X
  obtain ⟨φ, hφ⟩ := classifiedSubobject_surjective_assembly P.base
    ((Subobject.pullback P.quotient).obj S)
  have hcoh : Assembly.quotientMap P.equivalence.left ≫ φ =
      Assembly.quotientMap P.equivalence.right ≫ φ := by
    apply classifiedSubobject_injective
    rw [classifiedSubobject_comp, classifiedSubobject_comp, hφ,
      ← Subobject.pullback_comp, ← Subobject.pullback_comp, P.kernelPair.w]
  let hc := IsKernelPair.toCoequalizer' P.kernelPair
  let f := hc.desc (Cofork.ofπ φ hcoh)
  have hf : P.quotient ≫ f = φ := Cofork.IsColimit.π_desc hc
  refine ⟨f, subobject_pullback_injective P.quotient ?_⟩
  rw [← classifiedSubobject_comp, hf, hφ]

noncomputable def truthRepresentation :
    (Subobject.presheaf (RealizabilityObject.{u, max u v} p)).RepresentableBy
      (truthValues.{u, v} p) where
  homEquiv := {
    toFun := classifiedSubobject
    invFun S := Classical.choose (classifiedSubobject_surjective _ S)
    left_inv f := classifiedSubobject_injective _
      (Classical.choose_spec (classifiedSubobject_surjective _ (classifiedSubobject f)))
    right_inv S := Classical.choose_spec (classifiedSubobject_surjective _ S) }
  homEquiv_comp f g := classifiedSubobject_comp f g

/-- The realizability subobject classifier, obtained from its complete representation theorem. -/
noncomputable def subobjectClassifier :
    Subobject.Classifier (RealizabilityObject.{u, max u v} p) :=
  CategoryTheory.SubobjectRepresentableBy.classifier truthRepresentation

instance : HasSubobjectClassifier (RealizabilityObject.{u, max u v} p) :=
  ⟨⟨subobjectClassifier⟩⟩

end EffectiveTopos.RealizabilityObject
