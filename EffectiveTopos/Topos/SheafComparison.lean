module

public import EffectiveTopos.Topos.DoubleNegationSheaves
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence

/-!
# The categories of separated objects and sheaves

The assembly embedding induces an equivalence with the full subcategory of
double-negation separated objects. The constant-object embedding induces an
equivalence of sets with the full subcategory of double-negation sheaves.
Both functors retain their specified embeddings into the realizability topos.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

noncomputable section

abbrev SeparatedObjects :=
  ObjectProperty.FullSubcategory
    (DoubleNegationSeparated : ObjectProperty (RealizabilityObject.{u, max u v} p))

abbrev DoubleNegationSheaves :=
  ObjectProperty.FullSubcategory
    (DoubleNegationSheaf : ObjectProperty (RealizabilityObject.{u, max u v} p))

def assemblySeparatedFunctor : Assembly.{u, max u v} p ⥤ SeparatedObjects p :=
  ObjectProperty.lift (DoubleNegationSeparated : ObjectProperty _)
    Assembly.embedding assembly_separated

instance : (assemblySeparatedFunctor.{u, v} p).Faithful := by
  dsimp [assemblySeparatedFunctor]
  infer_instance

instance : (assemblySeparatedFunctor.{u, v} p).Full := by
  dsimp [assemblySeparatedFunctor]
  infer_instance

instance : (assemblySeparatedFunctor.{u, v} p).EssSurj where
  mem_essImage X := by
    obtain ⟨P, ⟨e⟩⟩ := (separated_iff_assembly X.obj).mp X.property
    exact ⟨P, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

instance : (assemblySeparatedFunctor.{u, v} p).IsEquivalence where

def assembliesSeparatedEquivalence : Assembly.{u, max u v} p ≌ SeparatedObjects p :=
  (assemblySeparatedFunctor p).asEquivalence

def constantSheafFunctor : Type (max u v) ⥤ DoubleNegationSheaves p :=
  ObjectProperty.lift (DoubleNegationSheaf : ObjectProperty _) constantObjects constantObject_sheaf

instance : (constantSheafFunctor.{u, v} p).Faithful := by
  dsimp [constantSheafFunctor]
  infer_instance

instance : (constantSheafFunctor.{u, v} p).Full := by
  dsimp [constantSheafFunctor]
  infer_instance

instance : (constantSheafFunctor.{u, v} p).EssSurj where
  mem_essImage X := by
    obtain ⟨S, ⟨e⟩⟩ := (sheaf_iff_constant X.obj).mp X.property
    exact ⟨S, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

instance : (constantSheafFunctor.{u, v} p).IsEquivalence where

def setsSheavesEquivalence : Type (max u v) ≌ DoubleNegationSheaves p :=
  (constantSheafFunctor p).asEquivalence

def assembliesSeparatedEmbeddingIso :
    (assembliesSeparatedEquivalence.{u, v} p).functor ⋙
      ObjectProperty.ι (DoubleNegationSeparated : ObjectProperty _) ≅ Assembly.embedding :=
  Iso.refl _

def setsSheavesEmbeddingIso :
    (setsSheavesEquivalence.{u, v} p).functor ⋙
      ObjectProperty.ι (DoubleNegationSheaf : ObjectProperty _) ≅ constantObjects := Iso.refl _

end

end EffectiveTopos.RealizabilityObject
