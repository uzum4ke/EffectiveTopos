module

public import EffectiveTopos.Topos.CartesianClosed
public import EffectiveTopos.Topos.Classifier

/-!
# Power objects and membership

`powerObject X = Ω^X` represents subobjects of `X × Y`, naturally in every
quotient parameter object `Y`. Membership and unique classification are given
with explicit substitution and evaluation equations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {X Y Z : RealizabilityObject.{u, max u v} p}

noncomputable section

abbrev powerObject (X : RealizabilityObject.{u, max u v} p) :
    RealizabilityObject.{u, max u v} p := (ihom X).obj (truthValues.{u, v} p)

def powerHomEquiv (X Y : RealizabilityObject.{u, max u v} p) :
    (Y ⟶ powerObject X) ≃ Subobject (X ⊗ Y) :=
  ((ihom.adjunction X).homEquiv Y (truthValues p)).symm.trans truthRepresentation.homEquiv

def powerFamily (m : Y ⟶ powerObject X) : Subobject (X ⊗ Y) := powerHomEquiv X Y m

def powerClassify (S : Subobject (X ⊗ Y)) : Y ⟶ powerObject X := (powerHomEquiv X Y).symm S

@[simp] theorem powerFamily_classify (S : Subobject (X ⊗ Y)) :
    powerFamily (powerClassify S) = S := (powerHomEquiv X Y).apply_symm_apply S

@[simp] theorem powerClassify_family (m : Y ⟶ powerObject X) :
    powerClassify (powerFamily m) = m := (powerHomEquiv X Y).symm_apply_apply m

theorem powerFamily_substitute (f : Z ⟶ Y) (m : Y ⟶ powerObject X) :
    powerFamily (f ≫ m) = (Subobject.pullback (X ◁ f)).obj (powerFamily m) := by
  change classifiedSubobject (MonoidalClosed.uncurry (f ≫ m)) = _
  rw [MonoidalClosed.uncurry_natural_left, classifiedSubobject_comp]
  rfl

def powerMembership (X : RealizabilityObject.{u, max u v} p) :
    Subobject (X ⊗ powerObject X) := classifiedSubobject ((ihom.ev X).app (truthValues p))

theorem powerFamily_membership (m : Y ⟶ powerObject X) :
    powerFamily m = (Subobject.pullback (X ◁ m)).obj (powerMembership X) := by
  change classifiedSubobject (MonoidalClosed.uncurry m) = _
  rw [MonoidalClosed.uncurry_eq, classifiedSubobject_comp]
  rfl

theorem powerClassify_unique (S : Subobject (X ⊗ Y)) (m : Y ⟶ powerObject X)
    (hm : (Subobject.pullback (X ◁ m)).obj (powerMembership X) = S) : m = powerClassify S := by
  apply (powerHomEquiv X Y).injective
  change powerFamily m = powerFamily (powerClassify S)
  rw [powerFamily_classify, powerFamily_membership, hm]

theorem powerClassify_substitute (f : Z ⟶ Y) (S : Subobject (X ⊗ Y)) :
    powerClassify ((Subobject.pullback (X ◁ f)).obj S) = f ≫ powerClassify S := by
  apply (powerHomEquiv X Z).injective
  change powerFamily _ = powerFamily _
  rw [powerFamily_classify, powerFamily_substitute, powerFamily_classify]

/-- The full power-object universal property as a represented presheaf. -/
def powerRepresentation (X : RealizabilityObject.{u, max u v} p) :
    ((tensorLeft X).op ⋙ Subobject.presheaf (RealizabilityObject.{u, max u v} p)).RepresentableBy
      (powerObject X) where
  homEquiv := powerHomEquiv X _
  homEquiv_comp f g := powerFamily_substitute f g

theorem power_membership_unique (X Y : RealizabilityObject.{u, max u v} p)
    (S : Subobject (X ⊗ Y)) :
    ∃! m : Y ⟶ powerObject X, (Subobject.pullback (X ◁ m)).obj (powerMembership X) = S :=
  ⟨powerClassify S, by
    change (Subobject.pullback (X ◁ powerClassify S)).obj (powerMembership X) = S
    rw [← powerFamily_membership, powerFamily_classify],
    fun m hm => powerClassify_unique S m hm⟩

end

end EffectiveTopos.RealizabilityObject
