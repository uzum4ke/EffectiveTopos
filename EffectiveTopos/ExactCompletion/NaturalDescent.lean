module

public import EffectiveTopos.ExactCompletion.Covers
public import EffectiveTopos.ExactCompletion.ExactCategory
public import Mathlib.CategoryTheory.Whiskering

/-!
# Descent and uniqueness of natural transformations

Natural transformations between regular functors out of the presentation
category are determined by their assembly components, and every natural
transformation on assemblies descends uniquely.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {D : Type w} [Category.{w'} D]
variable {G H : RealizabilityObject.{u, v} p ⥤ D}
variable [IsRegularFunctor G]

noncomputable section

omit [IsRegularFunctor G] in
theorem embedded_naturality
    (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H)
    {X Y : Assembly.{u, v} p} (f : Assembly.quotientObject X ⟶ Assembly.quotientObject Y) :
    G.map f ≫ α.app Y = α.app X ≫ H.map f := by
  simpa only [Functor.comp_map, Assembly.embedding.map_preimage] using
    α.naturality (Assembly.embedding.preimage f)

theorem descent_balanced
    (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H)
    {X : RealizabilityObject.{u, v} p} {B : Assembly.{u, v} p}
    (q : Assembly.quotientObject B ⟶ X)
    {Z : RealizabilityObject.{u, v} p} (a b : Z ⟶ Assembly.quotientObject B)
    (h : a ≫ q = b ≫ q) :
    G.map a ≫ α.app B ≫ H.map q = G.map b ≫ α.app B ≫ H.map q := by
  let c := assemblyCover Z
  apply (cancel_epi (G.map c.map)).mp
  calc
    _ = (α.app c.source ≫ H.map (c.map ≫ a)) ≫ H.map q := by
      rw [← Category.assoc, ← Category.assoc, ← G.map_comp, embedded_naturality α]
    _ = (α.app c.source ≫ H.map (c.map ≫ b)) ≫ H.map q := by
      simp only [Category.assoc, ← H.map_comp, h]
    _ = _ := by
      rw [← embedded_naturality α, G.map_comp, Category.assoc, Category.assoc]

def descendComponent (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H)
    (X : RealizabilityObject.{u, v} p) : G.obj X ⟶ H.obj X :=
  let c := assemblyCover X
  let h := (IsPullback.of_hasPullback c.map c.map).map G
  (IsKernelPair.toCoequalizer' h).desc (Cofork.ofπ (α.app c.source ≫ H.map c.map)
    (descent_balanced α c.map _ _ (pullback.condition (f := c.map) (g := c.map))))

theorem descendComponent_fac (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H)
    (X : RealizabilityObject.{u, v} p) :
    G.map (assemblyCover X).map ≫ descendComponent α X =
      α.app (assemblyCover X).source ≫ H.map (assemblyCover X).map :=
  Cofork.IsColimit.π_desc
    (IsKernelPair.toCoequalizer'
      ((IsPullback.of_hasPullback (assemblyCover X).map (assemblyCover X).map).map G))

theorem descendComponent_fac_any
    (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H)
    {X : RealizabilityObject.{u, v} p} {B : Assembly.{u, v} p}
    (f : Assembly.quotientObject B ⟶ X) :
    G.map f ≫ descendComponent α X = α.app B ≫ H.map f := by
  let c := assemblyCover X
  let V := assemblyCover (pullback f c.map)
  let a := V.map ≫ pullback.fst f c.map
  let b := V.map ≫ pullback.snd f c.map
  have hw : a ≫ f = b ≫ c.map := by
    simp only [a, b, Category.assoc, pullback.condition]
  have : IsRegularEpi a := by dsimp [a]; infer_instance
  apply (cancel_epi (G.map a)).mp
  calc
    _ = G.map b ≫ G.map c.map ≫ descendComponent α X := by
      rw [← Category.assoc, ← G.map_comp, hw, G.map_comp, Category.assoc]
    _ = G.map b ≫ α.app c.source ≫ H.map c.map := by
      rw [descendComponent_fac]
    _ = α.app V.source ≫ H.map b ≫ H.map c.map := by
      rw [← Category.assoc, embedded_naturality α, Category.assoc]
    _ = α.app V.source ≫ H.map a ≫ H.map f := by
      rw [← H.map_comp, ← hw, H.map_comp]
    _ = _ := by
      rw [← Category.assoc, ← embedded_naturality α, Category.assoc]

def descendNatTrans (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H) : G ⟶ H where
  app := descendComponent α
  naturality {X Y} f := by
    let c := assemblyCover X
    apply (cancel_epi (G.map c.map)).mp
    calc
      _ = G.map (c.map ≫ f) ≫ descendComponent α Y := by
        rw [← Category.assoc, ← G.map_comp]
      _ = α.app c.source ≫ H.map (c.map ≫ f) := descendComponent_fac_any α _
      _ = G.map c.map ≫ descendComponent α X ≫ H.map f := by
        rw [H.map_comp]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun k => k ≫ H.map f) (descendComponent_fac α X).symm).trans
            (Category.assoc _ _ _))

theorem descendNatTrans_restrict (α : Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H)
    (B : Assembly.{u, v} p) : (descendNatTrans α).app (Assembly.quotientObject B) = α.app B := by
  have h := descendComponent_fac_any α (𝟙 (Assembly.quotientObject B))
  dsimp only [Assembly.embedding] at h
  have hg : G.map (𝟙 (Assembly.quotientObject B)) = 𝟙 _ := G.map_id _
  have hh : H.map (𝟙 (Assembly.quotientObject B)) = 𝟙 _ := H.map_id _
  exact (Category.id_comp _).symm.trans
    (((congrArg (fun k => k ≫ descendComponent α (Assembly.quotientObject B)) hg).symm.trans h)
      |>.trans ((congrArg (fun k => α.app B ≫ k) hh).trans (Category.comp_id _)))

theorem natTrans_ext_assembly (α β : G ⟶ H)
    (h : ∀ B : Assembly.{u, v} p, α.app (Assembly.quotientObject B) =
      β.app (Assembly.quotientObject B)) : α = β := by
  apply NatTrans.ext
  funext X
  let c := assemblyCover X
  apply (cancel_epi (G.map c.map)).mp
  rw [α.naturality, β.naturality, h c.source]

/-- Restriction to assemblies is a bijection on natural transformations. -/
def restrictionNatTransEquiv :
    (G ⟶ H) ≃ (Assembly.embedding ⋙ G ⟶ Assembly.embedding ⋙ H) where
  toFun := Functor.whiskerLeft Assembly.embedding
  invFun := descendNatTrans
  left_inv _α := natTrans_ext_assembly _ _ (fun B => descendNatTrans_restrict _ B)
  right_inv α := NatTrans.ext (funext (descendNatTrans_restrict α))

end

end EffectiveTopos.RealizabilityObject
