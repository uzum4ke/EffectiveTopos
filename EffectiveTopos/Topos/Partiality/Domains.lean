module

public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Domains classified by a subobject of Ω

The representation may be the one supplied by any subobject classifier. A partial
map uses the chosen representative of a *subobject*, not an arbitrary presenting
mono. There is no composition assumption on the class of domains.
-/

@[expose] public section

universe v u

namespace EffectiveTopos.Partiality

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {Ω : C}
    (ρ : SubobjectRepresentableBy Ω) (S : Subobject Ω)

/-- The characteristic map of the domain factors through the specified mono into Ω. -/
def Admissible {X : C} (D : Subobject X) : Prop :=
  ∃ f : X ⟶ (S : C), ρ.homEquiv (f ≫ S.arrow) = D

theorem admissible_iff_factor {X : C} (D : Subobject X) :
    Admissible ρ S D ↔ ∃ f : X ⟶ (S : C), f ≫ S.arrow = ρ.homEquiv.symm D := by
  exact exists_congr fun _ => ρ.homEquiv.eq_symm_apply.symm

theorem admissible_pullback {X Y : C} (f : X ⟶ Y) {D : Subobject Y}
    (h : Admissible ρ S D) : Admissible ρ S ((Subobject.pullback f).obj D) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨f ≫ g, by rw [Category.assoc]; exact ρ.homEquiv_comp f (g ≫ S.arrow)⟩

/-- The factoring map is unique; this bijection also works in nonterminal contexts. -/
noncomputable def admissibleEquiv (X : C) :
    (X ⟶ (S : C)) ≃ {D : Subobject X // Admissible ρ S D} where
  toFun f := ⟨_, f, rfl⟩
  invFun D := D.property.choose
  left_inv f := (cancel_mono S.arrow).mp (ρ.homEquiv.injective
    (show Admissible ρ S (ρ.homEquiv (f ≫ S.arrow)) from ⟨f, rfl⟩).choose_spec)
  right_inv D := Subtype.ext D.property.choose_spec

theorem admissibleEquiv_natural {X Y : C} (f : X ⟶ Y) (g : Y ⟶ (S : C)) :
    (admissibleEquiv ρ S X (f ≫ g)).val =
      (Subobject.pullback f).obj (admissibleEquiv ρ S Y g).val := by
  change ρ.homEquiv ((f ≫ g) ≫ S.arrow) = _
  rw [Category.assoc]
  exact ρ.homEquiv_comp f (g ≫ S.arrow)

/-- Pullback stability is automatic. A dominance contains the total domains and
is closed under *dependent* composition of domains. -/
structure IsDominance : Prop where
  total (X : C) : Admissible ρ S (⊤ : Subobject X)
  comp {U V X : C} (m : U ⟶ V) (n : V ⟶ X) [Mono m] [Mono n] :
    Admissible ρ S (Subobject.mk m) → Admissible ρ S (Subobject.mk n) →
      Admissible ρ S (Subobject.mk (m ≫ n))

theorem admissible_all {X : C} (D : Subobject X) : Admissible ρ ⊤ D := by
  apply (admissible_iff_factor ..).mpr
  exact ⟨ρ.homEquiv.symm D ≫ inv (⊤ : Subobject Ω).arrow, by simp⟩

theorem all_isDominance : IsDominance ρ ⊤ where
  total _ := admissible_all _ _
  comp _ _ := fun _ _ => admissible_all _ _

/-- An extensional partial map with an admissible domain. -/
structure PartialMap (X Y : C) where
  domain : Subobject X
  admissible : Admissible ρ S domain
  value : (domain : C) ⟶ Y

namespace PartialMap

variable {ρ S} {X Y U V : C}

noncomputable def ofSpan (m : U ⟶ X) [Mono m] (h : Admissible ρ S (Subobject.mk m))
    (f : U ⟶ Y) : PartialMap ρ S X Y :=
  ⟨Subobject.mk m, h, (Subobject.underlyingIso m).hom ≫ f⟩

theorem ext_of_iso (f g : PartialMap ρ S X Y) (e : (f.domain : C) ≅ g.domain)
    (hd : e.hom ≫ g.domain.arrow = f.domain.arrow) (hv : e.hom ≫ g.value = f.value) :
    f = g := by
  obtain ⟨D, hD, f⟩ := f
  obtain ⟨E, hE, g⟩ := g
  have h : D = E := Subobject.eq_of_comm e hd
  subst E
  have he : e.hom = 𝟙 (D : C) := (cancel_mono D.arrow).mp (hd.trans (Category.id_comp _).symm)
  change e.hom ≫ g = f at hv
  rw [he, Category.id_comp] at hv
  subst f
  rfl

/-- Isomorphic presentations of a span give the very same partial map. -/
theorem ofSpan_iso (m : U ⟶ X) (n : V ⟶ X) [Mono m] [Mono n]
    (hm : Admissible ρ S (Subobject.mk m)) (hn : Admissible ρ S (Subobject.mk n))
    (f : U ⟶ Y) (g : V ⟶ Y) (e : U ≅ V) (hd : e.hom ≫ n = m) (hv : e.hom ≫ g = f) :
    ofSpan m hm f = ofSpan n hn g := by
  apply ext_of_iso _ _ (Subobject.underlyingIso m ≪≫ e ≪≫ (Subobject.underlyingIso n).symm)
  · dsimp only [ofSpan, Iso.trans_hom, Iso.symm_hom]
    simp [hd, Subobject.underlyingIso_hom_comp_eq_mk]
  · dsimp only [ofSpan, Iso.trans_hom, Iso.symm_hom]
    simp [hv]

/-- With no domain restriction, a partial map is just a subobject and a map out of it. -/
def unrestrictedEquiv : PartialMap ρ ⊤ X Y ≃ (D : Subobject X) × ((D : C) ⟶ Y) where
  toFun f := ⟨f.domain, f.value⟩
  invFun f := ⟨f.1, admissible_all ρ _, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end PartialMap
end EffectiveTopos.Partiality
