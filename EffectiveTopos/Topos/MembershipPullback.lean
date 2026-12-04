module

public import EffectiveTopos.Topos.Membership

/-!
# Membership is the pullback of truth
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.RealizabilityObject

open Computability Realizability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {P : Assembly.{u, max u v} p}

theorem exists_truthFunction [Assembly.IsPartitioned P]
    (h : Assembly.quotientObject P ⟶ truthValues.{u, v} p) :
    ∃ f : P → ULift.{v} (Set A), h = truthFunction f := by
  let E := truthPrograms (p := p)
  obtain ⟨g, hg⟩ := exists_lift_of_partitioned (supportMap E) h
  let f := Assembly.embedding.preimage g
  obtain ⟨r, hr⟩ := f.tracked
  have hf : Assembly.quotientMap f = g := Assembly.embedding.map_preimage _
  have hn : Assembly.quotientMap f ≫ supportMap E =
      truthFunction (fun x => (f x).val) :=
    mapOfSupport_precomp f E Subtype.val p.identity r
      (fun a x ha => ⟨a, by simp, ha⟩) hr
  exact ⟨fun x => (f x).val, hg.symm.trans
    ((congrArg (fun g => g ≫ supportMap E) hf.symm).trans hn)⟩

theorem membership_isPullback (f : P → ULift.{v} (Set A)) :
    IsPullback (Assembly.quotientMap (membershipInclusion f))
      (toTerminal (Assembly.quotientObject (membershipAssembly f))) (truthFunction f) truth := by
  apply IsPullback.mk' (membership_truth f)
  · intro T a b h₁ h₂
    exact (cancel_mono (Assembly.quotientMap (membershipInclusion f))).mp h₁
  · intro T h t hw
    let C := partitionedPresentation T
    let a := Assembly.embedding.preimage (C.quotient ≫ h)
    have ha : Assembly.quotientMap a = C.quotient ≫ h := Assembly.embedding.map_preimage _
    have he : truthFunction (f ∘ a) = truthFunction (fun _ : C.base => ULift.up Set.univ) := by
      rw [← truthFunction_precomp, ha, Category.assoc, hw, ← Category.assoc,
        terminal_unique _ (C.quotient ≫ t), toTerminal_truth]
    obtain ⟨r, hr⟩ := (truthFunction_eq_iff _ _).mp he
    let memberCode := p.sApply (p.compose p.second r) (p.kApply p.k)
    have hm : ∀ b x, C.base.realizes b x →
        ∃ c, c ∈ p.app memberCode b ∧ c ∈ (f (a x)).down := by
      intro b x hb
      obtain ⟨_, hn, s, t, rfl, _, ht⟩ := hr b x hb
      obtain ⟨c, hc, hcP⟩ := ht p.k (by trivial)
      refine ⟨c, ?_, hcP⟩
      rw [show memberCode = p.sApply (p.compose p.second r) (p.kApply p.k) from rfl,
        p.app_sApply]
      have ht' : t ∈ p.app (p.compose p.second r) b := by
        rw [p.app_compose]; exact Part.mem_bind hn (by simp)
      exact Part.mem_bind ht' (by simpa only [p.app_kApply, Part.bind_some] using hc)
    have hmem (x : C.base) : ∃ b, b ∈ (f (a x)).down := by
      obtain ⟨b, hb⟩ := C.base.inhabited x
      obtain ⟨c, _, hc⟩ := hm b x hb
      exact ⟨c, hc⟩
    obtain ⟨s, hs⟩ := a.tracked
    let g : C.base ⟶ membershipAssembly f := {
      toFun x := ⟨a x, hmem x⟩
      tracked := by
        refine ⟨p.fanout s memberCode, fun b x hb => ?_⟩
        obtain ⟨c, hc, hcP⟩ := hs b x hb
        obtain ⟨d, hd, hdP⟩ := hm b x hb
        exact ⟨p.pair c d, by rw [p.app_fanout]; exact Part.mem_bind hc (Part.mem_map _ hd),
          c, d, rfl, hcP, hdP⟩ }
    have hgm : Assembly.quotientMap g ≫ Assembly.quotientMap (membershipInclusion f) =
        C.quotient ≫ h :=
      (map_fac Assembly.embedding g (membershipInclusion f) a
        (Assembly.Hom.ext fun _ => rfl)).trans ha
    obtain ⟨l, hl⟩ := exists_desc_of_mono C.quotient
      (Assembly.quotientMap (membershipInclusion f)) (Assembly.quotientMap g) h hgm
    exact ⟨l, hl, terminalIsTerminal.hom_ext _ _⟩

end EffectiveTopos.RealizabilityObject
