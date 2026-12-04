module

public import EffectiveTopos.Realizability.RelationProducts

/-!
# Images of spans

For functional, saturated legs, the image of a paired span depends only on
the relation presented by that span.
-/

@[expose] public section

universe u v

namespace EffectiveTopos.Realizability.Relation

open Computability

variable {A : Type u} {p : PartialCombinatoryAlgebra A}
variable {U V X Y : Type v}

theorem fork_image_mono (f : Relation p U X) (g : Relation p U Y)
    (h : Relation p V X) (k : Relation p V Y)
    (r : Relation p X X) (s : Relation p Y Y)
    (hf : f.dagger.comp f ≤ r) (hg : g.dagger.comp g ≤ s)
    (hh : h.comp r ≤ h) (hk : k.comp s ≤ k)
    (he : f.dagger.comp g ≤ h.dagger.comp k) :
    (fork f g).dagger.comp (fork f g) ≤ (fork h k).dagger.comp (fork h k) := by
  induction f using Quotient.inductionOn with | _ P => ?_
  induction g using Quotient.inductionOn with | _ Q => ?_
  induction h using Quotient.inductionOn with | _ R => ?_
  induction k using Quotient.inductionOn with | _ S => ?_
  induction r using Quotient.inductionOn with | _ E => ?_
  induction s using Quotient.inductionOn with | _ F => ?_
  obtain ⟨ps, hps⟩ := hf
  obtain ⟨qs, hqs⟩ := hg
  obtain ⟨rr, hrr⟩ := hh
  obtain ⟨ss, hss⟩ := hk
  obtain ⟨t, ht⟩ := he
  let cross := p.compose t p.first
  let eqs := p.compose (p.fanout (p.compose ps p.first) (p.compose qs p.second))
    p.transposePairs
  let transport := p.compose (p.fanout (p.compose rr p.first) (p.compose ss p.second))
    p.transposePairs
  refine ⟨p.fanout cross (p.compose transport (p.fanout cross eqs)), ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    ⟨w, _, _, rfl, ⟨a, b, rfl, ha, hb⟩, ⟨c, d, rfl, hc, hd⟩⟩
  obtain ⟨_, ht', z, e, i, rfl, hR, hS⟩ := ht (p.pair a b) (x, y)
    ⟨w, a, b, rfl, ha, hb⟩
  obtain ⟨eE, heE, hE⟩ := hps (p.pair a c) (x, x') ⟨w, a, c, rfl, ha, hc⟩
  obtain ⟨iF, hiF, hF⟩ := hqs (p.pair b d) (y, y') ⟨w, b, d, rfl, hb, hd⟩
  obtain ⟨e', he', hR'⟩ := hrr (p.pair e eE) (z, x') ⟨x, e, eE, rfl, hR, hE⟩
  obtain ⟨i', hi', hS'⟩ := hss (p.pair i iF) (z, y') ⟨y, i, iF, rfl, hS, hF⟩
  let n := p.pair (p.pair a b) (p.pair c d)
  have hcross : p.pair e i ∈ p.app cross n := by
    simpa only [cross, n, p.app_compose, p.first_pair, Part.bind_some] using ht'
  have heqs : p.pair eE iF ∈ p.app eqs n := by
    simp only [eqs, n, p.app_compose, p.app_transposePairs, Part.bind_some,
      p.app_fanout, p.first_pair, p.second_pair]
    exact Part.mem_bind heE (Part.mem_map _ hiF)
  have htransport : p.pair e' i' ∈ p.app transport (p.pair (p.pair e i) (p.pair eE iF)) := by
    simp only [transport, p.app_compose, p.app_transposePairs, Part.bind_some,
      p.app_fanout, p.first_pair, p.second_pair]
    exact Part.mem_bind he' (Part.mem_map _ hi')
  have hnext : p.pair e' i' ∈ p.app (p.compose transport (p.fanout cross eqs)) n := by
    rw [p.app_compose]
    exact Part.mem_bind
      (by rw [p.app_fanout]; exact Part.mem_bind hcross (Part.mem_map _ heqs)) htransport
  refine ⟨p.pair (p.pair e i) (p.pair e' i'), ?_, z, p.pair e i, p.pair e' i',
    rfl, ⟨e, i, rfl, hR, hS⟩, e', i', rfl, hR', hS'⟩
  rw [p.app_fanout]
  exact Part.mem_bind hcross (Part.mem_map _ hnext)

end EffectiveTopos.Realizability.Relation
