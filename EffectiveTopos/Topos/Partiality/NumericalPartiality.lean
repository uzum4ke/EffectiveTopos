module

public import EffectiveTopos.Topos.Partiality.LiftDomains

/-!
# Numerical partiality

Partial numerical maps correspond to extensional partial recursive functions.
The inverse proof identifies the *realized domains*, not just their global points.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Partiality

open Computability Realizability CategoryTheory CategoryTheory.Limits RealizabilityObject

noncomputable section

local notation "PCA" => TuringMachine.nativeAlgebra

open TuringMachine

abbrev PartialRecursiveFunction := {f : ℕ → Part ℕ // Nat.Partrec f}
abbrev NumericalPartial := naturalNumbers.{v} ⟶ RosoliniLift naturalNumbers.{v}

variable {X D : NativeAssembly.{v}}

def TracksPartial (r : ℕ) (F : X → Part ℕ) : Prop :=
  ∀ a x, X.realizes a x → (PCA).app r a = F x

abbrev computationDomain {X : NativeAssembly.{v}} (F : X → Part ℕ) :=
  Assembly.restrict X fun x => (F x).Dom

def computationInclusion (F : X → Part ℕ) : computationDomain F ⟶ X :=
  Assembly.inclusion X _

instance (F : X → Part ℕ) : Mono (computationInclusion F) :=
  inferInstanceAs (Mono (Assembly.inclusion X _))

def computationValue (F : X → Part ℕ) {r : ℕ} (hr : TracksPartial r F) :
    computationDomain F ⟶ Assembly.naturalNumbers.{v} where
  toFun u := ULift.up ((F u.val).get u.property)
  tracked := ⟨r, fun a x ha => ⟨_, hr a x.val ha ▸ Part.get_mem _, rfl⟩⟩

theorem computation_admissible (F : X → Part ℕ) {r : ℕ} (hr : TracksPartial r F) :
    Semidecidable (Subobject.mk (Assembly.quotientMap (computationInclusion F))) := by
  apply (assembly_domain_iff _).mpr
  refine ⟨(PCA).sApply (PCA).k r, fun a x ha => ?_⟩
  rw [(PCA).app_sApply, (PCA).kApply_spec, Part.bind_some, hr a x ha]
  constructor
  · rintro ⟨_, u, _, rfl⟩
    exact Part.dom_iff_mem.mpr ⟨a, Part.mem_bind (Part.get_mem u.property) (by simp)⟩
  · intro b hb
    obtain ⟨c, hc, hv⟩ := Part.mem_bind_iff.mp hb
    have he : b = a := by simpa only [(PCA).app_kApply, Part.mem_some_iff] using hv
    exact ⟨⟨x, Part.dom_iff_mem.mpr ⟨c,hc⟩⟩, he.symm ▸ ha, rfl⟩

def liftComputation (F : X → Part ℕ) {r : ℕ} (h : TracksPartial r F) :
    Assembly.quotientObject X ⟶ RosoliniLift naturalNumbers.{v} :=
  classifySpan _ (Assembly.quotientMap (computationValue F h)) (computation_admissible F h)

theorem computation_names (F : X → Part ℕ) {r : ℕ} (h : TracksPartial r F) :
    Names (liftComputation F h) (Assembly.quotientMap (computationInclusion F))
      (Assembly.quotientMap (computationValue F h)) := classifySpan_names ..

theorem computation_value_iff (F : X → Part ℕ) {r : ℕ} (hr : TracksPartial r F) (x : X) (b : ℕ) :
    assemblyPoint X x ≫ liftComputation F hr = naturalPoint b ≫ liftUnit rosoliniDominance _ ↔
      b ∈ F x := by
  rw [classifying_value rosoliniDominance (computation_names F hr)]
  constructor
  · rintro ⟨a, ha, hv⟩
    obtain ⟨u, rfl⟩ := assemblyPoint_surjective _ a
    rw [assemblyPoint_natural] at ha hv
    have hx := assemblyPoint_injective X ha
    have hy := assemblyPoint_injective Assembly.naturalNumbers hv
    change u.val = x at hx
    change ULift.up ((F u.val).get u.property) = (ULift.up b : ULift.{v} ℕ) at hy
    exact hx ▸ (ULift.up.inj hy ▸ Part.get_mem _)
  · intro hb
    let u : computationDomain F := ⟨x, Part.dom_iff_mem.mpr ⟨b,hb⟩⟩
    refine ⟨assemblyPoint _ u, assemblyPoint_natural _ _, ?_⟩
    rw [assemblyPoint_natural]
    exact congrArg (assemblyPoint Assembly.naturalNumbers)
      (congrArg ULift.up (Part.mem_unique (Part.get_mem u.property) hb))

def nativeIndexOf (F : PartialRecursiveFunction) := (exists_native_index F.property).choose

theorem index_tracks (F : PartialRecursiveFunction) :
    TracksPartial (nativeIndexOf F) (fun x : Assembly.naturalNumbers.{v} => F.val x.down) := by
  intro a x ha
  change a = x.down at ha
  rw [ha, nativeAlgebra_app]
  exact congrFun (exists_native_index F.property).choose_spec _

def ofPartialRecursive (F : PartialRecursiveFunction) : NumericalPartial.{v} :=
  liftComputation _ (index_tracks F)

theorem ofPartialRecursive_value (F : PartialRecursiveFunction) (n b : ℕ) :
    naturalPoint.{v} n ≫ ofPartialRecursive F = naturalPoint b ≫ liftUnit rosoliniDominance _ ↔
      b ∈ F.val n := computation_value_iff _ (index_tracks F) (ULift.up n) b

theorem numerical_assembly_span (g : NumericalPartial.{v}) :
    ∃ (D : NativeAssembly.{v}) (m : D ⟶ Assembly.naturalNumbers) (_ : Mono m)
      (v : D ⟶ Assembly.naturalNumbers), Semidecidable (Subobject.mk (Assembly.quotientMap m)) ∧
      Names g (Assembly.quotientMap m) (Assembly.quotientMap v) := by
  obtain ⟨U, n, hn, w, h, hg⟩ := exists_named_span g
  obtain ⟨D, i, m, hm⟩ := exists_assembly_subobject n
  have hm' : Mono (Assembly.quotientMap m) := by rw [← hm]; infer_instance
  have : Mono m := Assembly.embedding.mono_of_mono_map hm'
  let v := Assembly.embedding.preimage (i.hom ≫ w)
  have hv : Assembly.quotientMap v = i.hom ≫ w := Assembly.embedding.map_preimage _
  refine ⟨D, m, this, v, ?_, ?_⟩
  · rw [Subobject.mk_eq_mk_of_comm _ _ i hm]
    exact h
  · rw [Names, hg]
    apply Subobject.mk_eq_mk_of_comm _ _ i.symm
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext <;> simp [← hm, hv]

/-- Recover the comparison with the canonical restricted domain of the computed function.
Surjectivity on underlying sets alone would not give an assembly isomorphism. -/
theorem ofPartialRecursive_surjective : Function.Surjective ofPartialRecursive.{v} := by
  intro g
  obtain ⟨D, m, hm, value, adm, hg⟩ := numerical_assembly_span g
  obtain ⟨r, hr⟩ := (assembly_domain_iff m).mp adm
  obtain ⟨t, ht⟩ := value.tracked
  let c := (PCA).compose t r
  let F : PartialRecursiveFunction := ⟨universal c,
    Partrec.nat_iff.mp (universal_partrec.comp (Computable.const c) Computable.id)⟩
  have run (n : ℕ) : F.val n = ((PCA).app r n).bind ((PCA).app t) := by
    change universal c n = _
    rw [← nativeAlgebra_app, (PCA).app_compose]
  have onDomain (d : D) : (value d).down ∈ F.val (m d).down := by
    obtain ⟨a, ha⟩ := D.inhabited d
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp ((hr (m d).down (m d) rfl).1 ⟨a, d, ha, rfl⟩)
    obtain ⟨d', hD, eq⟩ := (hr _ (m d) rfl).2 b hb
    obtain rfl := (Assembly.mono_iff_injective m).mp hm eq
    obtain ⟨v, hv, hv'⟩ := ht b d' hD
    rw [run]
    exact hv' ▸ Part.mem_bind hb hv
  let F' := fun x : Assembly.naturalNumbers.{v} => F.val x.down
  let i : D ⟶ computationDomain F' := Assembly.restrictLift _ m
    fun d => Part.dom_iff_mem.mpr ⟨_, onDomain d⟩
  have cover : Assembly.Cover i := by
    refine ⟨r, ?_⟩
    intro a y ha
    change a = y.val.down at ha
    subst a
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp y.property
    change v ∈ F.val y.val.down at hv
    rw [run] at hv
    obtain ⟨b, hb, _⟩ := Part.mem_bind_iff.mp hv
    obtain ⟨d, hd, he⟩ := (hr _ y.val rfl).2 b hb
    exact ⟨d,b,Subtype.ext he,hb,hd⟩
  have : Mono i := Assembly.mono_of_injective _ (fun x y h =>
    (Assembly.mono_iff_injective m).mp hm (congrArg Subtype.val h))
  have := Assembly.isRegularEpi_of_cover i cover
  have : IsIso i := isIso_of_regularEpi_of_mono i (IsRegularEpi.getStruct i)
  have hi : i ≫ computationInclusion F' = m := Assembly.Hom.ext fun _ => rfl
  have hv : i ≫ computationValue F' (index_tracks F) = value := by
    apply Assembly.Hom.ext
    intro d
    exact ULift.ext (Part.mem_unique (Part.get_mem _) (onDomain d))
  refine ⟨F, (computation_names F' (index_tracks F)).unique ?_⟩
  rw [Names, hg]
  apply Subobject.mk_eq_mk_of_comm _ _ (Assembly.embedding.mapIso (asIso i))
  apply CategoryTheory.CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CategoryTheory.CartesianMonoidalCategory.lift_fst]
    exact map_fac Assembly.embedding _ _ _ hv
  · simp only [Category.assoc, CategoryTheory.CartesianMonoidalCategory.lift_snd]
    exact map_fac Assembly.embedding _ _ _ hi

def numericalPartialEquiv : NumericalPartial.{v} ≃ PartialRecursiveFunction :=
  (Equiv.ofBijective ofPartialRecursive ⟨by
    intro f g h
    apply Subtype.ext
    funext n
    apply Part.ext
    intro b
    rw [← ofPartialRecursive_value.{v} f, h, ofPartialRecursive_value],
    ofPartialRecursive_surjective⟩).symm

theorem numericalPartialEquiv_value (g : NumericalPartial.{v}) (n b : ℕ) :
    b ∈ (numericalPartialEquiv g).val n ↔
      naturalPoint n ≫ g = naturalPoint b ≫ liftUnit rosoliniDominance _ := by
  obtain ⟨F, rfl⟩ := ofPartialRecursive_surjective g
  rw [show numericalPartialEquiv.{v} (ofPartialRecursive F) = F from
    numericalPartialEquiv.apply_symm_apply F]
  exact (ofPartialRecursive_value.{v} F n b).symm

abbrev numericalPairs := Assembly.product Assembly.naturalNumbers.{v} Assembly.naturalNumbers.{v}

def applicationValue (x : numericalPairs.{v}) := universal x.1.down x.2.down

theorem tracks_application :
    TracksPartial ((PCA).sApply (PCA).first (PCA).second) applicationValue.{v} := by
  rintro _ ⟨e,n⟩ ⟨a,b,rfl,ha,hb⟩
  change a = e.down at ha
  change b = n.down at hb
  simp only [(PCA).app_sApply, (PCA).first_pair, (PCA).second_pair, Part.bind_some,
    nativeAlgebra_app, ha, hb, applicationValue]

/-- The categorical computation recovers the native interpreter, including divergence. -/
def universalPartial : product naturalNumbers.{v} naturalNumbers ⟶
    RosoliniLift naturalNumbers.{v} :=
  (Assembly.productComparisonIso _ _).inv ≫ liftComputation applicationValue tracks_application

theorem universalPartial_value (e n b : ℕ) :
    assemblyPoint _ (ULift.up e, ULift.up n) ≫
        (Assembly.productComparisonIso Assembly.naturalNumbers.{v} Assembly.naturalNumbers).hom ≫
        universalPartial = naturalPoint b ≫ liftUnit rosoliniDominance _ ↔ b ∈ universal e n := by
  simp only [universalPartial, Iso.hom_inv_id_assoc]
  exact computation_value_iff ..

/-- Specialize the categorical evaluator at a native program. -/
def programPartial (e : ℕ) : NumericalPartial.{v} :=
  Assembly.quotientMap (Assembly.pairLift (Assembly.const _ (ULift.up e))
    (𝟙 Assembly.naturalNumbers)) ≫
    (Assembly.productComparisonIso _ _).hom ≫ universalPartial

theorem programPartial_value (e n b : ℕ) :
    naturalPoint.{v} n ≫ programPartial e = naturalPoint b ≫ liftUnit rosoliniDominance _ ↔
      b ∈ universal e n := by
  change assemblyPoint Assembly.naturalNumbers.{v} (ULift.up n) ≫
    Assembly.quotientMap _ ≫ _ = _ ↔ _
  rw [← Category.assoc, assemblyPoint_natural]
  exact universalPartial_value e n b

theorem universalPartial_enumerates (g : NumericalPartial.{v}) : ∃ e, programPartial e = g := by
  obtain ⟨e, he⟩ := exists_native_index (numericalPartialEquiv g).property
  refine ⟨e, numericalPartialEquiv.injective (Subtype.ext (funext fun n => Part.ext fun b => ?_))⟩
  rw [numericalPartialEquiv_value, programPartial_value, he]


theorem numericalPartialEquiv_total (f : naturalNumbers.{v} ⟶ naturalNumbers) (n : ℕ) :
    (numericalPartialEquiv (f ≫ liftUnit rosoliniDominance _)).val n =
      Part.some (numericalHomEquiv f n) := by
  apply Part.ext
  intro b
  rw [numericalPartialEquiv_value, ← Category.assoc, naturalPoint_comp, cancel_mono,
    Part.mem_some_iff]
  exact ⟨fun h => (naturalPoint_bijective.injective h).symm, fun h => congrArg naturalPoint h.symm⟩

theorem numericalPartialEquiv_bind (f g : NumericalPartial.{v}) (n : ℕ) :
    (numericalPartialEquiv (f ≫ liftBind rosoliniDominance g)).val n =
      ((numericalPartialEquiv f).val n).bind (numericalPartialEquiv g).val := by
  apply Part.ext
  intro b
  rw [numericalPartialEquiv_value, ← Category.assoc, bind_value, Part.mem_bind_iff]
  constructor
  · rintro ⟨y, hy, hb⟩
    obtain ⟨m, rfl⟩ := naturalPoint_bijective.surjective y
    exact ⟨m, (numericalPartialEquiv_value ..).mpr hy, (numericalPartialEquiv_value ..).mpr hb⟩
  · rintro ⟨m, hm, hb⟩
    exact ⟨naturalPoint m, (numericalPartialEquiv_value ..).mp hm,
      (numericalPartialEquiv_value ..).mp hb⟩

/-- Classification of an inherited restriction, in either numbering. -/
theorem restriction_classifies {A : Type u} {p : PartialCombinatoryAlgebra A}
    {X : Assembly.{u, max u v} p} (P : X → Prop) :
    classifiedSubobject (truthFunction (fun x : X => ULift.up.{v} {_a | P x})) =
      Subobject.mk (Assembly.quotientMap (Assembly.inclusion X P)) := by
  rw [← classified_fiberTruth]
  apply congrArg classifiedSubobject
  apply (truthFunction_eq_iff _ _).mpr
  refine ⟨p.fanout p.k (p.kApply p.identity), fun a x ha =>
    ⟨p.pair (p.kApply a) p.identity, ?_, _, _, rfl, ?_, ?_⟩⟩
  · simp only [p.app_fanout, p.kApply_spec, p.app_kApply, Part.bind_some, Part.map_some,
      Part.mem_some_iff]
  · intro _ hx
    exact ⟨a, by simp, ⟨x,hx⟩, ha, rfl⟩
  · rintro b ⟨w, _, rfl⟩
    exact ⟨b, by simp, w.property⟩

theorem universalPartial_domain :
    universalPartial.{v} ≫ liftExtent rosoliniDominance _ = halting := by
  let i := Assembly.productComparisonIso Assembly.naturalNumbers.{v} Assembly.naturalNumbers
  apply (cancel_epi i.hom).mp
  apply (cancel_mono semidecidableTruth.arrow).mp
  apply classifiedSubobject_injective
  simp only [Category.assoc]
  rw [show i.hom ≫ halting ≫ semidecidableTruth.arrow = _ from halting_classifies.{v}]
  change classifiedSubobject (i.hom ≫ (i.inv ≫ liftComputation _ _) ≫ _) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((computation_names _ tracks_application).extent rosoliniDominance).trans
    (restriction_classifies (fun x : numericalPairs.{v} => (applicationValue x).Dom)).symm

end
end EffectiveTopos.Partiality
