module

public import EffectiveTopos.Topos.AssemblyExponentials
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Global sections and constant objects

`globalSections` is the representable functor `Hom(1,-)`. The chosen terminal
object is an embedded partitioned assembly, so global sections lift through
regular epimorphisms. `constantObjects` embeds sets as assemblies in which
every PCA element realizes every element. It is fully faithful.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveTopos.Assembly

open Computability CategoryTheory

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

def constant (S : Type v) : Assembly.{u, v} p where
  Carrier := S
  realizes _ _ := True
  inhabited _ := ⟨p.k, trivial⟩

def constantMap {S T : Type v} (f : S → T) : constant p S ⟶ constant p T where
  toFun := f
  tracked := ⟨p.identity, fun a _ _ => ⟨a, by simp, trivial⟩⟩

def constantFunctor : Type v ⥤ Assembly.{u, v} p where
  obj := constant p
  map f := constantMap p f
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

end EffectiveTopos.Assembly

namespace EffectiveTopos.RealizabilityObject

open Computability CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : PartialCombinatoryAlgebra A}

noncomputable section

abbrev globalOne (p : PartialCombinatoryAlgebra A) : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (Assembly.partitionedUnit p)

def globalOneIsTerminal : IsTerminal (globalOne.{u, v} p) :=
  (isLimitMapConeEmptyConeEquiv Assembly.embedding _)
    (isLimitOfPreserves Assembly.embedding Assembly.partitionedUnitIsTerminal)

def assemblyPoint (X : Assembly.{u, max u v} p) (x : X) :
    globalOne p ⟶ Assembly.quotientObject X :=
  Assembly.quotientMap (Assembly.const _ x)

@[simp] theorem embeddedElementEquiv_point (X : Assembly.{u, max u v} p) (x : X) :
    Assembly.embeddedElementEquiv X (assemblyPoint X x) = x :=
  (Assembly.embeddedElementEquiv X).apply_symm_apply x

theorem assemblyPoint_natural {X Y : Assembly.{u, max u v} p} (f : X ⟶ Y) (x : X) :
    assemblyPoint X x ≫ Assembly.quotientMap f = assemblyPoint Y (f x) := by
  change Assembly.embedding.map _ ≫ Assembly.embedding.map f = Assembly.embedding.map _
  rw [← Assembly.embedding.map_comp]
  exact congrArg Assembly.embedding.map (Assembly.Hom.ext fun _ => rfl)

theorem assemblyPoint_surjective (X : Assembly.{u, max u v} p) :
    Function.Surjective (assemblyPoint X) := (Assembly.embeddedElementEquiv X).symm.surjective

theorem assemblyPoint_injective (X : Assembly.{u, max u v} p) :
    Function.Injective (assemblyPoint X) := (Assembly.embeddedElementEquiv X).symm.injective

def globalSections : RealizabilityObject.{u, max u v} p ⥤ Type (max u v) :=
  coyoneda.obj (Opposite.op (globalOne p))

@[simp] theorem globalSections_map {X Y : RealizabilityObject.{u, max u v} p}
    (f : X ⟶ Y) (x : globalOne p ⟶ X) : (globalSections.map f) x = x ≫ f := rfl

instance : PreservesLimits (globalSections (p := p) :
    RealizabilityObject.{u, max u v} p ⥤ Type (max u v)) :=
  inferInstanceAs (PreservesLimits (coyoneda.obj (Opposite.op (globalOne p))))

theorem globalSections_surjective {X Y : RealizabilityObject.{u, max u v} p}
    (q : X ⟶ Y) [IsRegularEpi q] : Function.Surjective (globalSections.map q) := by
  intro x
  exact exists_lift_of_partitioned q x

def constantObjects : Type (max u v) ⥤ RealizabilityObject.{u, max u v} p :=
  Assembly.constantFunctor p ⋙ Assembly.embedding

instance : (constantObjects (p := p) : Type (max u v) ⥤ _).Faithful where
  map_injective := by
    intro S T f g h
    have he := Assembly.embedding.map_injective h
    apply TypeCat.homEquiv.injective
    exact funext (fun x => congrArg (fun k => k x) he)

instance : (constantObjects (p := p) : Type (max u v) ⥤ _).Full where
  map_surjective := by
    intro S T f
    let g := Assembly.embedding.preimage f
    refine ⟨TypeCat.ofHom g, ?_⟩
    change Assembly.embedding.map (Assembly.constantMap p g) = f
    have he : Assembly.constantMap p g = g := Assembly.Hom.ext fun _ => rfl
    rw [he, Assembly.embedding.map_preimage]

def constantValue {S : Type (max u v)}
    (a : globalOne p ⟶ constantObjects.obj S) : S :=
  Assembly.embeddedElementEquiv (Assembly.constant p S) a

@[simp] theorem constantValue_point {S : Type (max u v)} (s : S) :
    constantValue (assemblyPoint (Assembly.constant p S) s) = s :=
  embeddedElementEquiv_point _ _

theorem constantValue_natural {S T : Type (max u v)} (f : S ⟶ T)
    (a : globalOne p ⟶ constantObjects.obj S) :
    constantValue (a ≫ constantObjects.map f) = f (constantValue a) := by
  obtain ⟨s, rfl⟩ := assemblyPoint_surjective (Assembly.constant p S) a
  rw [show constantObjects.map f = Assembly.quotientMap (Assembly.constantMap p f) from rfl,
    assemblyPoint_natural]
  simp only [constantValue_point]
  rfl

end

end EffectiveTopos.RealizabilityObject
