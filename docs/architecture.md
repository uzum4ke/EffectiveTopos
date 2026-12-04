# Architecture and mathematical interfaces

EffectiveTopos constructs a realizability topos from a specified model of
computation. This guide follows the mathematical dependencies and identifies
the public interfaces for each layer. For setup and a minimal example, see
the [README](../README.md).

## Computation and program indices

[`Computability/TuringMachine.lean`](../EffectiveTopos/Computability/TuringMachine.lean)
defines deterministic single-tape machines with a three-symbol alphabet: blank,
zero and one. Programs contain finite vectors of transition rows. A transition
halts, writes one symbol, or moves the head one cell. Tape semantics reuse
mathlib's `Turing.TM0`.

Natural numbers use least-significant-bit-first binary; zero has an empty input
word. Output is read from the final head position to the first blank on its
right. `Program.runNat fuel input` returns `some output` when the machine has
halted within the budget. A result of `none` indicates budget exhaustion.
`Program.halts_iff_exists_runNat` relates bounded execution to finite halting
runs, and `Program.eval_eq_mathlib` identifies the partial semantics with the
decoded TM0 evaluator.

The coding and interpretation layers are in
[`Encoding.lean`](../EffectiveTopos/Computability/TuringMachine/Encoding.lean),
[`Universal.lean`](../EffectiveTopos/Computability/TuringMachine/Universal.lean)
and [`Description.lean`](../EffectiveTopos/Computability/TuringMachine/Description.lean).
`simulate_primrec` proves primitive recursiveness of the bounded interpreter;
`universal_partrec` proves joint partial recursiveness of unbounded application.

The verified [compiler](../EffectiveTopos/Computability/TuringMachine/Compiler)
translates reference partial-recursive programs into native machine indices.
Its correctness preserves complete partial values, including divergence, with
the same binary input/output convention. The main results in
[`Compiler/Complete.lean`](../EffectiveTopos/Computability/TuringMachine/Compiler/Complete.lean)
are `reverseCompilerExists`, `native_universal`, `native_smn` and `native_pca`.

[`Kleene/Algebra.lean`](../EffectiveTopos/Computability/Kleene/Algebra.lean)
provides the reference first Kleene algebra with explicit staged K/S programs.
[`NumberingComparison.lean`](../EffectiveTopos/Computability/NumberingComparison.lean)
packages computable translations between the two application numberings.
[`Combinators.lean`](../EffectiveTopos/Computability/Combinators.lean) and
[`Abstraction.lean`](../EffectiveTopos/Computability/Abstraction.lean)
provide generic PCA programming, pairing, projections and abstraction.

Generated program indices can be extremely large. The fixed reference S index
and reference compiler are `noncomputable` constants to avoid eager numerical
initialization, while their program syntax and correctness certificates remain
explicit. The native construction also uses classical choice for fixed finite
control enumerations and witnesses from proved existence results. The uniform
numerical compiler and specializer are proved computable.

## Assemblies and tracked maps

An `Assembly p` consists of a carrier and an inhabited set of realizers for each
element. A morphism is an underlying function with an existential uniform
tracker. Equality of morphisms is equality of their underlying functions;
tracker witnesses are not part of that equality.

[`Assemblies.lean`](../EffectiveTopos/Assemblies.lean) exports the category and
its `CategoryTheory.Regular` instance. The main components are:

- [`Basic.lean`](../EffectiveTopos/Assemblies/Basic.lean): tracked functions,
  composition and the characterization of monomorphisms as injective maps.
- [`Limits.lean`](../EffectiveTopos/Assemblies/Limits.lean): terminal objects,
  products, restrictions and pullbacks, with tracked universal maps.
- [`Regular.lean`](../EffectiveTopos/Assemblies/Regular.lean): image factorizations
  and regular epimorphisms. `isRegularEpi_iff_cover` characterizes a cover by a
  uniform program lifting target realizers to preimages.
- [`Partitioned.lean`](../EffectiveTopos/Assemblies/Partitioned.lean): assemblies
  with unique realizers, their projectivity and partitioned covers.

`NativeAssembly` and `ReferenceAssembly` specialize the category to the two
numberings. `Assembly.numericalHomEquiv` identifies numerical assembly maps
with total computable functions.

## Exact/regular completion

`RealizabilityObject p` is a carrier with a symmetric idempotent
realizability-valued relation. Morphisms are saturated, total and single-valued
functional relations. Relations are identified by mutual uniform entailment.

[`ExactCompletion.lean`](../EffectiveTopos/ExactCompletion.lean) exports finite
limits, regularity, effectiveness of internal equivalence relations, and the
fully faithful regular assembly embedding `Assembly.embedding`. Every object
has an effective assembly presentation, and subobjects of embedded assemblies
are again isomorphic to embedded assemblies.

[`ExactCompletion/Universal.lean`](../EffectiveTopos/ExactCompletion/Universal.lean)
proves the exact/regular universal property. A regular functor from assemblies
into any `ExactCategory` extends regularly to the completion. The extension is
unique up to a unique compatible natural isomorphism, and restriction is a
bijection on natural transformations. The interfaces include `extension`,
`extensionEmbeddingIso`, `regularExtensionIso_unique` and
`restrictionNatTransEquiv`.

## Topos structure and numerical objects

[`Topos.lean`](../EffectiveTopos/Topos.lean) exports `NativeEffectiveTopos` and
`ReferenceRealizabilityTopos`, their `ElementaryTopos` instances and their
natural numbers objects.

Finite limits and the subobject classifier use mathlib's categorical interfaces.
[`Topos/CartesianClosed.lean`](../EffectiveTopos/Topos/CartesianClosed.lean)
provides product right adjoints through `MonoidalClosed`.
[`Topos/Classifier.lean`](../EffectiveTopos/Topos/Classifier.lean) represents the
entire subobject presheaf; its universal property applies to arbitrary quotient
contexts. The numerical object satisfies unique recursion into arbitrary topos
objects, packaged by `effectiveNaturalNumbers` and
`referenceEffectiveNaturalNumbers`.

[`Topos/NumericalMeaning.lean`](../EffectiveTopos/Topos/NumericalMeaning.lean)
identifies numerical endomorphisms with total computable functions. Its function
object is the embedded assembly of computable functions realized by program
indices. `numericalHomEquiv`, `computableFunctionObjectIso` and the evaluation
equations express this correspondence.

[`Topos/Comparison.lean`](../EffectiveTopos/Topos/Comparison.lean) constructs
`nativeReferenceEquivalence`. The comparison preserves numerical functions,
exponentials and the classifier through specified isomorphisms.
[`ComparisonNumbers.lean`](../EffectiveTopos/Topos/ComparisonNumbers.lean)
supplies the numerical natural numbers object in the reference construction.

## Internal logic and realizability

[`Topos/Logic.lean`](../EffectiveTopos/Topos/Logic.lean) defines an internal
predicate in context `X` as a subobject of `X`. The Heyting operations interpret
conjunction, disjunction, implication, negation, truth and falsity.
`InternalLogic.Valid P` asserts externally that `P` is the whole context.
`substitute`, `existsAlong` and `allAlong` provide substitution and quantifiers
with their adjunctions. Both quantifiers satisfy Beck–Chevalley substitution;
existential quantification satisfies Frobenius reciprocity.

[`Topos/PowerObjects.lean`](../EffectiveTopos/Topos/PowerObjects.lean) constructs
`powerObject X = Ω^X`, with membership and unique classification of subobjects
of `X × Y`, naturally in arbitrary quotient parameter objects `Y`.

The interpretation retains uniform computational content:

- [`Realizability/LogicPrograms.lean`](../EffectiveTopos/Realizability/LogicPrograms.lean)
  supplies programs for the logical rules. Disjunction is Boolean-tagged;
  implication is realized by application. Universal quantification uses delayed
  application so that an empty fiber imposes no execution requirement.
- [`AssemblyPredicates.lean`](../EffectiveTopos/Realizability/AssemblyPredicates.lean)
  includes the context's realization predicate, retaining the input realizer
  information required for numerical quantification.
- [`Topos/AssemblyLogic.lean`](../EffectiveTopos/Topos/AssemblyLogic.lean) proves
  `contextSubobjectOrderIso`, identifying these predicates with assembly-context
  subobjects. [`LogicAgreement.lean`](../EffectiveTopos/Topos/LogicAgreement.lean)
  proves preservation of connectives, substitution and quantifiers.
- [`QuotientLogic.lean`](../EffectiveTopos/Topos/QuotientLogic.lean) extends the
  comparison to arbitrary quotient contexts by assembly covers.

[`Topos/Principles.lean`](../EffectiveTopos/Topos/Principles.lean) exports the
characteristic logical results. There is an explicit excluded-middle
counterexample. Internal Church's Thesis is proved over the actual numerical
function object, with the formula
`∀ f : N^N, ∃ e : N, ∀ n : N, ∃ fuel : N, simulate(e,fuel,n) = some(f(n))`.
Markov's Principle has an internal decidability premise and is universally
quantified over the full power object `P(N)`. Its conditional schema applies
with arbitrary quotient parameters.

## Rosolini truth values: semidecidable domains and the two presentations of Σ

[`Partiality/Domains.lean`](../EffectiveTopos/Topos/Partiality/Domains.lean)
works with any representation of the subobject classifier. A domain is
admissible when its characteristic map factors through a specified subobject
of Ω. A partial map is an admissible subobject together with an arrow from its
domain; isomorphic spans give equal partial maps. Pullback preserves
admissibility without any assumption about composition.

In the native topos, [`BinaryStreams.lean`](../EffectiveTopos/Topos/Partiality/BinaryStreams.lean)
exhibits the numerically tagged Boolean assembly as the coproduct of two
terminal objects. Its streams form the exponential 2ᴺ.
[`Semidecidable.lean`](../EffectiveTopos/Topos/Partiality/Semidecidable.lean)
defines Σ ↪ Ω as the image of the map sending a stream α to “∃ n, α(n) = true”.
`streamObservation_in_context` identifies this operation with existential
quantification of the evaluation test, including over quotient objects.
`semidecidable_iff_locally_stream` characterizes the classified domains: a
presenting stream may live on a regular cover, not necessarily on the whole
context. Internally decidable domains, including true and false, are admissible.

[`HaltingPresentation.lean`](../EffectiveTopos/Topos/Partiality/HaltingPresentation.lean)
constructs the arrow N × N → Σ by bounded simulation. Conversely, on the cover
of streams with a tracker, a native program searches for a positive bit.
`haltingAtZero_regularEpi` proves that the resulting map N → Σ at input zero
is a regular epimorphism, not merely surjective on global points.

### Dominance and semidecision logic

The [recognizer criterion](../EffectiveTopos/Topos/Partiality/Recognizers.lean)
requires a program to return a realizer of the domain element. Thus the
recognizer for a smaller domain can run on the output of the recognizer for
the larger domain. [Rosolini dominance](../EffectiveTopos/Topos/Partiality/RosoliniDominance.lean)
descends this composition law from assemblies to every quotient context.
[Semidecision logic](../EffectiveTopos/Topos/Partiality/SemidecidableLogic.lean)
proves finite intersections and unions and numerical existential quantification
by fair bounded simulation. Applying the existing internal Markov theorem to
stream observation proves [double-negation stability](../EffectiveTopos/Topos/Partiality/BitDecisions.lean).
These results do not make
semidecidable predicates decidable: the
[diagonal halting example](../EffectiveTopos/Topos/Partiality/HaltingSeparation.lean)
is not decidable and its negation is not semidecidable.

### The partial-map classifier and lifting

In the [power-object construction](../EffectiveTopos/Topos/Partiality/PartialSingletons.lean),
a partial element is a subsingleton subset. Its support is the existential
image of membership. Requiring its support to factor through Σ gives LΣY.
The [classifier bijection](../EffectiveTopos/Topos/Partiality/PartialMapClassifier.lean)
is natural in the parameter: pulling back the singleton inclusion Y → LΣY
recovers both the domain and the value of the original span. The
[lift of 1](../EffectiveTopos/Topos/Partiality/LiftDomains.lean) is Σ, and the
empty graph gives the nowhere-defined map. The [lifting monad](../EffectiveTopos/Topos/Partiality/Lifting.lean)
composes spans by pullback; its [strength](../EffectiveTopos/Topos/Partiality/Strength.lean)
pairs a total parameter with the result without changing the domain. The
[coherence equations](../EffectiveTopos/Topos/Partiality/StrongMonad.lean) package
naturality, the product unit and associator, and compatibility with return and multiplication.

### Numerical meaning and change of numbering

[`numericalPartialEquiv`](../EffectiveTopos/Topos/Partiality/NumericalPartiality.lean)
identifies N → LΣN with partial recursive functions, including divergence.
Its total-map and bind equations agree with the existing numerical semantics
and ordinary partial-function composition. The universal evaluator has the
native halting predicate as its domain; every numerical partial arrow is obtained
by fixing one program index. The
[comparison of lifts](../EffectiveTopos/Topos/Partiality/Comparison.lean)
preserves the unit and multiplication, and the
[reference presentation](../EffectiveTopos/Topos/Partiality/ReferenceHalting.lean)
identifies the transported mono in the reference Ω with the image of Kleene
application at zero. The [reference numerical correspondence](../EffectiveTopos/Topos/Partiality/ReferenceNumerical.lean)
evaluates translated programs on the canonical reference numerals. Translations
preserve partial results, not literal codes.

## Global sections, separated objects and sheaves

[`Topos/GlobalGeometry.lean`](../EffectiveTopos/Topos/GlobalGeometry.lean) exports
the global sections functor `Γ = Hom(1,-)`, the fully faithful constant-object
functor `∇`, and `globalAdjunction : Γ ⊣ ∇`. Global sections preserves limits
and lifts through regular epimorphisms. The unit `X → ∇ΓX` is bijective on
global sections; the counit is an isomorphism.

[`DoubleNegationTopology.lean`](../EffectiveTopos/Topos/DoubleNegationTopology.lean)
constructs the double-negation nucleus and the truth-value endomorphism that
classifies closure. A monomorphism is dense exactly when every global point
of its target lifts through it.

Separated objects and sheaves are defined by uniqueness and unique existence
of extensions, respectively, along double-negation dense monomorphisms:

- An object is separated exactly when its unit is monic, or equivalently when
  it is isomorphic to an embedded assembly. These are also precisely the
  subobjects of constant objects.
- An object is a sheaf exactly when its unit is an isomorphism, or equivalently
  when it is isomorphic to a constant object.

[`SheafComparison.lean`](../EffectiveTopos/Topos/SheafComparison.lean) packages
these results as `assembliesSeparatedEquivalence` and `setsSheavesEquivalence`.
[`Sheafification.lean`](../EffectiveTopos/Topos/Sheafification.lean) constructs
the left exact reflector `∇Γ` and the adjunction to the full-subcategory
inclusion.

The numerical object gives a concrete distinction between the two subcategories:
it is separated and is not a sheaf. Its dense embedding into the constant object
on its carrier is bijective on global sections but is not an isomorphism.
See [`ConstantObjectCounterexample.lean`](../EffectiveTopos/Topos/ConstantObjectCounterexample.lean).

## Checked examples

Example modules are included in the default build. Useful starting points are
[`Topos/Examples.lean`](../EffectiveTopos/Topos/Examples.lean),
[`NumericalExamples.lean`](../EffectiveTopos/Topos/NumericalExamples.lean),
[`LogicExamples.lean`](../EffectiveTopos/Topos/LogicExamples.lean),
[`PrinciplesExamples.lean`](../EffectiveTopos/Topos/PrinciplesExamples.lean)
and [`GlobalGeometryExamples.lean`](../EffectiveTopos/Topos/GlobalGeometryExamples.lean).
The [axiom audit](../scripts/AxiomAudit.lean) checks the foundational dependencies
of the principal constructions and preservation proofs.
