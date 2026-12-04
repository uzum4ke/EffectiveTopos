# EffectiveTopos

A Lean 4 formalization of Hyland's effective topos, starting from an explicit
model of computation and developing its categorical structure and internal logic.
The construction passes through Kleene's first partial combinatory algebra,
assemblies, and their exact/regular completion.

The library includes proofs of:

- Universality, specialization and the PCA laws for finite-table Post–Turing
  machines, with computable translations to and from a reference numbering of
  partial-recursive functions.
- Regularity of assemblies and the universal property of their exact/regular
  completion.
- Finite limits, exponentials, a subobject classifier and a natural numbers object.
- The correspondence between numerical morphisms and total computable functions,
  and equivalence of the native and reference topos constructions.
- Internal intuitionistic logic, quantifiers, power objects, failure of excluded
  middle, internal Church's Thesis and Markov's Principle.
- The Rosolini dominance Σ ↪ Ω, its partial-map classifier and strong lifting
  monad. Numerical partial maps correspond to partial recursive functions.
- Global sections and constant objects, the adjunction `Γ ⊣ ∇`, and the
  equivalences of sets with double-negation sheaves and assemblies with
  double-negation separated objects.

Most categorical constructions work over an arbitrary partial combinatory
algebra. The numerical computability results use the verified machine numbering.
See the [architecture guide](docs/architecture.md) for the mathematical
conventions, main interfaces and source organization.

## Getting started

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager,
and Git. Then run:

```sh
git clone https://github.com/uzum4ke/EffectiveTopos.git
cd EffectiveTopos
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
```

The Lean version is pinned in [lean-toolchain](lean-toolchain); mathlib and its
dependencies are pinned in [lake-manifest.json](lake-manifest.json). Elan selects
the project's toolchain when commands are run from this directory.
`lake exe cache get` downloads precompiled mathlib dependencies.

The default build checks the library and its example modules. The axiom audit
checks transitive dependencies of the principal constructions, allowing only
`propext`, `Classical.choice` and `Quot.sound`. It rejects proof admissions and
additional axioms. Both checks run in [CI](.github/workflows/lean_action_ci.yml).

On pushes, CI also generates the Lean API reference and attaches it to the
workflow run as the `github-pages` artifact. No website is required for this
check. To publish the reference, select **GitHub Actions** under **Settings →
Pages → Build and deployment → Source**. The next push to the default branch
publishes the API index at the root of the Pages site.

## Using the library

Import `EffectiveTopos.Topos` for the topos, its internal logic and global geometry:

```lean
import EffectiveTopos.Topos

open EffectiveTopos CategoryTheory CategoryTheory.Limits

noncomputable section

example : ElementaryTopos NativeEffectiveTopos.{0} := inferInstance

example (X : NativeEffectiveTopos.{0}) : HeytingAlgebra (Subobject X) :=
  inferInstance

example : NativeEffectiveTopos.{0} ≌ ReferenceRealizabilityTopos.{0} :=
  nativeReferenceEquivalence

end
```

`import EffectiveTopos` also imports the checked examples. For narrower imports,
use the entry points below.

| Import | Contents |
| --- | --- |
| `EffectiveTopos.Computability.TuringMachine` | Finite transition tables, binary input/output and execution semantics |
| `EffectiveTopos.Computability.TuringMachine.Compiler.Complete` | Verified native compiler, universality, specialization and PCA |
| `EffectiveTopos.Assemblies` | Assemblies, tracked functions and regularity |
| `EffectiveTopos.ExactCompletion` | Exact/regular completion and its universal property |
| `EffectiveTopos.Topos` | Topos structure, numerical objects, comparison, logic and global geometry |
| `EffectiveTopos.Topos.Logic` | Subobject logic, substitution, quantifiers and power objects |
| `EffectiveTopos.Topos.Principles` | Non-Booleanity, internal Church's Thesis and Markov's Principle |
| `EffectiveTopos.Topos.Partiality` | Semidecidability, Rosolini dominance, lifting and numerical partial maps |
| `EffectiveTopos.Topos.GlobalGeometry` | Global sections, constant objects, separated objects and sheafification |

To use this repository as a dependency of another Lake project, add the following
to that project's `lakefile.toml`, replacing `<commit>` with the revision you want
to use:

```toml
[[require]]
name = "EffectiveTopos"
git = "https://github.com/uzum4ke/EffectiveTopos.git"
rev = "<commit>"
```

Use compatible Lean and mathlib versions, then run `lake update` in the consuming
project to resolve the new dependency.

## Conventions and foundations

`NativeEffectiveTopos` uses programs in the finite-table machine model.
`ReferenceRealizabilityTopos` uses the reference partial-recursive numbering.
`nativeReferenceEquivalence` relates them and preserves the specified categorical
and numerical structure.

The formalization uses a classical ambient metatheory. Its internal propositions
are subobjects with a Heyting algebra structure; realizability entailments
require a single program that works uniformly throughout the context. The use
of ambient classical choice does not assume internal excluded middle or choice.

Generic topos constructions allow carrier universes at least as large as the
realizer universe. Numerical objects use universe lifts so that the results
remain available in larger carrier universes.

The bounded machine interpreter is executable. Generated Gödel indices can be
very large, and some closed program constants are marked `noncomputable` to
avoid eager numerical initialization. Their syntax and semantic correctness
remain specified and proved. More detail is in the
[computation section of the architecture guide](docs/architecture.md#computation-and-program-indices).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the build checks, source layout and
guidance on examples and documentation. Issues and pull requests are welcome.

## License

The project's original code and documentation are available under the
[MIT license](LICENSE). The vendored register-machine frontend retains its
separate [Beer-Ware license notice](EffectiveTopos/Vendor/Register/LICENSE).

## Attribution and references

The register-machine frontend in [EffectiveTopos/Vendor/Register](EffectiveTopos/Vendor/Register)
is adapted from
[alexeyev/markov-normal-algorithms-lean](https://github.com/alexeyev/markov-normal-algorithms-lean/tree/46d619c05137df97f1f249c68753e7c14181f06d).
Its attribution and Beer-Ware license are retained in
[the vendor license notice](EffectiveTopos/Vendor/Register/LICENSE).

- J. van Oosten, *Realizability: An Introduction to its Categorical Side*,
  Studies in Logic and the Foundations of Mathematics 152, Elsevier, 2008.
  [Introduction and contents](https://webspace.science.uu.nl/~ooste110/boekbegin.pdf).
- J. van Oosten, [*Topos Theory*, lecture notes](https://www.staff.science.uu.nl/~ooste110/syllabi/toposmoeder.pdf).
- M. Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*,
  ITP 2019, 12:1–12:17. [Publication](https://doi.org/10.4230/LIPIcs.ITP.2019.12).
- [Mathlib's Post–Turing machine semantics](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Computability/TuringMachine/PostTuringMachine.lean).
