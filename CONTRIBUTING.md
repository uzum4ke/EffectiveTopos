# Contributing

Issues and pull requests for corrections, examples, documentation and extensions
of the formalization are welcome.

## Development setup

Follow the [README](README.md#getting-started) to install the pinned toolchain
and dependencies. The [architecture guide](docs/architecture.md) explains the
source layout and the interfaces between computation, assemblies, the exact
completion and the topos.

Before submitting a change, run:

```sh
lake build
lake env lean scripts/AxiomAudit.lean
```

These are also the build and proof-dependency checks used by CI.

## Changes to the formalization

Keep proofs and definitions in the existing mathematical namespaces. Prefer
generic PCA results when the argument does not depend on the numerical model.
Use the native/reference comparison interfaces when a result depends on the
choice of program numbering.

Document the mathematical statement and the relevant uniform tracker or
universal property. For a new public interface, include a checked usage example
in an appropriate example module and update the entry-point imports as needed.
Add principal results to [scripts/AxiomAudit.lean](scripts/AxiomAudit.lean) so
that their transitive axiom dependencies are checked.

The audit permits `propext`, `Classical.choice` and `Quot.sound`. It rejects
proof admissions and additional axioms. Internal logical statements use the
realizability and subobject interfaces described in the architecture guide.

## Dependencies and attribution

Keep toolchain or mathlib upgrades separate from unrelated mathematical changes
so that compatibility changes can be reviewed together. Retain the attribution
and license notice for code adapted from the vendored register-machine frontend.
