# EffectiveTopos

An ongoing Lean construction of Hyland's effective topos from an explicit model
of computation, through Kleene's first partial combinatory algebra and assemblies.

## Milestone 1: finite-table Post-Turing machines

Implemented in [`TuringMachine.lean`](EffectiveTopos/Computability/TuringMachine.lean),
in the namespace `EffectiveTopos.Computability.TuringMachine`.

- The alphabet has three symbols: blank, zero, and one.
- A program stores a finite vector of transition rows, with states
  `Fin (extraStates + 1)` and initial state zero. Each row has one entry per
  symbol. An entry either halts or gives a next state and a primitive action:
  write a symbol, move left, or move right.
- The tape and single-step semantics reuse mathlib's `Turing.TM0`, so the tape
  extends in both directions and is blank outside a finite region.
- Input uses least-significant-bit-first binary, starting under the head, with
  zero represented by the empty word. At termination, output is the binary word
  from the current head to the first blank on its right. The left side and any
  symbols after that blank are ignored. `decodeSymbols_encodeNat` proves the
  encoding round trip.

`Program.runNat fuel input` executes a program and returns `some output` only
when it has halted. The budget counts successful transitions; checking whether
the current configuration is terminal does not consume a transition. Thus zero
fuel recognizes immediate halting. A result of `none` means budget exhaustion,
not a decision that the machine diverges.

The central correctness results are:

- `Program.run_eq_some_iff`: a returned final configuration is reached in at
  most `fuel` transitions, and every such terminal configuration is returned.
- `Program.halts_iff_exists_runNat`: an output is found at some finite budget
  exactly when a finite halting run produces it.
- `Program.eval_eq_mathlib`: the number-valued partial semantics agrees with
  decoding mathlib's tape-valued TM0 evaluator.
- `Program.halts_unique` and `Program.runNat_mono`: outputs are unique, and
  increasing a successful execution's budget preserves its result.
- `Program.eval_eq_none_iff`: the partial computation diverges exactly when
  every finite budget is exhausted.

The generic execution proofs are in
[`Execution.lean`](EffectiveTopos/Computability/Execution.lean).
[`Examples.lean`](EffectiveTopos/Computability/TuringMachine/Examples.lean)
checks immediate halting, fuel boundaries, binary input/output, both directions
of tape movement, and persistent writes. It also proves that a right-moving
machine diverges on every input. The examples are checked by the default build.

## Milestones 2-4: computability, specialization, and K1

The finite-table machine model and the reference partial-recursive numbering
are connected by verified computable translations in both directions, preserving
complete partial values and divergence. Native universality, native s-m-n, and
the native K1 PCA laws are unconditional. The reference evaluator and staged
K/S programs have explicit syntax and verified complete partial semantics.

| Component | Implementation and proved results |
| --- | --- |
| Program and configuration coding | [`Encoding.lean`](EffectiveTopos/Computability/TuringMachine/Encoding.lean): explicit list descriptions with natural state targets, exact program/configuration round trips, injectivity of program coding, and canonicalization of trailing tape blanks. Decoding normalizes redundant descriptions: missing rows halt, excess rows are ignored, and state targets are reduced modulo the declared state count. |
| Coded interpretation | [`Universal.lean`](EffectiveTopos/Computability/TuringMachine/Universal.lean): execution on natural-number configuration codes, uniform bounded simulation, agreement with finite halting runs and partial evaluation, and rejection of invalid program codes. |
| Uniform computability of interpretation | [`Description.lean`](EffectiveTopos/Computability/TuringMachine/Description.lean): `simulate_primrec` proves primitive recursiveness jointly in the program, budget and input; `universal_partrec` proves joint partial recursiveness. The raw interpreter preserves full native partial evaluation, with the same binary I/O convention. |
| Reference s-m-n | [`Numbering.lean`](EffectiveTopos/Computability/Kleene/Numbering.lean): an executable primitive-recursive specializer for mathlib's `Nat.Partrec.Code`, with equality of partial evaluations, including divergence. [`SpecializerCode.lean`](EffectiveTopos/Computability/Kleene/SpecializerCode.lean) supplies a literal program computing that specializer. |
| Machine-to-reference comparison | [`ToPartrec.lean`](EffectiveTopos/Computability/TuringMachine/ToPartrec.lean) proves partial recursiveness for each machine. [`ReferenceCode.lean`](EffectiveTopos/Computability/TuringMachine/ReferenceCode.lean) supplies explicit interpreter syntax and a primitive-recursive specializer producing reference indices, preserving full partial evaluations. |
| Finite-control compilation | [`FiniteControl.lean`](EffectiveTopos/Computability/TuringMachine/FiniteControl.lean): an explicit control enumeration produces a literal transition table, preserving individual steps and complete partial evaluation. Finite-state and finite-support TM0 machines, and finite-support TM1 machines over the fixed alphabet, admit such packings. The generic finite-support enumeration uses classical choice; it does not perform alphabet or I/O conversion. |
| Explicit reference K program | [`ConstantCode.lean`](EffectiveTopos/Computability/Kleene/ConstantCode.lean): a literal program computing the index of a constant program, with a correctness proof. |
| Reference first Kleene algebra | [`Algebra.lean`](EffectiveTopos/Computability/Kleene/Algebra.lean): all K/S equations and definedness laws, with S fixed to the exact index of the program generator in [`SCode.lean`](EffectiveTopos/Computability/Kleene/SCode.lean). [`UniversalCode.lean`](EffectiveTopos/Computability/Kleene/UniversalCode.lean) supplies its evaluator syntax. Neither reference combinator is selected by choice. |
| Generic PCA programming | [`Combinators.lean`](EffectiveTopos/Computability/Combinators.lean): identity, composition, Boolean selection, pairs and projections, and bracket abstraction with correctness for partial computations. |
| Native construction | [`Compiler/Complete.lean`](EffectiveTopos/Computability/TuringMachine/Compiler/Complete.lean) proves `reverseCompilerExists`, `native_universal`, `native_smn`, and `native_pca`. A fixed finite register interpreter is compiled through verified counter operations onto the original three-symbol tape; a primitive-recursive literal loader supplies its index and preserves binary I/O. No compiler hypothesis remains. |

The native compiler is in
[`Compiler/`](EffectiveTopos/Computability/TuringMachine/Compiler/).
Its binary input and output conversions, unary register operations, whole-program
simulation, finite-control packing, and literal prefix generation are proved
separately and composed with full partial-evaluation theorems. The generic
finite-control enumeration uses classical choice for one fixed table; the
uniform numerical index loader is primitive recursive.

The register frontend is adapted from
[alexeyev/markov-normal-algorithms-lean](https://github.com/alexeyev/markov-normal-algorithms-lean/tree/46d619c05137df97f1f249c68753e7c14181f06d),
commit `46d619c05137df97f1f249c68753e7c14181f06d`.
The source attribution and retained Beer-Ware license are in
[`Vendor/Register/LICENSE`](EffectiveTopos/Vendor/Register/LICENSE).
The local adaptations update imports, module declarations, and Lean compatibility.

The reference evaluator syntax is extracted from closed computability derivations
by [`Reify.lean`](EffectiveTopos/Computability/Kleene/Reify.lean). Each generated
component has a kernel-checked semantic certificate; unsupported derivations
fail. No computation, compiler, or PCA laws are postulated.

Program generators are executable, but the resulting closed Gödel indices can
be enormous. The fixed reference S index and reference compiler are marked
`noncomputable` to suppress eager numerical initialization when importing their
modules. Their definitions still specify the exact generated syntax, and the
compiler is proved primitive recursive. The native algebra also uses classical
choice for finite-control enumeration and witnesses from proved existence results.

[`Computability/Examples.lean`](EffectiveTopos/Computability/Examples.lean)
checks the executable encoders, coded interpreter, specialization and explicit
K program, as well as the reference PCA, finite-control packing, uniform
simulation theorems and derived combinator laws.
[`Compiler/Examples.lean`](EffectiveTopos/Computability/TuringMachine/Compiler/Examples.lean)
adds tape-level copy/comparison checks and literal prefix fuel-boundary checks.
All 47 executable checks are part of the default build. The literal specializer's
correctness is proved for all inputs; its arithmetic interpreter can be too slow for practical execution
on large Gödel indices.

## Build

Use the Lean toolchain pinned in `lean-toolchain`, then run:

```sh
lake exe cache get
lake build
```

Import `EffectiveTopos` to use the library. Assemblies and exact completion
are the next stages after the completed computation-model bridge.

## References

- Mathlib's [Post-Turing machine semantics](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Computability/TuringMachine/PostTuringMachine.lean).
- J. van Oosten, *Realizability: An Introduction to its Categorical Side*,
  Studies in Logic and the Foundations of Mathematics 152, Elsevier, 2008.
  [Author's introduction and contents](https://webspace.science.uu.nl/~ooste110/boekbegin.pdf).
- M. Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*,
  ITP 2019, 12:1-12:17. [Publication](https://doi.org/10.4230/LIPIcs.ITP.2019.12).
