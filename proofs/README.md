# Agda Models and Proofs for Spore

**English** · [简体中文](README.zh-CN.md)

This directory uses Agda to study Spore's metatheory and runtime semantics—for example, [Consistency.agda](Consistency.agda) proves that the empty type has no inhabitant in an empty context of the pure core model. **User-written proofs in `.sp` files are checked directly by the Spore compiler; they are never translated to Agda.**

> **Detailed guide:** For the complete module-by-module and lemma-by-lemma walkthrough (currently maintained in Simplified Chinese), see [proofs/README.zh-CN.md](README.zh-CN.md) and [Cartesian/README.md](Cartesian/README.md).

## Running the Proofs

The models and proofs in this directory are checked with Agda 2.9.0:

```sh
mise run test:proofs
```

As configured in [mise.toml](../mise.toml), every entry point is checked from clean temporary copies using `--safe`, `--no-libraries`, `--warning=error`, and `--ignore-interfaces`, verifying that every `.agda` file in `proofs/` is compiled under at least one entry point.

## Entry Points

Five entry points are checked independently from source:

- **[Everything.agda](Everything.agda)** (`--without-K`) — Plain type-theory entry covering pure core consistency ([Consistency.agda](Consistency.agda)), arithmetic models (`Arithmetic/`), erasure (`Erasure/`), inference (`Inference/`), universe levels, platform contracts (`Platform/`), purity (`Purity/`), task cancellation and cleanup (`Task/`), views (`Views/`), observation replay predicates ([Replay.agda](Replay.agda)), and [Cartesian/Products.agda](Cartesian/Products.agda).
- **[Cubical/Everything.agda](Cubical/Everything.agda)** (`--cubical=no-glue`) — Paths, Kan transport, identity bridging, and pure task transport.
- **[Cubical/Reference.agda](Cubical/Reference.agda)** (`--cubical=compatible` for shared heap, `--cubical` locally) — Shared-heap `Ref` filling and negation transport.
- **[Cubical/Glue.agda](Cubical/Glue.agda)** (`--cubical` locally) — General `Glue` transport computation paths, `Equiv` ↔ `Path` round-trips, and `Path.to_id` coherence.
- **[Cubical/Diagrams.agda](Cubical/Diagrams.agda)** (`--cubical=compatible` for shared dependencies, `--two-level` locally) — Dependent runtime arrows in a single universe ([Cartesian/README.md](Cartesian/README.md)), open-term filling, closure machines, univalence coherence, two-run isolation, and counterexamples ([Cubical/Guarded.agda](Cubical/Guarded.agda), [Cubical/Probes.agda](Cubical/Probes.agda)).

> [Replay.agda](Replay.agda) is also imported by external compiler observation replay checks (`open import Replay`) without depending on any specific compiler implementation.

## Key Models at a Glance

| Area | Modules | What is proved in the model |
| --- | --- | --- |
| Core consistency | [Consistency.agda](Consistency.agda) | No term of the empty type exists in the empty context of the pure core |
| `Ref` aliasing & transport | [Purity/Reference.agda](Purity/Reference.agda), [Purity/ReferencePath.agda](Purity/ReferencePath.agda), [Cubical/Reference.agda](Cubical/Reference.agda) | `Ref` transport preserves slots; reads/writes convert through `Equiv` and preserve aliases across `Path.to_id` |
| Task cancellation & cleanup | [Task/Cancellation.agda](Task/Cancellation.agda), [Task/Pending.agda](Task/Pending.agda), [Task/CleanupDriver.agda](Task/CleanupDriver.agda) | `zero-leaks` pairs acquisitions with cleanups; `AlreadyCompleted` releases resources; pending replies stay isolated from cleanup tickets |
| Arithmetic & numeric models | [Arithmetic/DirectedRounding.agda](Arithmetic/DirectedRounding.agda), [Arithmetic/MachineInt.agda](Arithmetic/MachineInt.agda), [Arithmetic/Rational.agda](Arithmetic/Rational.agda) | Tightest outward float rounding bounds (excluding NaN), bounded saturating/wrapping/checked integer ops, and exact rational quotient laws |
| Unfolding, opacity & inference | [Inference/Unfolding.agda](Inference/Unfolding.agda), [Inference/Opacity.agda](Inference/Opacity.agda), [Inference/Conversion.agda](Inference/Conversion.agda) | Module opacity prevents leaking non-`open` definitions across aliases; conversion bounds and Rust-checked call replay |
| Erasure & evaluation order | [Erasure/Guarded.agda](Erasure/Guarded.agda), [Evidence/Tuple.agda](Evidence/Tuple.agda) | Guarded match evidence erasure preserves request order and final state; strict left-to-right tuple evaluation |
| Cartesian & Cubical models | [Cartesian/Glue.agda](Cartesian/Glue.agda), [Cubical/Glue.agda](Cubical/Glue.agda), [Cubical/Identity.agda](Cubical/Identity.agda) | `Path.funext` / `Path.pointwise` round-trips, Cartesian filling derivations, and `Glue` computation on De Morgan cubes |

## Verification Scope and Trust Boundaries

- **Model-level proofs only:** Passing `mise run test:proofs` proves properties of the Agda models, **not** end-to-end soundness of the Rust compiler, interpreter, or native Cranelift runtime. Conformance replay (`Replay.agda`) checks selected observations from the implementation, not all inputs.
- **Host contract assumptions:** Task cleanup (`zero-leaks`), process reaping, and instance isolation assume the host reports accurate outcomes and completes cleanup requests; forced OS process termination is outside the model.
- **Open metatheory items:** Full Kan structure and naturality for Cartesian `Glue`, arbitrary source-level runtime recursion translation, and transporting `Ref` along arbitrary univalent type paths remain outside the current proofs.
- **Full lemma index:** See [proofs/README.zh-CN.md](README.zh-CN.md) for the full list of theorems, counterexamples, and per-module boundaries.
