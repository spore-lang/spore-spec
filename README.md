# Spore Spec

**English** · [简体中文](README.zh-CN.md)

This repository maintains the **Spore language specification**, formal Agda models of the core calculus and runtime semantics, and the implementation-neutral conformance suite (`spore-spec` and `spore-conform`).

**You do not need Agda to write, check, or run Spore programs.** Programs, specifications, and proofs are written together in Spore and checked directly by the [Spore compiler](https://github.com/spore-lang/spore). This repository uses [Agda](proofs/README.md) to study the language itself—for example, proving consistency of the pure core model.

## Authoritative Scope and Entry Points

| Source | Authoritative scope |
| --- | --- |
| [Concrete Syntax](spec/syntax.md) | Lexical rules, syntax prose, and cross-implementation structure notes |
| [Ohm Grammar](spec/grammar/spore.ohm) | Source acceptance and rejection (`Spore` grammar, entry `Module`) |
| [Grammar Prelude](spec/grammar/prelude.sp) | Preloaded overloads (`add` / `multiply` / `same`) and default operator associativity |
| [Structural Dimensions](spec/dimensions.md) | Dimension expressions, boundary bindings, and partial application contracts |
| [Cartesian Composition and Glue](spec/glue.md) | Local equivalences, universe composition, and computation rules for type paths |
| [Semantics](spec/semantics.md) | Static validity (`S-*`), dynamic behavior (`D-*`), and cross-layer properties |
| [Rule Registry](spec/rules.toml) | Machine-readable index of rule IDs (`G-*` / `S-*` / `D-*` / `C-*`), layers, statuses (`checked` / `documented`), single-sentence `summary`, and doc anchors (`doc`); schema in [rules.schema.json](spec/conformance/schema/rules.schema.json), checked by `spore-spec check` |
| [Core Contracts](spec/contracts/) | Signature stubs for `builtin`, `numeric`, and `task` referenced by the semantics |
| [Conformance Suite](spec/conformance/README.md) | Test cases, observation matching rules, schemas, and the `spore-conform` protocol |
| [Semantic Models and Agda Proofs](proofs/README.md) | Pure-core consistency, purity isolation, task cleanup, and cubical models |
| [Syntax Bridge](syntax/README.md) | Ohm CST projection, declaration header checks, and structure/unfolding oracle |

> **Language note:** Detailed normative prose in [`spec/*.md`](spec/semantics.md) is currently maintained in Simplified Chinese (see [README.zh-CN.md](README.zh-CN.md) for the Chinese index). The [Ohm grammar](spec/grammar/spore.ohm), [core contracts](spec/contracts/), [conformance cases](spec/conformance/cases/), and [Agda models](proofs/) are self-contained and directly inspectable.

Disagreements among specification prose, conformance cases, and compiler observations follow the [triage workflow](spec/conformance/README.md#证据分诊与特殊上下文). A rule marked `checked` is backed by conformance cases; a rule marked `documented` allows an implementation to report `unknown`.

## Specification Versioning

Specification releases use Git tags. Minor tags (`v0.1`) stay pinned to their release commit, while major tags (`v0`, `v1`) track the latest minor release in that major series.

- During `v0`, implementations pin an exact minor tag such as `v0.1` and upgrade manually.
- Starting at `v1`, minor versions contain compatible correctness fixes only; new features and breaking changes bump the major tag.

## Local Checks

Requires Python 3.12+, `uv`, `mise`, and Node.js (plus Agda 2.9.0 via `mise` when running `test:proofs`):

```bash
mise install
mise run setup
mise run test
mise run check
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow and PR requirements.
