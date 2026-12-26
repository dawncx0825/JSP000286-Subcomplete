# Lean 4 workspace for JSP-000286

The target formalization is pending. The current default target, [AuditInput](AuditInput.lean), checks the external result used in Section 2 of the [paper](../paper/subcomplete.pdf). It imports only `Erdos343`, prints the upstream statement and definitions, and typechecks an expanded version of the implication. No challenge file is imported.

## Pinned input

- Lean 4.34.1, as specified by [lean-toolchain](lean-toolchain).
- [Peilin Liu, PositiveDensity343](https://github.com/peilinliu66-dev/erdos-343-positive-density/tree/7175f38aa36af3f65aeb5820e2f6103af5031147), commit `7175f38aa36af3f65aeb5820e2f6103af5031147`. See [the mathematical theorem](https://github.com/peilinliu66-dev/number-theory-notes/blob/d05220fb207ce52c68b4c1e196f8db9699ceee5d/JSP-000285.tex) and [the submitted evidence](https://github.com/TheJustinSunPrize/awards/pull/5941). The upstream source is fetched as a git dependency. No upstream source has been vendored.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and transitive dependencies are locked by [lake-manifest.json](lake-manifest.json).

## Reproduction

With git and elan installed, start from this directory in a fresh checkout. Run the following in bash. The cache command fetches the Mathlib imports used upstream.

```bash
lean --version
lake --version
lake exe cache get Mathlib.Combinatorics.Additive.ErdosGinzburgZiv Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Algebra.Order.Archimedean.Real.Basic
lake build
lake build PositiveDensity343/Erdos343
lake env lean AuditInput.lean
lake env leanchecker -v Common Block EGZ Pair OrderCut Boost Seed Split Extension DenseScale Main Erdos343 Corollaries AuditInput
```

The recorded local build used an isolated copy of the pinned dependency checkouts and a warmed Mathlib cache. See the [versions](evidence/versions.txt), [build](evidence/build.txt), [type and axiom output](evidence/check.txt) and [kernel replay](evidence/replay.txt). The queried declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Replay covers the listed modules. It does not replay all Mathlib modules from scratch.

## Remaining targets

The intended set-based statements follow [Erdős 344 in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/344.lean). The [count](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Data/Set/CountUpTo.lean#L31-L32) excludes zero. [Subcompleteness](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean#L40-L61) uses finite subsets of elements. The upstream theorem instead uses distinct indices and permits repeated values.

The transfer in Lemma 3, the growth criterion, bounded-loss theorem, both Formal Conjectures conclusions and the divergent-loss construction have mathematical proofs in the paper. They have no Lean declarations in this release.
