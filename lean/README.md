# Lean 4 proof of Erdős 344 · JSP-000286

Xiru An (@dawncx0825), with OpenAI Codex assistance. This directory contains the proof of the original question, the square-root-two endpoint, both parts of Corollary 2 and the enumeration criterion in Theorem 1 of [Sharp growth bounds for subcomplete sets](../paper/subcomplete.pdf). Section 4 of the paper, including the classification for irrational slopes, is outside this formalization.

## Public statements

The entry point is [JSP286.lean](JSP286.lean). [Check.lean](Check.lean) imports just that module. It prints the definitions and theorem types, typechecks four examples with the counting and subset-sum predicates expanded, and reports the axiom dependencies of 21 declarations.

| Statement | Declaration | Proof |
| --- | --- | --- |
| One positive absolute coefficient works for every set | `Erdos344.erdos_344` | [Erdos344](JSP286/Erdos344.lean#L85-L90) |
| Coefficient $\sqrt 2$ | `Erdos344.erdos_344.variants.sqrt_two` | [Erdos344](JSP286/Erdos344.lean#L78-L83) |
| Every fixed nonnegative additive loss | `JSP286.bounded_loss` | [Erdos344](JSP286/Erdos344.lean#L58-L72) |
| Every loss tending to infinity admits an infinite counterexample with arbitrarily late gaps of any length | `JSP286.divergent_loss` | [Negative](JSP286/Negative.lean) |
| Such gaps preclude an infinite progression | `JSP286.not_subcomplete_of_gaps` | [Negative](JSP286/Negative.lean#L18-L32) |
| Necessary and sufficient condition on enumeration bounds | `JSP286.criterion` | [Criterion](JSP286/Criterion.lean#L36-L51) |
| Failure of that test permits arbitrarily late gaps of any length | `JSP286.criterion_gaps` | [Criterion](JSP286/Criterion.lean#L19-L32) |

The exact original statements are taken from [Formal Conjectures, revision 685248b](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/344.lean#L57-L74). [Defs](JSP286/Defs.lean) uses the same [positive count](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Data/Set/CountUpTo.lean#L31-L32) and [subset-sum definitions](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean#L40-L61). Copyright 2025–2026 The Formal Conjectures Authors, [Apache 2.0](LICENSE-FC). The interfaces are restated locally with changed imports and comments. No conjecture file is imported.

The count is the cardinality in $[1,N]$ even if $0\in A$. Each finite set of summands may be empty and has no repetitions. The start and positive step are chosen before the universal quantifier over progression indices. Naturals in the square roots and inequalities are coerced to the reals. All bounds on the counting function need only hold eventually. The original theorem chooses $\sqrt 2$ before quantifying over the set.

## Proof map

1. [Erdos344](JSP286/Erdos344.lean) enumerates the positive elements from rank zero and applies the count at $a(n)-1$. With $L=\lceil C\rceil$ this yields $2a(n)\le(n+L)^2+2$ eventually. [Positive](JSP286/Positive.lean) absorbs the linear term in a comparison sequence and passes from sums of indices back to sums of elements by injectivity.
2. The positive input is [Peilin Liu's Theorem 1](https://github.com/peilinliu66-dev/number-theory-notes/blob/d05220fb207ce52c68b4c1e196f8db9699ceee5d/JSP-000285.tex). The proof calls [SmallDensity.progression_of_dense](https://github.com/peilinliu66-dev/erdos-343-positive-density/blob/7175f38aa36af3f65aeb5820e2f6103af5031147/Main.lean#L16-L21), the integer interface underlying [Erdos343.erdos_343_eventually](https://github.com/peilinliu66-dev/erdos-343-positive-density/blob/7175f38aa36af3f65aeb5820e2f6103af5031147/Erdos343.lean#L15-L43). At each sufficiently large scale $X$ it suffices to exhibit a finite set of indices with $X\le K$ times its cardinality. Equal values at distinct indices count separately. The external source remains a pinned dependency.
3. [Sparse](JSP286/Sparse.lean) bounds sums of consecutive differences on alternate ranks to get the required witnesses. [Crossing](JSP286/Crossing.lean) simplifies the repeated-crossing case of Lemma 4. One retained term pays for the three comparison terms in each disjoint triple. The two other terms supply a bounded positive difference.
4. [Transfer](JSP286/Transfer.lean) proves Lemma 3 by switching endpoints on a common finite support and correcting residues with a finite reserve. It chooses one segment for the infinite extension. This is the pairing method of [Folkman](https://doi.org/10.4153/CJM-1966-065-2) in the form of [Guo, Lemmas 2.1 and 2.3](https://arxiv.org/pdf/2612.09355v2).
5. [Negative](JSP286/Negative.lean) is independent of Liu. Its only import is [Defs](JSP286/Defs.lean). A jump tests a bound on the entire future tail of the loss. If jumps stop, the sequence has bounded offset from the rank, forcing a new jump. The argument permits nonmonotone losses.
6. For Theorem 1, Lean's $a(n),f(n)$ correspond to the paper's $a_{n+1},f_{n+1}$. The ceiling $g(n)$ still follows the first $n$ terms. [Test](JSP286/Normalize.lean#L15-L21) always allows a bounded upper deficit. It allows a linear deficit when $f(n)-n$ is bounded above. This integer offset is nondecreasing. The factor $n+1$ is equivalent to $n$ up to a constant for positive ranks and absorbs rank zero. [Compare](JSP286/Compare.lean) treats the positive implication. [Normalize](JSP286/Normalize.lean) and [Jump](JSP286/Jump.lean) handle integer floors, real ceilings and the converse.

## Reproduce

Use git, bash, Python 3 and elan in a fresh checkout. The toolchain is [Lean 4.34.1](lean-toolchain). [lake-manifest.json](lake-manifest.json) locks PositiveDensity343 at `7175f38aa36af3f65aeb5820e2f6103af5031147`, Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and all transitive packages.

```bash
cd lean
python3 fetch.py
bash verify.sh
```

[fetch.py](fetch.py) is an optional shallow checkout of each pinned revision and runs only before Lake creates its packages directory. [verify.sh](verify.sh) retrieves the selected Mathlib cache, verifies the two main dependency revisions and runs the following commands.

```bash
lake build
lake build PositiveDensity343/Erdos343
lake env lean AuditInput.lean
lake env lean Check.lean
lake env leanchecker -v Common Block EGZ Pair OrderCut Boost Seed Split Extension \
  DenseScale Main Erdos343 Corollaries AuditInput JSP286.Defs JSP286.Base \
  JSP286.Transfer JSP286.Sparse JSP286.Crossing JSP286.Positive JSP286.Erdos344 \
  JSP286.Negative JSP286.Normalize JSP286.Jump JSP286.Compare JSP286.Criterion JSP286
```

The second build includes the optional upstream Corollaries module for replay. The audit of the external input is separate from the proof modules. See the [build](evidence/build.txt), [upstream checks](evidence/input.txt), [expanded target checks and axioms](evidence/check.txt), [replay](evidence/replay.txt) and [tool and dependency versions](evidence/versions.txt).

The recorded run used a fresh project and dependency checkout with a warmed Mathlib cache. All queried declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Kernel replay covers the listed modules. It does not rebuild or replay the entire Mathlib library. This is local verification. Award review and priority are separate.
