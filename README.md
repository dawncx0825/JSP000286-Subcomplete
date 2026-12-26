# Sharp growth bounds for subcomplete sets

**Xiru An** · 26 December 2026 · [Erdős 344](https://www.erdosproblems.com/344) · [JSP-000286](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0201-0300.md#JSP-000286)

[Read the paper (PDF)](paper/subcomplete.pdf) · [LaTeX source](paper/subcomplete.tex) · [Lean proofs and reproduction](lean/README.md)

A set is subcomplete if its finite subset sums contain a single infinite arithmetic progression of positive step. Each element may be used at most once. Here $A(x)$ counts the elements in $[1,x]$.

## Main results

- **Corollary 2, pp. 1 and 4.** If $A(x)\ge\sqrt{2x}-C$ eventually for any fixed $C\ge0$, then $A$ is subcomplete. For every function $h(x)\to+\infty$, an infinite set can satisfy $A(x)\ge\sqrt{2x}-h(x)$ eventually while its subset sums have arbitrarily long gaps arbitrarily far out. The construction uses the infimum over a tail of $h$. It requires no monotonicity.
- **Theorem 1, pp. 1–4.** Suppose the increasing enumeration eventually satisfies $f_n\le a_n$ and $a_{n+1}\le g_n$, where $f_n$ are strictly increasing integers of at most linear growth, $g_n\ge f_{n+1}$ and $g_{n+1}\ge g_n+1$ eventually. Write $F_n=\sum_{i=1}^n f_i$. If $f_n-n\to\infty$, these bounds force subcompleteness exactly when $g_n-F_n$ is bounded above. If $f_n-n$ is bounded, the corresponding test is that $(g_n-F_n)/n$ be bounded above.
- **Theorem 5 and Lemma 6, pp. 5–6.** Under the additional bound $A(x)\le\delta x+Q$ with $0<\delta<1$, the paper gives an exact test for when $A(x)\ge\sqrt{2\delta x}+M$ suffices. At irrational slopes the critical line admits exceptional shifts, although almost every shift there admits a counterexample.
- **Corollary 7, p. 6.** If the upper asymptotic density is $\delta$, then every eventual lower bound $c\sqrt{x}$ with $c>\sqrt{2\delta}$ suffices. For $0<\delta<1$ no fixed additive gain at equality suffices in general.

The proof uses [Peilin Liu's positive-density theorem](https://github.com/peilinliu66-dev/number-theory-notes/blob/d05220fb207ce52c68b4c1e196f8db9699ceee5d/JSP-000285.tex) on a sequence of differences, counted by index. Lemma 3 supplies the passage back to distinct set elements using the pairing method of [Folkman](https://doi.org/10.4153/CJM-1966-065-2) and [Guo, Lemmas 2.1 and 2.3](https://arxiv.org/pdf/2612.09355v2). Lemma 4 handles repeated crossings of a linear bound by choosing pairs only where the excess of the prefix sum over $F_n$ pays for their removal.

## Scope and prior work

[Szemerédi and Vu, Corollary 1.4](https://doi.org/10.4007/annals.2006.163.1) proved the uniform-constant result. The [plby formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos344.lean#L8994) covers that result. [Left to Solve PR 17722](https://github.com/lefttosolve2/open-math-agents/pull/17722) covers the zero-loss endpoint. [Erdős, p. 346](https://users.renyi.hu/~p_erdos/1961-18.pdf#page=2) stated the prefix comparison and the divergent-coefficient obstruction. Section 5 discusses these precedents. No first-solution claim is made.

The [Lean project](lean/README.md) proves the original problem, the square-root-two endpoint, both directions of Corollary 2 and the general enumeration criterion in Theorem 1. The further applications in Section 4 remain paper results. [Check.lean](lean/Check.lean) verifies the set-based statements with their definitions expanded. See the [axiom report](lean/evidence/check.txt) and [kernel replay](lean/evidence/replay.txt).

Xiru An (@dawncx0825) developed the mathematical argument and the JSP286 formalization with OpenAI Codex assistance. The positive-density input is Peilin Liu’s work, imported at a fixed revision. The source and license of the Formal Conjectures interfaces are recorded in the [Lean documentation](lean/README.md).

## Build the paper

Run `cd paper && tectonic subcomplete.tex` with Tectonic 0.17.0. The PDF is included.
