# Erdős 344 and the square-root-two threshold

This branch contains Xiru An’s Lean 4.35 submission for the
[two questions in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/344.lean#L42-L74).
The [original paper and Lean development](https://github.com/dawncx0825/JSP000286-Subcomplete/tree/74d76fe23c4895789b03756192a4e23c0997345b) include further results outside this comparison.

Run `lake build Question Answer` with the pinned toolchain. [Question.lean](Question.lean)
contains the two statements of record. [Answer.lean](Answer.lean) proves both using
[Erdos344.lean](JSP286/Erdos344.lean). In the latter file, setting the additive loss
in `JSP286.bounded_loss` to zero gives the sharp endpoint. Choosing √2 as the
absolute constant then gives the original statement.

Peilin Liu’s theorem for sequences is applied to differences indexed by disjoint
pairs. Equal differences may occur at distinct indices. Switching the selected
endpoint within each pair gives genuine subset sums, and a reserve of elements
extends a finite progression to an infinite one. See [formalization.yaml](formalization.yaml)
for sources, earlier proofs, and the role of OpenAI Codex. No priority claim is made.

## Building the sequence theorem

The upstream package at [7175f38](https://github.com/peilinliu66-dev/erdos-343-positive-density/tree/7175f38aa36af3f65aeb5820e2f6103af5031147)
uses Lean 4.34.1 without module headers. The Lake target `prepareLiuModules`
reads the eleven files required by `Main.lean` from the pinned dependency.
It writes module-compatible copies under `.lake/build/ported/Liu343`, qualifies
local imports, and exposes definitions. Proof bodies are unchanged.
The source files stay in their original repository under Peilin Liu’s authorship.
The Apache licence for this submission does not grant rights to that dependency.
Only the solution imports it. The challenge imports Mathlib alone.
