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
