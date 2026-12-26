#!/usr/bin/env bash
# Run in a fresh checkout with Lean 4.34.1 (or elan), git and bash.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake --version
lake exe cache get Mathlib.Combinatorics.Additive.ErdosGinzburgZiv \
  Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Analysis.Real.Sqrt \
  Mathlib.Data.Nat.Nth Mathlib.Data.Set.Card Mathlib.Algebra.BigOperators.Intervals \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity \
  Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum
test "$(git -C .lake/packages/PositiveDensity343 rev-parse HEAD)" = 7175f38aa36af3f65aeb5820e2f6103af5031147
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lake build
lake build PositiveDensity343/Erdos343
lake env lean AuditInput.lean
lake env lean Check.lean
lake env leanchecker -v Common Block EGZ Pair OrderCut Boost Seed Split Extension \
  DenseScale Main Erdos343 Corollaries AuditInput JSP286.Defs JSP286.Base \
  JSP286.Transfer JSP286.Sparse JSP286.Crossing JSP286.Positive JSP286.Erdos344 \
  JSP286.Negative JSP286.Normalize JSP286.Jump JSP286.Compare JSP286.Criterion JSP286
