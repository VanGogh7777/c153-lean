# Quantitative memory bounds for the autonomous noisy shift

This project formalizes Theorems 2 and 3 of C153 v0.11. For arbitrary
fixed-range autonomous Markov networks, the finite lower bound retains
the manuscript's exact interpolation and alias constants. It yields the
logarithmic certificate expansion and the least-state liminf lower bound.
For the same noisy shift, a range-one ring prepared once at the middle phase
satisfies the exact total-variation upper bound for every positive integer
time. Both results use the actual integer displacement laws.

See [CLAIM_MAP.md](CLAIM_MAP.md) for exact scope and locators. Run
`lake build Solution` and `lake comparator --config comparator.json`
with the recorded Lean 4.36.0 and Mathlib pins. The Lean code and the
included manuscript are Apache-2.0. See [NOTICE](NOTICE).
