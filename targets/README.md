# Laurent algebraicity and the fixed-target winding obstruction

This project formalizes Theorem 1 and Corollary 1 of C153 v0.11 for a
finite hidden-state continuous-time marked Markov model. Theorem 1 derives
the local Laurent relation. Corollary 1 identifies a strictly positive
Fourier error floor for a fixed probability target with nonzero winding.
The same floor yields a strictly positive total-variation obstruction
for its convolution powers against actual integer-time displacement laws.
The bounds are qualitative and the target is fixed.

Run `lake build Solution` and `lake comparator --config comparator.json`
with the recorded Lean 4.36.0 and Mathlib pins. See [CLAIM_MAP.md](CLAIM_MAP.md)
for exact locators and [NOTICE](NOTICE) for attribution. The Lean code and
included C153 v0.11 manuscript are Apache-2.0.
