# C153 v0.11, quantitative noisy-shift bounds

| Manuscript locator | Lean declaration |
|---|---|
| Theorem 2 Eq. (10) and Appendix A Eq. (A2), explicit finite error floor | `C153.Memory.noisy_shift_explicit_finite_floor` |
| Theorem 2 Eq. (10), certificate log expansion | `C153.Memory.noisy_shift_certificate_asymptotics` |
| Theorem 2 Eq. (11), least feasible state count | `C153.Memory.minimum_phases_memory_lower_bound` |
| Theorem 3 Eq. (12), exact prepared ring | `C153.PreparedRing.prepared_autonomous_ring_endpoint` |

The finite witness handles all generator roots with their algebraic
multiplicity and uses the literal ceiling spatial quotient, triangular
Laurent support, multiplicity-weighted minimum spacing, and sample count
from Appendix A. The leading log coefficient is `4*R`. The least-state
liminf lower bound is `1/sqrt(2*R)`. Existence of a feasible phase count
at every positive accuracy and range is proved by the prepared ring and
widening its allowed jump bound without changing its physical law.

The upper bound uses the literal transition-rate table and preparation.
Its proof identifies the physical one-time law with independent Poisson
counts, verifies both rounding moments, and proves the difference-norm
estimates for the actual noise law. All assertions concern endpoint
distributions at positive integer times.
