# C153 v0.11 Lean Pool companion proof sources

This directory preserves the checked Lean source files for the seven companion
declarations in the broader Lean Pool contribution, with their transitive
project-local imports. These are source references for Lean Pool. The separately
published Targets and Quantitative Comparator packages are in the sibling
directories.

- `BitReset.lean` contains the mass, independent-product, covariance, and total
  variation statements for the two-reset model in Appendix F.
- `BoundedStatesTV.lean` contains the uniform bounded-state noisy-shift total
  variation floor.
- `SolutionSmoothing.lean` contains the two binomial second-difference statements
  for Appendix D.1.

The modules retain the original namespace and import paths of the checked
Lean Pool port. See the pinned v0.11 manuscript under `targets/paper`.
