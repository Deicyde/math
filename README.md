# OpenAI math: Comparator fixes

This fork mirrors [OpenAI’s math repository](https://github.com/openai/math) at [`0a7d702`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), with the Comparator changes below. The original work on definition holes followed [issues raised by Alex Meiburg](https://x.com/Timeroot/status/2108437139742691827). See the [upstream README](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/README.md) for the manuscripts and formalizations.

## Changes from upstream

1. **ElementaryPositivity** ([#6](https://github.com/Deicyde/math/pull/6)): Check `elementaryPositivityWitness_nonempty` instead of asking the solution to fill in a witness definition. The solution still contains the original witness and expansion theorem.
2. **TruncatedVojta**: Match the solution’s local instance priorities when defining order in the model lattice.
3. **UnboundedVojta**: Apply the same model-lattice instance fix to the unbounded-degree challenge.
4. **EffectiveVojta**: Match the solution’s local instances in `Generator.height`, `Generator.Realizes`, and `Graph` so Lean elaborates the auxiliary proofs the same way.
5. **MinimalFourTermException**: Give the subsemiring instance and the proof that `Complex.I` is algebraic explicit names, and align the local normed-ring and domain instances with the solution.

The [Vojta patch](https://github.com/Deicyde/math/commit/c135f874a561bef035f95cda0fea79e3eb2d66d2) leaves the theorem targets, definition lists, and permitted axioms unchanged. The declarations were previously compared with [Andrew Sutherland’s exports](https://math.mit.edu/~drew/vojta/).

## Fixes now in upstream

These earlier fork patches are not replayed. Upstream incorporated its own fixes in [`42907c9`](https://github.com/openai/math/commit/42907c9e999cc00d6abe7a50bfc1023250edd1b9).

- **Definition holes** ([#1](https://github.com/Deicyde/math/pull/1)): Upstream cleared `definition_names` for Brenier, DefocusingNLS, EuclideanFiveColor, KServer, LogspaceEquality, Naimark, OccupiedOverlap, Rokhlin, and SpinAngle. The remaining case, ElementaryPositivity, is handled above.
- **OccupiedOverlap** ([#2](https://github.com/Deicyde/math/pull/2)): Upstream uses matching casts for the endpoint on both sides of the challenge.
- **SpinAngle** ([#3](https://github.com/Deicyde/math/pull/3)): Upstream gives the row definitions matching universe names.
- **DefocusingNLS** ([#7](https://github.com/Deicyde/math/pull/7)): Upstream uses the same conditional Sobolev product in the challenge and solution, without a definition hole.

## Verification

All four Vojta configs (eight theorem targets) and the hole-free ElementaryPositivity check passed Lean **4.36.0**’s `lake comparator`. No other challenges were rerun for this update.

[Reproduce the checks](lean/ComparatorExport/README.md). The workflow builds and exports with upstream’s pinned Lean **4.34.1** and Mathlib `d13f23b7`, then checks the fresh exports with v4.36.0. This is not a port of the source library to v4.36.
