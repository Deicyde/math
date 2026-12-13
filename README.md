# OpenAI math: Comparator fixes

This fork mirrors [OpenAI’s math repository](https://github.com/openai/math) at [`0a7d702`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The definition-hole fixes started with [Alex Meiburg’s report](https://x.com/Timeroot/status/2108437139742691827). See the [upstream README](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/README.md) for the papers and formalizations.

## Changes from OpenAI’s repo

1. [#6](https://github.com/Deicyde/math/pull/6): Give **ElementaryPositivity** a theorem target with no definition hole.
2. **TruncatedVojta**: Match the local-ring proof in `IsOrder` and preserve the instance choices in the two height theorems.
3. **UnboundedVojta**: Reuse the `IsOrder` fix and preserve the local-ring proof in `pointField`.
4. **EffectiveVojta**: Match the auxiliary proofs for the height, its recipe, and the model-chart graph.
5. **MinimalFourTermException**: Match the domain, normed-ring, and subsemiring proofs, including the proof that `Complex.I` is algebraic.

All four Vojta challenge files and configs are unchanged from upstream. Upstream’s [own fixes](https://github.com/openai/math/commit/42907c9e999cc00d6abe7a50bfc1023250edd1b9) for the other nine definition holes, OccupiedOverlap, SpinAngle, and DefocusingNLS replace the earlier fork patches.

**Setup:** All four Vojta configs (eight theorems) and ElementaryPositivity passed `lake comparator` on Lean 4.36.0. Lean 4.34.1 builds the exports; v4.36 checks them. [Reproduce the checks](lean/ComparatorExport/README.md).
