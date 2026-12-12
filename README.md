# OpenAI math: Comparator fixes

This is a mirror of [OpenAI's math repository](https://github.com/openai/math) that fixes some of its Comparator challenges. It started from [issues raised by Alex Meiburg](https://x.com/Timeroot/status/2108437139742691827) about definition holes. Everything else is unchanged from OpenAI's commit [`0a7d702`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). Their README is [here](https://github.com/openai/math/blob/main/README.md).

## Changes from OpenAI's repo

1. [#6](https://github.com/Deicyde/math/pull/6): give ElementaryPositivity a theorem target with no definition hole. It is the only one of the ten originally fixed configurations that still needs a fork patch.
2. Pin the instances used by the solutions in TruncatedVojta, UnboundedVojta, EffectiveVojta and MinimalFourTermException so that Lean generates matching auxiliary proofs. MinimalFourTermException also names two helper lemmas separately, as the solution does. The declarations were previously compared with [Andrew Sutherland's exports](https://math.mit.edu/~drew/vojta/).

[Run the Lean 4.36 Comparator checks](lean/ComparatorExport/README.md). The sources are built and exported with the upstream Lean 4.34.1 toolchain; v4.36 checks those exports. This does not change the main library's toolchain pin.

## Dropped, because OpenAI's version has its own fix

- [#1](https://github.com/Deicyde/math/pull/1): the other nine configs that had `definition_names` now have an empty list.
- [#2](https://github.com/Deicyde/math/pull/2) (OccupiedOverlap), [#3](https://github.com/Deicyde/math/pull/3) (SpinAngle) and [#7](https://github.com/Deicyde/math/pull/7) (DefocusingNLS).
