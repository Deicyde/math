# OpenAI math: Comparator fixes

This is a mirror of [OpenAI's math repository](https://github.com/openai/math) that fixes some of its Comparator challenges. It started from [issues raised by Alex Meiburg](https://x.com/Timeroot/status/2108437139742691827) about definition holes. Everything else is unchanged from OpenAI's commit [`0a7d702`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). Their README is [here](https://github.com/openai/math/blob/main/README.md).

## Changes from OpenAI's repo

1. [#6](https://github.com/Deicyde/math/pull/6): give ElementaryPositivity a theorem target with no definition hole. It is the only challenge that still has one in OpenAI's version.
2. Pin the instances that the solution uses in TruncatedVojta, UnboundedVojta, EffectiveVojta and MinimalFourTermException, so that Lean generates the same auxiliary proofs on both sides. MinimalFourTermException also states two small helper lemmas separately, as the solution does. A constant-by-constant comparison with [Andrew Sutherland's exports](https://math.mit.edu/~drew/vojta/) of the solutions finds no differences left. A full Comparator run with these changes is still to be done.

## Dropped, because OpenAI's version has its own fix

- [#1](https://github.com/Deicyde/math/pull/1): the other nine configs that had `definition_names` now have an empty list.
- [#2](https://github.com/Deicyde/math/pull/2) (OccupiedOverlap), [#3](https://github.com/Deicyde/math/pull/3) (SpinAngle) and [#7](https://github.com/Deicyde/math/pull/7) (DefocusingNLS).
