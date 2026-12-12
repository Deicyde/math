# Check Vojta with Lean 4.36 Comparator

This workspace uses the fork's original challenge configurations and Lean sources. It builds and exports both sides with the upstream Lean 4.34.1 and Mathlib pins, then runs **Lean 4.36.0's `lake comparator`** on the two fresh exports. The comparator checks the named statements, their dependencies, the configured axiom allowlist, and the solution in the v4.36 kernel. Neither the theorem targets nor the axiom lists are changed.

This is an **export-based check**, not a migration of the source library to v4.36. Building the Vojta solutions directly against v4.36 Mathlib requires porting transitive dependencies. Export only source you trust or do the export stage in an isolated environment.

## Run

Install `elan`, `jq`, and the two toolchains:

```sh
elan toolchain install leanprover/lean4:v4.34.1
elan toolchain install leanprover/lean4:v4.36.0
```

In a separate checkout of [lean4export](https://github.com/leanprover/lean4export), check out `076e8e57707e813375e8f9da8bf989799ace9680` and run:

```sh
elan run leanprover/lean4:v4.34.1 lake build lean4export
```

Then from this repository:

```sh
cd lean/ComparatorExport
elan run leanprover/lean4:v4.34.1 lake exe cache get Mathlib
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
./check-with-4.36.sh EffectiveVojta
./check-with-4.36.sh TruncatedVojta
./check-with-4.36.sh UnboundedVojta
./check-with-4.36.sh MinimalFourTermException
./check-with-4.36.sh ElementaryPositivity
```
