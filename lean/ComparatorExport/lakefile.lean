import Lake

open Lake DSL

package vojtaExport where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib VojtaExportSources where
  srcDir := ".."
  roots := #[`OAI, `ComparatorChallenges]
  globs := #[.one `OAI, .one `ComparatorChallenges.EffectiveVojta,
    .one `ComparatorChallenges.TruncatedVojta, .one `ComparatorChallenges.UnboundedVojta,
    .one `ComparatorChallenges.MinimalFourTermException, .one `ComparatorChallenges.ElementaryPositivity]
