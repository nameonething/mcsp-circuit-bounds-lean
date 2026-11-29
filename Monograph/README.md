# The `Monograph` Lean library

[Repository overview](../README.md) · [Verification ledger](../docs/monograph/verification.md) · [`McspLean` reference](../McspLean/README.md)

This folder holds Lean proofs. The text of the monograph is in [`docs/monograph/`](../docs/monograph/README.md).

The library has 35 modules and builds with `lake build`. `import Monograph` loads all of them, along with the nine `McspLean` extension modules that only this library imports. Each subject below is the module’s own heading where it has one.

## Proofs for the current results

Seven modules support Part 9 of the monograph. Their public theorems are audited in [`scripts/AuditMonograph.lean`](../scripts/AuditMonograph.lean).

| Module | Theorems | Subject |
|---|---:|---|
| [`CoverDescent`](CoverDescent.lean) | 35 | Recovering a verified cover by descent on public encoder images. |
| [`EdgeCellKernels`](EdgeCellKernels.lean) | 10 | Finite graph kernels and transfer equalities for connected edge-incidence grids. |
| [`GrammarFactors`](GrammarFactors.lean) | 19 | Factors of an acyclic straight-line word grammar. |
| [`HardOutputCounting`](HardOutputCounting.lean) | 12 | Finite steps in the conditional hard-output and universal-sequence proofs. |
| [`MobiusCover`](MobiusCover.lean) | 11 | Exact vertex and rectangle covers of the same numbered 32-vertex graph. |
| [`MobiusLadder`](MobiusLadder.lean) | 89 | The padded tagged edge-incidence table of the 32-vertex Möbius ladder. |
| [`PascalSupport`](PascalSupport.lean) | 35 | A support-product inequality for the binary Pascal transform. |

## Archived proofs

Twenty-seven modules are standalone proofs taken over unchanged from the earlier manuscripts and patches. [`Legacy.lean`](Legacy.lean) imports them together. Each file is pinned by a SHA-256 digest in [`LegacySources.md`](LegacySources.md), which also lists its public theorems, so changing one fails the audit until that inventory is updated. Their theorems are audited in [`scripts/AuditMonographLegacy.lean`](../scripts/AuditMonographLegacy.lean).

| Module | Theorems | Subject |
|---|---:|---|
| [`AffineRobust`](AffineRobust.lean) | 9 | Edit distance from a constant affine restriction. |
| [`AnchorRecovery`](AnchorRecovery.lean) | 14 | Exact recovery from XOR-consistency proofs on a one-cover star. |
| [`AntipodalFiber`](AntipodalFiber.lean) | 5 | Exact key fibers of completed antipodal partial tables. |
| [`Census`](Census.lean) | 7 | Recovering a block of one-sided adaptive query transcripts. |
| [`ComplementaryPairs`](ComplementaryPairs.lean) | 21 | Residue-class targets modulo three on bit sums of words (namespace `ComplementaryPairs`). |
| [`CubicSupport`](CubicSupport.lean) | 13 | Interpolation for the quadratic-variety support bound. |
| [`CutoffAlgebra`](CutoffAlgebra.lean) | 33 | Algebraic identities for the native and canonical signed-orbit cutoffs. |
| [`EdgeDecoder`](EdgeDecoder.lean) | 9 | Decoding balanced two-class completions. |
| [`EncodedPair`](EncodedPair.lean) | 15 | A satisfiable and an unsatisfiable 3-CNF with equal scalar target size at every cutoff. |
| [`FiveBitPositive`](FiveBitPositive.lean) | 19 | The two positive thresholds for truth word 0xe25ccf42. |
| [`FiveBitWitness`](FiveBitWitness.lean) | 6 | Direct finite counterexamples at two parameter choices, using the repository's unmodified definitions. |
| [`FractionalAffine`](FractionalAffine.lean) | 8 | Finite identities used by the affine cover argument. |
| [`GuardProjection`](GuardProjection.lean) | 5 | Correctness of the two-tag ordinary table and its exhaustive proof decoder. |
| [`HeaderSelector`](HeaderSelector.lean) | 7 | Additive losses in the cutoff selector and a common public header. |
| [`IntervalPruning`](IntervalPruning.lean) | 16 | Oppositely ordered cost intervals and one-candidate pruning. |
| [`MaskInfluence`](MaskInfluence.lean) | 5 | Finite arithmetic of the endpoint-recovery argument for encrypted records. |
| [`MatchingSwitch`](MatchingSwitch.lean) | 12 | Hamming distance of the two-round permutation and recovery after a matching switch. |
| [`OrbitSelector`](OrbitSelector.lean) | 7 | Selecting between two instances with equal signed-input circuit complexity. |
| [`PairPromiseGeometry`](PairPromiseGeometry.lean) | 14 | Missing-corner and varying-centre classifications for affine embeddings. |
| [`PolarIdentity`](PolarIdentity.lean) | 3 | The polar identity for quadratic polynomials of rank at most two. |
| [`PotentialBounds`](PotentialBounds.lean) | 5 | Arithmetic of the reported case estimates in both versions of ECCC TR26-260. |
| [`QuadAffineBridge`](QuadAffineBridge.lean) | 4 | Quadratic equations for affine parity checks. |
| [`RangePadding`](RangePadding.lean) | 8 | Exact dummy padding and a polynomial-size universal budget for ordinary scalar MCSP. |
| [`RowEvidence`](RowEvidence.lean) | 8 | Row evidence for the two-endpoint truth table. |
| [`SeedInvolution`](SeedInvolution.lean) | 6 | A single conditional leading-bit flip preserves all output multiplicities. |
| [`SpoiledLeafMass`](SpoiledLeafMass.lean) | 6 | A Hamming-mass inequality for balanced leaves on which a predictor is constant. |
| [`VeroneseTransfer`](VeroneseTransfer.lean) | 13 | A finite lifting theorem for zero sets of Boolean quadratic equations. |
