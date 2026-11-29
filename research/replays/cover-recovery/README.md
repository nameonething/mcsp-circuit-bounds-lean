# Recovering covers from compressed circuit inputs

[Read the research report](cover-recovery.md). Its first eight pages give the conditional lower bounds. Pages 9–12 develop the initial algorithms. Pages 13–15 discuss ordinary circuit minimization. Pages 16–20 give the error repair and the deterministic bounded-degree theorem at arbitrary support deficit.

Run `python -B run_checks.py` from this directory using Python 3.10 or later. All checks use the standard library. The recorded [verification transcript](verification.md) and [SHA-256 file manifest](SHA256SUMS.txt) permit offline comparison. Finite cases test the algorithms and reduction identities. The asymptotic statements and ETH consequences follow from the proofs.

## Research materials

- [SAT reductions and gate accounting](cover-hardness/check_reductions.py) and the [public deterministic XOR extraction algorithm](cover-hardness/basis_layers.py).
- [Independent audit of the all-deficit algorithm](neighborhood-next/all-slack-audit.md) and [closed-neighborhood search and address symmetries](neighborhood-next/neighborhood.md).
- [Arbitrary-encoder prediction](nonlinear-next/arbitrary-encoder-pooling.md), [balanced address faces](nonlinear-next/closed-neighborhoods.md), [commutative monoids and matching repair](nonlinear-next/commutative-encoders.md), [signed subset sums](nonlinear-next/nonbinary-signed-spans.md) and an [abstract sampling obstruction](nonlinear-next/sparse-sampling-barrier.md).
- [Polylogarithmic additive loss for abelian groups of bounded exponent](nonlinear-next/aperiodic-stabilizer-followup.md).
- [Rank-one feasibility and unrestricted scalar costs](bilinear-next/rank-one-and-scalar.md), [endpoint-index gate bounds](bilinear-next/index-table-proof.md) and [bilinear gate lower bounds](bilinear-next/bilinear-gate-bounds.md).
- [Alternative constructions and restricted cases](inverse/bounded-degree-next.md). The [previous support theorem](prior-support-extraction.md) supplies the independent quasipolynomial upper bound used in the comparison.

The report's ordinary MCSP question is deterministic polynomial-time reduction from SAT to one explicit total truth table and gate cutoff. The incidence and rank-one theorems address different representations.
