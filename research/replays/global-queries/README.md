# Global graph queries and polynomial-mask bounds

This archive accompanies the fourteen-page research supplement. The original source is `Levin-MCSP-Master-Monograph.md`, SHA-256 `63a81f0f924c95331462697eb29ea97c01134e8e8424246a9b4f942079c295f3`. Chapters 4 and 7 specify the polynomial masks and the 14-input benchmark. The square-root cutoff and the wide incidence writer are separate constructions.

## Proofs

- [Global graph sums and exact row degree](global-row-cutoffs.md) gives the explicit connected cubic cores, the private-label permutation argument, the sparse circuit bound and both one-sided error orientations for every fixed prime.
- [Feedback padding for two-sided error](two-sided-feedback.md) gives the Ω(N/log N) lower bound for the mixed model of complete-row and global parity queries, including the ordinary circuit cost on every feedback seed.
- [Interactions and answer size](bounded-alphabets.md) gives the exact adaptive tradeoff for finite answer alphabets, extends the one-sided result to mixed reads, and proposes two sufficient approaches toward a fully linear two-sided lower bound.
- [Wider quadratic auxiliary lattices](multiple-relations.md) proves the improved ordinary mask exponents for fixed degrees h≥3, including shared irreducible quadratic components with variable leading coefficient. [Bounded norm equations](prerequisites/bounded-norms.md) gives the point enumeration used in one discriminant case.
- [Product selectors for covers](selector-product.md) states the graph, domination, singleton and product assumptions and derives both the address lower bound and its pointwise sensitivity extension.
- [The 14-input gate restriction](cubic-affine-gates.md) proves the nonlinear-only lower bound and the constraint at 25 unrestricted gates. Chapter 7 of the supplied monograph reports the two numerical premises at lines 733 and 771. The original 16,384-bit tables and 84-gate witness were unavailable. The controls exercise the four-mode construction on independently chosen cores and labelings.
- [Triangle-sensitive one-bit allowance](cubic-triangles.md) and its [exact rational angular certificate](triangle-ratio.md) give an attained coefficient as a function of triangle-covered core vertices. The triangle score is certified on a continuous domain by interval arithmetic. The previously published 0.9326 nontriangle estimate and the cubic independent-set approximation remain inputs.
- [Two questions for unrestricted cutoffs](ordinary-open-problems.md) explains the sufficient certificate and translation properties and their first feasibility tests.

## Replaying the checks

From the extracted directory run the following under Python 3.10 or later. The programs use the standard library.

    python -B run_checks.py

The run verifies the bundled file hashes and executes the graph, interpolation, matrix, feedback, norm-equation, lattice, gate-path and cover-selector controls. The graph checks include direct sorting of literal adjacency rows as well as field-polynomial evaluation. The finite checks exercise the constructions. The asymptotic inequalities are established by the mathematical proofs above.

To run the optional section tests on an available original benchmark row file in increasing address order, use the following command with its path.

    python -B check_cubic_paths.py --table rows.txt

The expected standard run is stored in [verification.md](verification.md). The asymptotic mask bounds apply to the monograph’s translated labelings and charge nonuniform ordinary Boolean gates. An unrestricted polynomial-time cutoff on the complete graph, the full nonlinear one-cover extraction question and the unconditional ordinary many-one SAT reduction remain open.
