# Deterministic synthesis in polynomial explicit-input time for all large ranks

Fix \(\delta>0\). For every rank-\(d\) system on \(n\)-input truth tables with \(n^{1+\delta}\le d\le N=2^n\), a deterministic algorithm given the explicit matrix computes a linear right inverse. Each resulting table has a full-basis ordinary circuit of size \((1+o(1))d/\log_2d\). The compiler runs in \(\operatorname{poly}(N)\) time throughout this range. This strengthens the uniform runtime at the dense end of the rank interval.

## Deterministic binary compression of known row spaces

Suppose \(V_1,\ldots,V_J\) are known binary row spaces in \(\mathbb F_2^P\), of dimensions \(q_g\le K\). Take \(\ell=K+\lceil\log_2(2J+2)\rceil\). There is an explicit polynomial-time construction of a \(P\)-by-\(\ell\) binary matrix \(R\) that is injective on all \(V_g\), using their supplied bases. For a random \(R\) the expected number of pairs \((g,v)\) with \(0\ne v\in V_g,\ vR=0\) is at most \(J2^{K-\ell}<1\). This expectation can be maintained exactly without enumerating the vectors.

Build the columns one at a time. Store \(W_g\subseteq V_g\), the subspace still annihilating every finished column. For a partly chosen column \(z\), let \(U_g\subseteq W_g\) be the subspace supported on its fixed prefix, and let \(U_g^0\subseteq U_g\) be the subspace orthogonal to that fixed prefix. The expected number of nonzero members of \(W_g\) surviving this column, conditional on the prefix, is

\[
    \tfrac12(2^{\dim W_g}-2^{\dim U_g})+(2^{\dim U_g^0}-1).
\]

Any vector with a nonzero unfixed coordinate survives with probability one half. The others already have determined inner product. For each of the two settings of the next bit, compute these dimensions by ordinary binary elimination. Choose a setting whose conditional expectation, summed over \(g\), does not increase. The factor for the still-unstarted columns is common and positive. At a column boundary update \(W_g\) by intersecting with that column's perpendicular space. At completion the integral number of nonzero survivors is less than one. This constructs \(R\). The powers of two in the scores have \(O(K)\) bits, and the number of rank computations is \(O(JP\ell)\).

## Apply the same matrix after short local folds

Use the deterministic first fold, binary column expansion, greedy consecutive intervals and binary row transformation from affine-specifications.md. Take \(k=\lceil(\log_2(d+2))^4\rceil\) for large \(d\), splitting intervals as before. The global short address \(y\) has \(r=O(\log d)\) bits and the original field coefficients have \(m=O(\log d)\) bits. The diagonal block of interval \(g\) has \(q_g\le K=k+m-1\) independent binary rows on coordinates \(z=(y,j)\), with \(0\le j<m\) indexing the field bits. All its rows vanish on earlier intervals. Pad nonmember addresses and invalid field coordinates with zero columns for the local construction. These \(z\)'s have \(u=r+\lceil\log_2m\rceil=O(\log d)\) bits.

For each diagonal block independently, use the first-fold lemma a second time, now on this **binary** local system of rank \(q_g\). Separate its greedy pivots by a multiplier on \(u\)-bit words and truncate to at most \(p=\lceil\log_2(4(K+1)^2)\rceil\) bits, capped at \(u\). Use local product weights in a field of binary degree \(m'=\lceil\log_2(2u(K+1)+1)\rceil\). Take common widths in all intervals. Testing multipliers and fixing the coordinates of the small field weights by the univariate-minor procedure is polynomial in the local table length \(2^u=\operatorname{poly}(d)\). After folding, expand the field entries in binary. Each diagonal block now has \(q_g\) independent rows in dimension \(P=2^{\min(p,u)}m'=\operatorname{polylog}d\). Its multiplier and \(u\) field weights need only \(O(\log d\log\log d)=o(k)\) bits. Empty diagonal blocks can be merged with a neighboring interval.

Apply the shared-matrix lemma to these \(J\) known row spaces. For each interval and local word \(z\) let \(S_g(z)\in\mathbb F_2^\ell\) be the sum of the rows of \(R\) at \((h'_g(z),h)\) for the nonzero coefficient bits \(h\) of its local product weight \(w'_g(z)\). This is exactly the local fold followed by multiplication by \(R\). The original transformed diagonal block still has full rank after applying \(S_g\), and the below-diagonal zeros are preserved.

Use one \(\ell\)-bit memory word \(\beta_g\) per interval. At an original address return

\[
          T(x)=\sum_{j<m}u_j(x)\langle S_g(y,j),\beta_g\rangle,
          \qquad y=h(x),\quad g=\text{interval containing }y,
\]

where \(u_j(x)\) is a coefficient of the original field weight. The binary syndrome matrix in these memory bits is block upper triangular with full-rank diagonal blocks, hence has rank \(d\). A fixed Gaussian right inverse gives memory words depending linearly on the desired syndrome. Once the public parameters are known this solves all right-hand sides.

The shared matrix costs at most \(\operatorname{polylog}d\) gates, even if explicitly wired in full. Its entries, local fields, local hashes and all per-query computations have polylogarithmic size. Select the interval and fetch its local seed and memory word with one pooled lookup holding \(J(\ell+O(\log d\log\log d))=(1+o(1))d\) bits. Its cost is the grouped lookup estimate from the original proof. The first global arithmetic and interval computation are lower order as throughout the dense range. Constructing every local table, row transform, common matrix, and the gate description takes polynomial time in \(N\). The initial deterministic field and minor tests have degree \(O(dN)\) and use finite fields of binary degree \(O(n+\log d)\), also within this cost. The circuit count from the first proof still gives the matching lower leading term for the worst syndrome of each matrix.
