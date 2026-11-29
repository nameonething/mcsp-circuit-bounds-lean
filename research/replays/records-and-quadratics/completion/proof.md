# The full prediction frontier of a modified masked-share partial table

Take a weighted monotone formula system on $`n`$ parties, with $`\nu`$ equally likely formula indices, positive integer weights and at most $`\Delta`$ literals per formula. Use the explicit-table parameters of the monograph, with $`D=\Delta^2=O(\log n)`$, polynomial weights, polynomial $`\nu`$, and polynomial $`\lambda\ge(n\Delta w_{\max})^4`$ large enough that $`\nu\le\sqrt\lambda`$. Party $`i`$ receives $`w_i\lambda`$ independent fair raw bits. Write $`\tau_k`$ for the least weight satisfying at least $`k`$ formulas. All circuit sizes count full binary Boolean gates with free constants and output sign. All logarithms are binary.

## The result

There is an explicitly writable variant of Hirahara's masked-share partial table, changing the amplification of the party keys, with the following property. With probability at least $`1-2^{-n}`$ over the raw keys, simultaneously for all $`k=1,\ldots,\nu`$ with $`\tau_k\gt 0`$, the least size of a total circuit that predicts the honest label with probability at least $`1/2+k/(2\nu)`$ is

```math
(1+o(1))\,\frac{\lambda\tau_k}{\log(\lambda\tau_k)} .
```

The error is uniform in $`k`$ and the allowed sources. At $`k=0`$ a constant predicts the secret with probability $`1/2`$. The endpoint $`k=\nu`$ recovers the known exact-completion result. The original estimates in §3.9 use two different arguments of $`\tau`$ at intermediate accuracies. Matching all the displayed thresholds uses the modified code.

Extraction also works when a public computation on a writer's output supplies a transcript, followed by an arbitrary private classifier chosen separately for each formula. The extractor sees no classifier. The additional description charge for $`K`$ possible public transcript symbols per formula is at most $`K`$ bits per extracted party. In particular the leading weight bound survives $`K=o(\lambda)`$.

## A sparse binary code with inverse-polynomial list radius

Expander walks and parity provide an established method of amplifying code distances. Alev, Jeronimo, Quintana, Srivastava and Tulsiani also study algorithms for decoding direct-sum encodings. Here the raw messages may differ on fewer than $`\delta R`$ positions, and the reconstruction may use unbounded time. These choices permit the simple packing argument below. [Alev et al., *List Decoding of Direct Sum Codes*](https://arxiv.org/abs/2011.05467)

For a raw binary string $`f`$ of length $`R`$ between $`\lambda`$ and $`w_{\max}\lambda`$, set $`\delta=1/\lceil\log(2n)\rceil`$. For rational $`0\lt a\le1/4`$ with $`1/a\le n^{O(1)}`$, construct a linear binary encoding $`E(f)`$ indexed by $`\ell=O(\log n)`$ bits. Each coordinate uses $`O(\delta^{-1}\log(1/a))=O(\log^2 n)`$ nonadaptive raw reads and $`\mathrm{poly}(\log n)`$ further gates. When $`f,f'`$ differ on at least $`\delta R`$ positions,

```math
0\le {\mathbb E}_x(-1)^{E(f)(x)+E(f')(x)}\le a^2 .
```

**One base bit.** Pad $`f`$ by zero to $`M=2^b`$ cells, $`b=\lceil\log R\rceil`$. Sample $`t=\lceil8/\delta\rceil`$ pairwise-independent uniform $`b`$-bit addresses and $`t`$ independent fair selector bits. Output the parity of the selected answers. For a difference of weight at least $`\delta R`$, the number of sampled addresses seeing a difference has mean at least $`t\delta/2\ge4`$ and variance at most the mean. Its probability of being zero is at most $`1/4`$. Conditional on at least one differing address, the selectors make the base response difference fair. Thus at least $`3/8`$ of all base seeds show a differing response.

Use an independent uniform $`b`$-bit offset and a random $`b`$-by-$`r`$ Toeplitz matrix, $`r=\lceil\log t\rceil`$, applied to the binary encodings of the $`t`$ list indices. The matrix uses $`b+r-1`$ diagonal bits. Multiplication of any fixed nonzero vector by this matrix is uniform on $`b`$ bits. Its first nonzero column supplies a fresh diagonal with coefficient one on each successive output row, while the other contributing diagonals have smaller indices. The common independent offset gives pairwise independence. The full base seed has $`v=2b+r-1+t=O(\log n)`$ bits. Add an ignored bit if needed to make $`v`$ even.

**Amplification.** On the base seed space take the usual eight-regular Margulis–Gabber–Galil multigraph on $`(\mathbb Z/2^{v/2}\mathbb Z)^2`$. Its neighbors add or subtract $`2y`$ or $`2y+1`$ to $`x`$, or add or subtract $`2x`$ or $`2x+1`$ to $`y`$. Its normalized second eigenvalue is at most $`5\sqrt 2/8\lt 0.9`$. Computing one neighbor takes polynomially many gates in $`v`$. [Formal implementation and spectral theorem](https://isa-afp.org/entries/Expander_Graphs.html) · [Jimbo and Maruoka](https://doi.org/10.1145/22145.22155)

Take $`h=1+64\lceil\log(1/a)\rceil`$ successive walk vertices, starting uniformly and using three fresh bits per step. Use another $`h`$ independent fair bits to select whole blocks and XOR their base responses. For a difference word let $`B`$ be the base vertices outputting zero, of density $`\mu\le5/8`$. If $`P`$ is normalized adjacency and $`J`$ projects onto $`B`$, then $`\|JPJ\|\le0.9+(1-0.9)\mu\le31/32`$. Indeed a function supported on $`B`$ has constant-component squared norm at most $`\mu`$ times its squared norm. This bounds the largest Rayleigh quotient. The symmetric matrix $`JPJ`$ is nonnegative, so this also bounds its spectral radius. The stationary probability of avoiding every differing vertex is at most $`\mu(31/32)^{h-1}\le a^2`$. Averaging over the independent final selectors gives exactly this probability as the bias. The seed length is $`v+3(h-1)+h=O(\log n)`$. Every address and coefficient depends only on public seed bits. All extra computation is polylogarithmic. Pad different party index lengths to the same $`\ell`$ with ignored bits.

**List encoding.** Given any predictor $`P_0`$, an unbounded program enumerates all strings whose encodings have agreement at least $`1/2+a`$ with $`P_0`$. Greedily retain a lexicographically defined maximal family of these raw strings at mutual distance at least $`\delta R`$. Let its size be $`u\gt 0`$, and regard its sign codewords $`x_i`$ and the sign predictor as unit vectors under the uniform probability inner product. Cauchy–Schwarz gives

```math
4a^2u^2\le\Big\|\sum_{i=1}^u x_i\Big\|^2\le u+u(u-1)a^2,
\qquad u\le (1-a^2)/(3a^2).
```

Any candidate is a retained representative or differs from one in fewer than $`\delta R`$ positions. The representative index and Hamming correction therefore describe it conditional on $`P_0`$ in $`O(\log(1/a)+\log R)+H_2(\delta)R=o(R)`$ additional bits. Only this information decoder needs unbounded time.

**Matching lower bound for raw probes.** Consider any binary encoding of $`R`$ bits, with any finite index space, for which each index algorithm reads at most $`r_0`$ raw bits, adaptively if desired. Assume that for every predictor the messages agreeing with it on at least $`1/2+a`$ of indices are covered by at most $`M_0`$ raw Hamming balls of radius $`\delta R`$. The centers and any method for finding them can be arbitrary. For $`0\lt \delta\lt 1/4`$,

```math
(1-4\delta)^{r_0}\le 2a+M_0\exp(-\delta R/4).
```

Let $`X`$ be uniform on the raw cube, and form $`X'`$ by independently flipping each bit with probability $`2\delta`$. For each encoded index, its sign as a function of $`X`$ has real multilinear degree at most $`r_0`$, because the leaf indicators in its decision tree each constrain at most $`r_0`$ bits. The Fourier identity for noise stability gives the expected product of its signs on $`X,X'`$ as $`\sum_S(1-4\delta)^{|S|}\widehat g(S)^2\ge(1-4\delta)^{r_0}`$. This follows directly because distinct cube characters are orthogonal and each flipped coordinate multiplies its character's expected sign by $`1-4\delta`$. Average over encoded indices. Conversely, conditional on $`X=x`$, take $`E(x)`$ as the predictor. For every center $`c`$, the distance of $`X'`$ from $`c`$ stochastically dominates $`\mathrm{Binomial}(R,2\delta)`$, since each coordinate independently disagrees with probability either $`2\delta`$ or $`1-2\delta`$. A radius-$`\delta R`$ ball thus has conditional probability at most $`\exp(-\delta R/4)`$ by the binomial lower-tail bound. Outside at most $`M_0`$ such balls the sign correlation is less than $`2a`$, and inside it is at most one. Comparison proves the inequality. For $`\delta=1/\lceil\log(2n)\rceil`$, inverse-polynomial $`a`$ tending to zero and polynomial $`M_0`$, this implies $`r_0=\Omega(\delta^{-1}\log(1/a))`$. The constructed encoder attains the order with nonadaptive reads and $`O(\log n)`$ index bits.

## From transcripts to a source assignment

Share an unbiased secret at each formula by copying it into both children of an OR and splitting it as $`(r,r\oplus b)`$ at an AND with a fresh fair $`r`$. Bundle leaves by owner and pad each party to $`\Delta`$ bits. Induction on the formula gives linear reconstruction by authorized sets and identical restricted share laws for either secret on unauthorized sets. Each record has $`D_j\le D`$ slots. Mask each slot owned by $`i`$ by $`E(f_i)(z|S_p)`$. Choose $`\ell`$-bit sets $`S_p`$ with pair intersections at most $`\rho=\lfloor(\log\lambda)/2\rfloor`$ inside a uniform outer seed of $`d=O(\log n)`$ bits.

For an explicit design, use graphs of length-$`\ell`$ words over a constant alphabet $`Q`$ much larger than $`\ell/\rho`$, on a universe of $`Q\ell`$ elements. A random word agrees with a fixed word in at least $`\rho`$ places with probability at most $`\binom{\ell}{\rho}Q^{-\rho}\le(e\ell/(\rho Q))^\rho`$. A union bound over at most $`D=O(\log n)`$ previous words is less than one. Exhaustively finding the next word is polynomial time since $`Q`$ is constant and $`\ell=O(\log n)`$. Small exceptional input sizes may be hardwired. The formula share sampler has at most $`\Delta`$ secret-splitting coins. The honest support and the entire partial table are enumerable in polynomial time. [Hirahara's masked-share construction](https://eccc.weizmann.ac.il/report/2022/119/download/)

For any printed $`T`$, let a fixed public polynomial-time computation $`U(T,j,z,\xi)`$ return one of $`K`$ possible symbols for formula $`j`$. The alphabet may be canonically enumerated from $`T`$ over all ambient addresses before sampling any secret. Each $`h_j`$ is an arbitrary function of that symbol and may depend on the complete key array or the unknown syntax of a circuit. Denote by $`L`$ the shortest bit description of $`T`$ conditional on the public source and public parameters.

Given the sampled raw keys and $`T`$, compute the distribution $`P_{j,s}`$ of $`U(T,j,z,s\oplus Y_j(z))`$ for each clear word $`s`$ by enumerating all outer seeds. Flag the owner of slot $`p`$ whenever some $`j,s,p`$ has

```math
d_{\rm TV}(P_{j,s},P_{j,s+e_p})\gt 2a.
```

The resulting $`B_*`$ is deterministic and polynomial-time computable. On a single raw-key event of probability at least $`1-2^{-n}`$, simultaneously for all $`T`$,

```math
(1-o(1))\lambda w(B_*)\le L+K|B_*|+o(\lambda).
```

For a flagged party choose an edge and the subset of symbols having higher mass at $`s`$ than at $`s+e_p`$. Its indicator costs at most $`K`$ hardwired bits and achieves the total variation difference. Given the other genuine pad bits, evaluate this indicator on both guesses for the missing $`p`$-th pad bit. Predict whichever guess makes the response one, breaking ties fairly. The advantage is exactly half the expectation difference between the true-offset and false-offset responses, exceeding $`a`$. Fix a tie bit and the seed outside $`S_p`$ to preserve this advantage. Every other required pad on that slice depends on at most $`\rho`$ inputs, hence all are specified in at most $`D2^\rho=o(\lambda)`$ bits, including other slots belonging to the target party. The target is now $`E(f_i)`$ at a uniform codeword index. Use the list encoding to describe $`f_i`$ with $`o(w_i\lambda)`$ more bits. Store $`T`$'s description once across all parties. Delimiting indices and variable-length sections costs logarithmically per party. By counting and union bound over $`2^n`$ choices of subset, every subset of independent raw keys simultaneously has conditional complexity at least $`\lambda w(B)-2n-O(1)`$ given $`B`$ and the public source, except on probability $`2^{-n}`$. Since $`n=o(\lambda)`$, comparison proves the claim.

For any choices of the private $`h_j`$, their average responses $`g_j(s)`$ change by at most $`2a`$ on edges of unflagged parties. Replace the $`u_j`$ unflagged slots by independent fair bits. The resulting face average differs from $`g_j(s)`$ by at most $`u_j a`$ pointwise, since just $`u_j/2`$ bits change on average. If $`B_*`$ is unauthorized, this average depends only on shares independent of the secret. Prediction accuracy is therefore at most $`1/2+Da`$ on each unauthorized formula. This argument applies simultaneously to every collection of hidden classifiers without identifying any of them. The total variation extension also applies to the *original* masked-share table, using $`a=\epsilon_0/(2\Delta^2)`$ and Hirahara's existing list decoder.

## Rounding and full-basis gate cost

Choose $`a=1/(8\nu D)`$. If $`B_*`$ satisfies $`t`$ formulas then average accuracy is at most

```math
\frac12+\frac{t}{2\nu}+\left(1-\frac{t}{\nu}\right)Da .
```

Reaching $`1/2+k/(2\nu)`$ implies $`t\ge k`$. If $`K=o(\lambda)`$ then $`K|B_*|=o(\lambda w(B_*))`$. In particular, choose $`T`$ to be the truth table of any Boolean circuit predictor and $`U`$ to return its output bit. Then $`L\ge(1-o(1))\lambda\tau_k-o(\lambda)`$.

A live $`g`$-gate circuit on $`q=O(\log n)`$ inputs permits a depth-first description of $`(g+1)\lceil\log(q+g+2)\rceil+O(g+\log(q+g+2))`$ bits. Expand gates on first DFS visit, encoding the expansion tree, binary opcodes, and pointers for its at most $`g+1`$ named leaves. With $`M=\lambda\tau_k\ge\lambda`$ and $`g\le M/\log M`$, this gives $`L\le g\log M+o(M)`$. Larger $`g`$ already meets the lower bound.

For the upper bound use a minimum-weight assignment for $`k`$ formulas. On satisfied formulas recover the secret by the corresponding linear reconstruction and the pooled raw-key word of length $`M`$. Output zero on all other formulas, where the unbiased secret gives half accuracy. Each record makes at most $`r_*=Dth=\mathrm{poly}(\log n)`$ simultaneous raw reads. The formula metadata, reconstruction supports, key offsets, local precomputation and postprocessing cost $`\nu\mathrm{poly}(\log n)=o(M/\log M)`$. Uhlig's simultaneous-read theorem gives total cost $`(1+o(1))M/\log M`$ on the pooled word. For non-power-of-two $`M`$ take aligned dyadic blocks as in monograph §3.9. Blocks smaller than $`M/[r_*(\log M)^3]`$ have combined length less than twice that threshold and can use a direct tree per read. All remaining blocks have address length $`\log M-O(\log\log M)`$, where Uhlig applies uniformly. Combining all charges proves the result. [Hirahara, Lemma 8.2](https://eccc.weizmann.ac.il/report/2022/119/download/)

## Consequences for writers

Suppose on NO every assignment of weight at most $`\theta_N`$ satisfies at most $`\epsilon_0\nu`$ formulas. Put $`k_0=\lfloor\epsilon_0\nu\rfloor+1`$. Suppose a polynomial writer succeeds on every YES source with noticeable probability. On success assume $`L\le(1-\eta)\lambda\theta_N`$ for fixed $`\eta\gt 0`$, $`K=o(\lambda)`$, and some private postprocessing of its public transcript reaches accuracy $`1/2+k_0/(2\nu)`$. Extraction and direct verification of the weight and score of $`B_*`$ give an RP procedure for the promise, so NP equals RP for the NP-hard source. The public transcript must be computable from table values. Every private classifier may have unlimited computational power.

For the literal writer required always to output an exact completion, achieving the authentic YES bound $`(1+o(1))\lambda\theta_Y/\log(\lambda\theta_Y)`$ with noticeable probability, existence on the hard family is equivalent to $`\mathrm{NP}=\mathrm{RP}`$. Necessity follows at $`k=\nu`$ since $`\theta_Y/\theta_N=o(1)`$. For sufficiency under that equality, use amplified RP decision and SAT self-reduction to find a weight-$`\theta_Y`$ satisfying assignment on YES. Verify the assignment. Print the witness-dependent completion if verification succeeds, and the completion using all parties otherwise. Every output is an exact completion, every NO completion meets the high lower bound on typical keys, and the YES probability follows. The literal-writer equivalence holds for the original masked-share amplifier by the same reasoning and §§3.8–3.9.

Without a restriction on transcript width the table can be constant and the public transcript can reveal the entire record $`(z,\xi)`$. An unrestricted private classifier containing the raw keys and reconstruction vectors then gets every formula right. Its alphabet can have $`2^{d+D_j}`$ values. Internal gates whose values are inaccessible from the printed table give another concrete gap in the extractor's hypotheses. The prediction frontier by itself does not select a cheap ordinary table without a witness.

The accompanying finite checker tests pairwise independence, walk bias, the packing and noise-stability identities, conditional Hamming-ball domination, private classifiers on two-party examples, and the integer rounding argument. These checks exercise the finite identities. The asymptotic spectral bound, the unrestricted information decoder and the simultaneous circuit synthesis theorem enter through the mathematical proof.
