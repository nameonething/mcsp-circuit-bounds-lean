# Two global parity measurements for an interactive proof of ordinary circuit hardness

Let $`T`$ be a binary truth table on $`n`$ inputs, and fix gate threshold $`s`$, written here as a numeric parameter. There is a classical interactive proof of $`C(T)\gt s`$ with perfect completeness, soundness error below $`1/3`$, $`\mathrm{poly}(n,s)`$ communication and verifier computation, and **two binary linear measurements of $`T`$**. The two measurements have succinct descriptions. They can be privately chosen before reading $`T`$ and accumulated in one sequential pass using $`2^n\mathrm{poly}(n,s)`$ time for an explicit table. The prover is computationally unbounded and knows $`T`$. Only $`n,s`$ and fresh verifier randomness determine the measuring rows. The verifier reveals its arithmetic challenges in order.

## One occurrence of the table in a quantified formula

Encode size-at-most-$`s`$ circuits by a fixed-length bit string $`c`$ of polynomial length in $`n,s`$. A binary gate code contains two earlier references, its truth table and any signs. A final reference selects the output. Shorter circuits can be padded, including with unused gates. Include the trace bits $`w`$ needed to test a single computation. There are polynomial-size Boolean **formulas** $`\mathrm{Valid}(c)`$ and $`\mathrm{Trace}(c,x,w)`$ for a legal description and its correct trace at $`x`$. For each local reference enumerate its polynomially many legal sources, compare their indices with the code, and use the indicated input or trace bit. Conjoin the local transition checks. This avoids expanding the candidate computation into a formula tree of its own. Let $`w_{\rm out}`$ include a bit constrained by the output reference.

The claim of circuit hardness is exactly

```math
\forall c\ \exists x,w:
\quad \neg\mathrm{Valid}(c)\ \lor
      [\,\mathrm{Trace}(c,x,w)\wedge(T(x)\oplus w_{\rm out})\,].
```

Each block stands for single-bit quantifiers, whose total count is $`q=\mathrm{poly}(n,s)`$. An invalid code is accepted by the first disjunct. For a valid code an accepting witness is a row where its actual output disagrees with $`T`$.

Over a binary extension field $`F`$, arithmetize AND by multiplication, OR by $`a+b-ab`$, negation by $`1-a`$, and XOR by addition. Replace the one table atom by its multilinear extension

```math
\widetilde T(r)=\sum_{z\in\{0,1\}^n}T(z)\prod_{i:z_i=1}r_i
                              \prod_{i:z_i=0}(1-r_i).
```

The resulting quantifier-free polynomial $`P`$ agrees with the matrix of the Boolean formula at Boolean points. Its total degree is bounded by an explicitly known $`D=\mathrm{poly}(n,s)`$, since the other ingredients are polynomial-size formulas and the table atom has degree at most $`n`$. Increase $`D`$ to two if needed. At a non-Boolean point all of $`P`$ can be evaluated in polynomially many field operations once the single value $`\widetilde T(r)`$ is supplied.

## Reduce a false claim to a single value

For a polynomial $`Q`$ use the operators

```math
\begin{aligned}
 R_iQ &= (1-z_i)Q|_{z_i=0}+z_iQ|_{z_i=1},\cr
 \forall_iQ &= Q|_{z_i=0}Q|_{z_i=1},\cr
 \exists_iQ &= 1-(1-Q|_{z_i=0})(1-Q|_{z_i=1}).
\end{aligned}
```

Begin by applying $`R_i`$ at each variable. Quantify variables from the innermost outward, applying $`R_i`$ to every surviving variable after each quantifier. Reductions preserve all Boolean values. The final scalar is the required truth bit. There are $`J=q(q+1)/2+q`$ operators. At the initial reductions each individual degree is at most $`D`$. A quantifier applied to a multilinear polynomial at most doubles the individual degree of a remaining variable, and the subsequent reductions restore multilinearity. Thus every restriction used below has univariate degree at most $`D`$.

Starting with the asserted final scalar one, reverse the operators. At a claimed value of $`O_iQ`$ the prover sends at most $`D+1`$ coefficients for the restriction $`g(Z)=Q(\ldots,Z,\ldots)`$, using the current point for the other coordinates. Check the prescribed formula on $`g(0),g(1)`$ and the current coordinate, if applicable. On success send a fresh uniform field point $`a`$ and replace the claim by $`Q(\ldots,a,\ldots)=g(a)`$. If the old claim was false, a polynomial passing the local consistency test differs from the true restriction. It can agree at the fresh point with probability at most $`D/|F|`$, even conditional on the preceding transcript. The chance of losing a false claim somewhere in this process is at most $`JD/|F|`$. This is the usual degree-reduction proof for quantified Boolean formulas. [Shamir, IP = PSPACE](https://doi.org/10.1145/146585.146609) and [Shen, IP = PSPACE: Simplified Proof](https://www.lirmm.fr/~ashen/mathtext/ip/1992/ip-pspace-simplified.pdf).

At the bottom the prover supplies $`v\in F`$, claimed to equal $`\widetilde T(r)`$ at the final address coordinates. Use $`v`$ to evaluate the public formula $`P`$, and compare with the last claimed value. After $`v`$ is committed, use two independent uniform binary linear functionals $`\lambda_1,\lambda_2:F\to\mathbb F_2`$. For each $`j`$ check the actual table parity

```math
\sum_z T(z)\lambda_j\!\left(\prod_{i:z_i=1}r_i
                               \prod_{i:z_i=0}(1-r_i)\right)=\lambda_j(v).
```

These are precisely the two coordinates $`\lambda_j(\widetilde T(r))`$. A false $`v`$ passes both tests with probability $`1/4`$. When the bottom claim is false, a true $`v`$ leads to rejection by direct formula evaluation. Taking a power-of-two field with $`|F|\gt 16 JD`$ gives soundness at most $`1/16+1/4=5/16\lt 1/3`$. Honest replies pass all checks with certainty. For smaller prescribed error use more independent binary functionals and a larger field.

The order of operators is fixed in advance. The verifier can privately sample all future field challenges and linear functionals before the interaction, compute the final address from them, and make a single pass over $`T`$ for the two parities. It keeps future challenges private until the requisite prover messages have arrived, and keeps the two parity answers private through the final commitment. Each weight is computable from $`z`$ and the stored $`O(n\log|F|)`$ address bits in polynomial time. With a global-parity oracle the verifier's own time is $`\mathrm{poly}(n,s)`$. The procedure counts two parity responses; reading an explicit truth table still costs a full sequential pass.

For $`s=n^2`$, this yields two global measurements with polynomial interactive communication, whereas deciding hardness without a prover takes $`(1+o(1))s\log_2s`$ adaptive parity measurements at the same error. Efficient noninteractive static certificates for all ordinary hard tables remain open.

## Two measurements are optimal for perfect completeness

For $`s=n^2`$ and any fixed number $`k`$ of binary parity queries, every interactive proof with perfect completeness has worst-case soundness error at least $`2^{-k}-o(1)`$, even with arbitrary communication and prover-dependent adaptive queries. The protocol above attains $`2^{-k}+o(1)`$ using $`k`$ final coordinates and a sufficiently large polynomial-size field. In particular **two queries are necessary and sufficient** for perfect completeness and soundness at most $`1/3`$ for all sufficiently large $`n`$.

To prove the lower bound take a field $`K`$ of order larger than $`n^2`$ and binary degree $`O(\log n)`$, fix a nonzero binary linear functional $`\lambda`$, and draw independent uniform $`t_1,\ldots,t_n,\beta\in K`$. Use the easy table

```math
U(x)=\lambda\!\left(\beta\prod_{i:x_i=1}t_i\right).
```

Every sample has size $`O(n\log^2n)\lt n^2`$ for large $`n`$ by conditional multiplication by the fixed constants $`t_i`$. For each nonzero parity of table entries given by a mask $`a`$, the polynomial $`\sum_x a_x\prod_{i:x_i=1}t_i`$ is nonzero since its squarefree monomials are distinct. Its total degree is at most $`n`$. Averaging the character over $`\beta`$ leaves the probability that this polynomial vanishes, at most $`n/|K|\lt 1/n`$. Fourier inversion implies that **every** given rank-$`r`$ affine transcript receives probability at least $`2^{-r}-(1-2^{-r})/n`$ under this one distribution.

Fix any hard table $`T`$ and an honest prover strategy for it. On an easy input let the cheating prover simulate that strategy for $`T`$. Fix the verifier and simulated prover coins. The parity answers along the genuine transcript on $`T`$ specify an affine flat of codimension at most $`k`$, even when the measurements depend on earlier prover replies, table answers and coins. Every easy draw in that flat gives the same complete transcript and is accepted. Average over the coins and over the independent easy draw. Some fixed easy input is accepted with probability at least $`2^{-k}-1/n`$. The same argument multiplies that lower bound by the honest acceptance probability when completeness is imperfect. The lower bound charges only measurements of $`T`$, and assumes the verifier has no additional means of reading the table.
