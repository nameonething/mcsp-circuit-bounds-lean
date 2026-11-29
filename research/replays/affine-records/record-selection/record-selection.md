# Selecting outsider indices in the encrypted-record reduction

Fix an approximation factor $`h\ge1`$. Under H1, H3 and H4 of §§2.1 and 2.17 of the supplied Levin–MCSP monograph, unrestricted SAT reduces to one ordinary total single-output MCSP instance with $`m+O(\log m)`$ bits of advice at source length $`m`$. The earlier independent-sampling calculation gives $`m/\alpha+O(m/\log m+\log m)`$ bits, where $`\alpha`$ is the demi-bit exponent. At the constructed list length $`t`$, the new advice count exactly attains the worst-case optimum in whole bits for $`2^m`$ independent sources when the only information about their bad sets is their size. For indexed incidence-planar 3-SAT, an NP-complete source, the advice is $`O(m/\log m)`$. In a second result, a low-degree condition on the actual bad outsider indices gives a uniform deterministic writer with zero advice. The condition permits a positive power of the key length in exceptions. Its validity for arbitrary NO record instances remains open.

## The record interface

All logarithms are binary. The monograph’s H1 is constant-rate bounded-time description hardness of a two-sided locally certified key, H3 is exponential security of a uniform one-bit-stretch demi-bit against nondeterministic circuits, and H4 is a short, perfectly sound, perfectly complete, witness-indistinguishable proof for the compact record relation. Use the existing graph reduction and fix its constants. Let $`n`$ be the padded graph order, $`N=n^{b+1}=2^k`$ the number of raw key bits, $`d=Ck`$ the auxiliary seed length, and $`S=\lceil C_sN/(\tau k)\rceil`$ the shared YES circuit budget. We may take $`C`$ to be an integer and any sufficiently small fixed rational $`0\lt \alpha\lt 1`$ for H3. Use

```math
D=2^d,\qquad K=\left\lfloor 2^{d+1-\alpha d}\right\rfloor.
```

All bounds are at sufficiently large lengths. The writer enumerates the range of $`g_d:\{0,1\}^{d}\to\{0,1\}^{d+1}`$ and the lexicographically first $`D`$ nonimages. Write $`y(i)`$ for the nonimage of rank $`i`$, $`0\le i\lt D`$. Enumeration is polynomial in the source length for any fixed polynomial graph padding. For a NO graph $`E`$, put

```math
B_E=\{i\in[D]:\mathrm{CC}(F_{y(i),E})\le 2hS\}.
```

The record argument proves $`|B_E|\le K`$. On YES a single circuit of size at most $`S`$ computes all nonimage slices when the actual word $`y`$ is supplied on wires. For a list $`L`$ of $`t`$ ranks, the writer stores their actual $`(d+1)`$-bit words and prints the complete table $`U(j,x,\pi)=F_{y(L_j),E}(x,\pi)`$ with cutoff $`2S`$. Repeat a present entry for selector padding, if needed. With $`t(d+1)=o(S)`$, the ordinary multiplexer uses the remaining budget. A NO graph for which $`L\not\subseteq B_E`$ has $`\mathrm{CC}(U)\gt 2hS`$ by fixing $`j`$. We only use this sufficient test for hardness of the concatenation. The graph construction and asymmetric record argument adapt Hirahara and Ilango. [Hirahara and Ilango, Theorem III.6 and §V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

## Optimal bit count in the cardinality model

Let $`M\ge1`$ be a known upper bound on the number of NO inputs of the length, using $`M=2^m`$ for SAT. If all lists are independent of the particular input, an upper bound on the number of *distinct* bad sets also suffices. In the cardinality-only model the sets can be chosen adversarially and independently. Suppose there are $`A`$ advice strings, and the list selected by string $`a`$ on input $`x`$ has at most $`t`$ entries. Even if the list may depend on $`x`$, every selection scheme with

```math
A\le M\lfloor K/t\rfloor
```

can be defeated by $`M`$ sets of size at most $`K`$. Partition its $`A`$ choices into at most $`M`$ groups, each of size at most $`\lfloor K/t\rfloor`$. For each group assign one source and let its bad set contain the union of the lists for this source and the advice strings in its group. Each group’s union has size at most $`K`$. Thus no common advice succeeds. This is a lower bound for the interface with $`M`$ independent sources. It gives no gate lower bound or advice lower bound for the actual structured record problems, where combined tables might also be hard even if every slice is easy.

For an upper bound, seek a bipartite graph with advice strings on the left and dictionary indices on the right. Each advice consists of its $`t`$ neighbors. If every set of $`b_0`$ left vertices has more than $`K`$ distinct neighbors, any bad set traps at most $`b_0-1`$ vertices. Hence $`A\gt M(b_0-1)`$ guarantees a globally successful left vertex. This argument makes no computational demands on finding a bad set.

Use the explicit expander of Guruswami, Umans and Vadhan. For $`L`$ left vertices, positive integer $`K_{\max}\le L`$, and fixed $`0\lt \theta,\varepsilon\lt 1`$, every nonempty set of at most $`K_{\max}`$ left vertices has at least a $`1-\varepsilon`$ fraction of its total degree in distinct neighbors. Its degree $`t`$ is a power of two bounded by $`O_{\theta,\varepsilon}((\log L\log K_{\max})^{1+1/\theta})`$. The right side has at most $`t^2K_{\max}^{1+\theta}`$ vertices. A neighbor can be constructed in time polynomial in $`\log L`$ and $`\log t`$, including deterministic finite-field construction. The theorem also imposes $`\theta\lt \log x/\log\log x`$, $`x=(\log L\log K_{\max})/\varepsilon`$, which holds for every fixed choice here at all large lengths. Write the chosen rational security exponent as $`\alpha=u/q`$ in lowest terms and set $`\varepsilon=1/(4q)`$. [Guruswami, Umans and Vadhan, Theorem 3.5 and its explicitness proof](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/PV-condenser.pdf)

First construct the expander on $`L=2^{m+\lceil\log(K+1)\rceil+2}`$ potential left vertices and take $`K_{\max}=K+1`$. Fix $`\theta=\alpha/4`$ and $`c=1+1/\theta`$. Then $`g=1-(1-\alpha)(1+\theta)\gt 0`$. Fix the record constants, including $`C`$ and $`b`$, **before** choosing the polynomial source-to-graph padding. Take a common power-of-two graph order sufficiently large that $`\log N/\log m\to A_0`$ for a fixed $`A_0`$ satisfying

```math
A_0\gt c+1,\qquad g C A_0\gt 2(c+1),
\qquad (1-\alpha)C A_0\gt c+1 .
```

Increase $`A_0`$ if necessary to dominate the original graph-size padding requirement. For example use $`n=2^{\lceil A_0\log(m)/(b+1)\rceil}`$. Fill the order by disjoint graph copies and isolates as in the source. Since $`\log L=m+O(\log m)`$ and $`\log(K+1)=O(\log m)`$, this gives $`t\le m^{c+o(1)}`$; the fixed multiplicative constant in $`\log N`$ does not change $`c`$. Consequently $`t(d+1)=o(S)`$, $`t=o(K)`$, and

```math
\log(t^2(K+1)^{1+\theta})
\le 2(c+o(1))\log m+(1+\theta)((1-\alpha)d+O(1))\lt d.
```

The right vertices therefore embed in the dictionary by their integer labels. The same fixed graph works for all left label subsets. For implementations one may use a smaller rational exponent with $`1/\theta`$ integral and choose the padding correspondingly; the needed floors for rational exponents are computable by integer powering and integer roots.

Set $`G=\lfloor K/((1-\varepsilon)t)\rfloor`$, $`b_0=G+1`$, eventually at most $`K+1`$. Every $`b_0`$ left vertices have at least $`(1-\varepsilon)b_0t\gt K`$ distinct right neighbors. Keep the first $`2^a`$ left vertices where

```math
a=\left\lceil\log(MG+1)\right\rceil.
```

They fit in the original left side, since $`M\le2^m`$ and $`t\ge2`$. At most $`MG`$ choices are trapped on at least one NO input. Select one advice string outside this union, once per length. The writer computes its $`t`$ neighbors, enumerates their actual nonimage words, and emits the one table described above. All computations are deterministic polynomial time given this advice. Finite exceptional lengths may be hardwired. The proof establishes the existence of that advice without computing it in polynomial time.

Put $`F=\lfloor K/t\rfloor\ge1`$. For arbitrary $`M`$, $`\varepsilon\le1/4`$ gives $`G\lt \tfrac43(F+1)\le2F+1`$, hence $`G\le2F`$ and the gap from $`\lceil\log(MF+1)\rceil`$ is at most one bit. For $`M=2^s`$ the count is **exactly** optimal. Let $`j=\lfloor 1+(1-\alpha)d-\log t\rfloor`$. Since $`t`$ is a power of two, the fractional part inside the floor belongs to $`\{0,1/q,\ldots,1-1/q\}`$. It follows that $`2^j\le F`$, with $`j\ge0`$ eventually, and

```math
G\le \frac{2^{j+1-1/q}}{1-\varepsilon}\lt 2^{j+1}.
```

The strict inequality follows from $`1-2^{-1/q}\ge(\ln 2)/(2q)\gt 1/(4q)`$. Thus $`F,G`$ lie in the same dyadic interval, and both the upper and the worst-case lower advice counts equal

```math
s+j+1 = s+\lfloor 1+(1-\alpha)d-\log t\rfloor+1 .
```

For $`M=2^m`$ this is $`m+\log(K/t)+O(1)=m+O(\log m)`$. More generally a supplied bound $`M=2^{s(m)}`$ gives $`s(m)+O(\log m)`$ bits. The comparison fixes the same list length $`t`$; the construction pays a larger polynomial list and polynomial graph padding than the iid proof. The monograph's $`O(\log m)`$-advice result for $`\mathrm{NP}\cap\mathrm{coNP}`$, and its SAT variant with an additional oracle-hardness premise, address different quantifiers.

## Bounds for indexed 3-SAT sources

Suppose a deterministic polynomial-time normalization replaces a source by an equivalent instance and at length $`m`$ its normalized outputs have descriptions of at most $`s(m)`$ bits under a fixed decoder. The record graph reduction is applied **after** normalization, at a common graph order fixed by the original $`m`$. At most $`2^{s(m)+1}`$ distinct record graphs occur. The preceding construction gives $`s(m)+O(\log m)`$ common advice bits. A normalization may return a previously decided YES or NO directly. There is no requirement that different presentations of the same formula normalize identically. Output descriptions of bounded length suffice.

Consider the explicit indexed format for $`\ell`$ ordered three-literal clauses, with one sign bit and $`w=\lceil\log(3\ell+1)\rceil`$ variable-index bits per occurrence and an $`O(\log\ell)`$-bit length header. Excess variable names can always be renamed prior to this encoding. Its raw length is $`m=(3+o(1))\ell\log\ell`$; the constants below concern this representation. Sort the literals in each clause, and sort and deduplicate the clauses. There are $`O(\ell^3)`$ possible clause types and a set of at most $`\ell`$ types has a description of length $`(2+o(1))\ell\log\ell`$ by the elementary binomial-sum bound. More explicitly, the sum through $`\ell`$ is at most $`(\ell+1)(eQ/\ell)^\ell`$ for a fixed upper bound $`Q=\Theta(\ell^3)`$ on the number of types. Ordinary indexed 3-SAT therefore needs at most $`(2/3+o(1))m`$ advice bits under H1, H3 and H4. Polynomial-time sorting gives the normalized formula; the reduction does not need a ranking of all normalized outputs.

There is a more sensitive code using the variable–clause incidence multigraph. Discard unused variables. With $`v`$ variables, $`\ell`$ clauses, $`e`$ literal occurrences and $`c_0`$ connected components, its cycle rank is $`\beta=e-v-\ell+c_0`$. Traverse a deterministic rooted spanning forest, using any fixed input-order tie breaker. The preorder numbering specifies the normalized vertex names. Encode the ordered forest by matched parentheses, one variable-or-clause type per vertex, and one literal sign per tree edge. For each clause in traversal order give its number of nontree occurrences (two bits when its size is at most three), then their signs and the index of each variable endpoint. No original literal positions are needed. This reconstructs an equivalent normalized formula, including repeated variables or clauses. With $`p=v+\ell`$, the code costs

```math
4p-c_0+2\ell+\beta(w+1)+O(\log(\ell+2))
=\beta\log(3\ell)+O(\ell+\log(\ell+2)).
```

The final term includes the two size parameters. For a source family with known common cycle-rank bound $`q(\ell)`$, this gives $`q(\ell)\log(3\ell)+O(\ell)`$ advice bits. In particular $`q(\ell)=o(\ell)`$ gives $`o(m)`$ advice.

For three literals on distinct variables per clause and at most four occurrences per variable, first solve each component with at most $`\lfloor\log(\ell+2)\rfloor`$ clauses by enumerating its at most $`3\log(\ell+2)`$ variables. If any such component is unsatisfiable the reduction returns a fixed NO. Otherwise discard them. In the remaining formula with $`\ell'\le\ell`$ clauses there are at least $`3\ell'/4`$ used variables and at most $`O(\ell/\log\ell)`$ components. Hence $`\beta\le 5\ell/4+O(\ell/\log\ell)`$ and the common advice is at most $`(5/12+o(1))m`$. This holds on the entire standard NP-complete bounded-occurrence source with the stated indexed format. [Tovey, Theorem 2.3](https://doi.org/10.1016/0166-218X(84)90081-7)

**Incidence-planar 3-SAT uses $`O(m/\log m)`$ advice.** Use the spanning-tree representation of planar graphs introduced by Turán, recording the extra literal signs and vertex types. Obtain a planar embedding in polynomial time. Parallel incidences, if present, can be placed side by side along the embedded edge of the underlying simple graph. Consider each nontrivial connected component on the sphere. Inherit an ordered rooted spanning tree from the embedding, and cut the sphere along a thin regular neighborhood of this tree. The complementary closed disk contains the interiors of the nontree edges as disjoint arcs. Their endpoints, in the order they occur on the tree contour, are therefore noncrossingly matched. Choose a root corner and direction deterministically. The plane tree code determines its $`2f`$ contour corners across all components, where $`f=p-c_0`$ counts the tree edges. Every component has at least one edge after deleting unused variables and handling any empty clause directly. [Turán, On the Succinct Representation of Graphs](https://doi.org/10.1016/0166-218X(84)90126-4) · [Boyer and Myrvold, planar embedding algorithm](https://doi.org/10.7155/jgaa.00091)

Use $`2p`$ forest-shape bits, $`p`$ type bits and $`f`$ tree-edge signs. Give the number of nontree endpoints in each corner in unary with a delimiter, totaling $`2\beta+2f`$ bits. In this ordered endpoint list, write an opening bit at the first end of an arc and a closing bit at the second end. Noncrossing implies the closing end pairs with the most recent unmatched opening, so $`2\beta`$ bits specify every arc. Store its sign at its opening, using another $`\beta`$ bits. The whole description, with global size fields, costs at most

```math
3p+3f+5\beta+O(\log\ell)
\le 3p+5e+O(\log\ell)
\le 27\ell+O(\log\ell).
```

The normalized formula defined by the contour is computable with polynomial work. The common advice is $`O(\ell)=O(m/\log m)`$ for this NP-complete source. Lichtenstein proves hardness with an additional planarity condition involving the variables, which implies incidence planarity. Clauses of one or two literals can be padded by repeating a literal, preserving satisfiability and planarity. This gives a concrete sublinear bound for a natural NP-complete subclass. Composing a reduction from another SAT encoding into planar 3-SAT charges the new clause count. No sublinear bound for arbitrary unrestricted SAT encodings follows from polynomial equivalence. The older iid estimate combined with this planar normalization also gives the sublinear order, with a $`1/\alpha`$ coefficient on the logarithm of the number of normalized sources. [Lichtenstein, Planar Formulae and Their Uses](https://doi.org/10.1137/0211025)

## A uniform hitting rule under a low-degree condition

Identify ranks with $`\mathbb F_2^d`$ in ordinary binary order. For $`0\le r\le s\le d`$, let

```math
H_s=\{i:|i|\le s\},\quad
V(d,s)=\sum_{j=0}^{s}\binom dj,\quad
\Delta(d,r,s)=V(d-r,s-r).
```

The minimum number of ones on $`H_s`$ of a nonzero Boolean polynomial of degree at most $`r`$ is exactly $`\Delta(d,r,s)`$. Use the squarefree representation. If the actual degree is $`e\le r`$, choose a monomial on a set $`I`$ of size $`e`$ with coefficient 1. For every fixing of the outside variables, the sum over all assignments to $`I`$ is 1 modulo 2: the mixed derivative is that coefficient. When the outside Hamming weight is at most $`s-e`$, the entire fiber lies in $`H_s`$. The disjoint fibers give at least $`V(d-e,s-e)`$ ones. This is at least $`V(d-r,s-r)`$, since the larger count includes outside strings having any fixed additional $`r-e`$ positions equal to one and at most $`s-r`$ ones elsewhere. A single degree-$`r`$ monomial attains the bound, including $`r=0`$.

**Uniform record consequence.** Choose parameters $`r=r(d), s=s(d)`$ computable in polynomial time with $`V(d,s)(d+1)=o(S)`$. Suppose for each sufficiently large NO graph $`E`$ there exists a nonzero degree-at-most-$`r`$ Boolean polynomial $`P_E`$ with

```math
|B_E\cap\{i:P_E(i)=1\}|\lt \Delta(d,r,s).
```

The polynomial and its exception set may depend on $`E`$ and need never be found. The writer takes exactly the ranks in $`H_s`$, looks up their raw words $`y(i)`$, and emits their ordinary record table with cutoff $`2S`$. Some selected point of $`\mathrm{supp}P_E`$ survives outside $`B_E`$ by the exact minimum just proved. This yields a uniform deterministic one-query scalar reduction for the stipulated source family, or for unrestricted SAT if the condition holds on every graph its reduction produces.

For example any $`B_E`$ contained in an arbitrarily oriented proper affine flat satisfies the condition with $`r=s=1`$, using only $`d+1`$ selected ranks. More generally, a union of $`r`$ proper affine hyperplanes admits the product of their affine equations when their union is a proper subset of the cube. Extra bad points are allowed up to $`\Delta-1`$. The case $`s=r`$ is optimal for universal hitting of this polynomial class: the evaluation matrix on any shorter list has fewer rows than the dimension $`V(d,r)`$ of the squarefree coefficient space, leaving a nonzero polynomial vanishing on it. The ball $`H_r`$ has this dimension and meets every nonzero polynomial. For larger $`s`$ equality at $`\Delta`$ exceptions can fail by including the complement of a degree-$`r`$ monomial’s support and its $`\Delta`$ points on $`H_s`$ in an abstract bad set. For the record cardinality cap the even smaller abstract choice $`B_E=H_s`$ already witnesses equality for that monomial whenever $`V(d,s)\le K`$.

For constants $`0\lt \rho\lt \sigma\lt 1/2`$ with $`C h_2(\sigma)\lt 1`$, take $`r=\lfloor\rho d\rfloor`$, $`s=\lfloor\sigma d\rfloor`$, where $`h_2`$ is binary entropy. The selected list has at most $`2^{d h_2(\sigma)}\le N^{C h_2(\sigma)}`$ words, so lookup costs $`o(S)`$. Stirling's estimate gives

```math
\log\Delta = \big((1-\rho) h_2((\sigma-\rho)/(1-\rho))+o(1)\big)d.
```

Thus an unknown polynomial of degree linear in the index length may have a positive power of $`N`$ in bad exceptions. For $`s\ge r`$, the argument includes the endpoints $`r=s`$, $`r=0`$, and $`s=d`$, although the full ball at $`s=d`$ need not meet the record storage budget.

The condition is imposed on dictionary **ranks**. Density alone cannot imply it: whenever $`V(d,s)\le K`$, the abstract set $`H_s`$ satisfies the density bound, traps the whole list, and violates the strict inequality for every such polynomial. In the chosen record regime $`C`$ can also be taken so large that $`\alpha C\gt 1`$ and $`(1-\alpha)C\gt 1`$, which ensures $`V(d,s)\ll K`$.

Moving a vanishing assumption to the raw auxiliary space encounters H3. A nonzero degree-$`r`$ polynomial on $`d+1`$ actual output bits has density at least $`2^{-r}`$ by the full-cube bound. Its squarefree expression gives an ordinary binary circuit of size $`O((r+1)V(d+1,r))`$. If $`r\lt \alpha d`$ and this number is at most $`2^{\alpha d}`$, its vanishing on the entire range of $`g_d`$ contradicts H3. These inequalities hold for the fixed $`\rho,\sigma`$ above when $`h_2(\sigma)\lt 1/C\lt \alpha`$, for all large $`d`$. The proof about ranks avoids this issue because only the writer constructs the lexicographic dictionary. H1, H3 and H4 alone have not been shown to force the proposed algebraic structure.

## Finite checks

Running `python check_selection.py` uses only the Python standard library. It enumerates all nonzero coefficient vectors for the indicated pairs $`0\le r\le d\le5`$ with at most 16 monomials, checking 400,396 restricted weights from 166,406 polynomial/degree cases and all 50 exact minima. In a 16-rank nonimage dictionary, it checks 2,790 actual affine-equation/outlier choices using 11 selected words. Three outliers always leave a hit, and a four-outlier example traps all 11.

For a separate finite advice test, use the 25 affine lines on four evaluation points over $`\mathbb F_5`$, with 20 possible point-symbol neighbors. Every three lines have at least nine neighbors. The script checks all 2,300 triples and all 125,970 subsets of size eight: 83,170 trap zero lines, 40,100 trap one and 2,700 trap two. Four bad sets can trap at most eight lines, so any nine candidate lines suffice. Conversely, any eight lists of size four, including source-dependent lists, can be trapped by four bad sets of size eight. The replay exercises the finite counting principles independent of the asymptotic record hypotheses.

Using integer roots for the exact cardinality cap, the arithmetic replay checks the optimal whole-bit rounding in 110,748 dyadic-source cases and the one-bit general bound in another 110,748 cases. It covers every reduced positive exponent below one with denominator at most 12, index lengths through 48, and every power-of-two list length between two and the cap.

The incidence-code test round trips 3,136 signed formulas with two ordered three-literal clauses on up to three variables. It checks the exact code length, the cycle rank and the decoded formula, then compares truth values on 20,384 paired assignments.

The companion `check_planar.py`, called by the same command, enumerates all 330 rotation systems of a star, a triple of parallel edges, $`K_{2,3}`$, the cube and $`K_{3,3}`$. It finds eight spherical embeddings and independently decodes the exact signed graph in 13,120 round trips covering all 800 planar embedding/spanning-tree pairs. Every rotation system of $`K_{3,3}`$ fails the sphere test.
