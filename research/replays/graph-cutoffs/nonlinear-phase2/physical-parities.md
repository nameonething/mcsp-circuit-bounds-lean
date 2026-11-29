# One public dictionary for sparse physical Walsh spectra

Let a physical input be $`x\in\mathbb F_2^N`$, $`N\ge1`$. Only forward access to $`E(x)`$, an address with at most $`M`$ different values, is public. A hidden Boolean decoder gives $`F=d\circ E`$, with $`F(0)=0`$ and $`F(e_i+e_j)=1`$ for all edges of a given graph. Its essential support $`S`$ covers every edge. All circuit sizes, graph degrees and support slacks are unrestricted here.

The earlier note *Recovering a cover from a hidden read-once completion*, subsection “Bounded parity width,” already proves deterministic exact-size extraction when $`F`$ depends on a fixed number of physical parity forms. Its forward-collision proof is recalled below. The result here uses one universal set of shifts and a linear feature space over $`\mathbb F_3`$. It also works directly with a sparse modular Walsh spectrum.

**Theorem.** Suppose the $`\mathbb F_3`$ Walsh spectrum of $`F`$ has at most $`s`$ nonzero coefficients, with $`s\ge1`$ an upper bound. In polynomial time in $`N,M,s`$ one can list at most $`Mq^2`$ physical parity coefficients, simultaneously including every frequency of every such compatible function. Here $`q`$ is the least power of two at least two with
```math
q\gt (s-1)(N-1).
```
The procedure only evaluates $`E`$ and compares its returned addresses. If the frequency vectors of the target span dimension at most $`t`$ over $`\mathbb F_2`$, enumeration of their unions gives a verified cover of size at most $`|S|`$ in time $`\mathrm{poly}(N,M,s)(1+Mq^2)^t`$. The returned cover may come from a different tuple than the hidden support.

The dimension of this span equals the codimension of the period subgroup $`\mathrm{Per}(F)=\{w:F(x+w)=F(x)\ \forall x\}`$. Thus a promise of at most $`t`$ physical parity forms allows $`s=2^t`$, even for an arbitrary nonlinear combining function of those forms. The resulting running time is $`2^{O(t^2+t\log(2NM))}\mathrm{poly}(N,M)`$, polynomial for fixed $`t`$ and quasipolynomial for $`t=O(\log N)`$, $`M=N^{O(1)}`$. A supplied smaller $`s`$ can be used instead. A sparsity promise alone permits $`t=s`$.

## Character isolation from a public shift set

The characters $`\chi_u(x)=(-1)^{u\cdot x}`$ take values in $`\mathbb F_3`$. Their Walsh matrix is invertible since its square is $`2^N I`$. Write $`F=\sum_u c_u\chi_u`$, with the Boolean labels embedded in $`\mathbb F_3`$. An input translation by $`w`$ multiplies coefficient $`c_u`$ by $`\chi_u(w)`$. Therefore $`w`$ is a period exactly when $`u\cdot w=0`$ for all $`c_u\ne0`$. This gives the stated codimension identity over $`\mathbb F_2`$, even when an individual nonzero real Walsh coefficient vanishes modulo three. The support is exactly the union of coordinate supports of any basis of the modular frequency span.

Work in $`\mathbb F_q`$ and let $`\mathrm{Tr}`$ denote its absolute trace. Use the physical shifts
```math
w(a,y)_i=\mathrm{Tr}(y a^i),\qquad 0\le i\lt N,\quad a,y\in\mathbb F_q .
```
Repeated shifts are evaluated only once if desired. Associate to $`u`$ the binary polynomial $`P_u(X)=\sum_{i=0}^{N-1}u_iX^i`$. Fix one supported $`u`$. For each other supported $`v`$, the nonzero polynomial $`P_u-P_v`$ has at most $`N-1`$ roots. There is some $`a`$ for which $`P_u(a)`$ differs from all the other supported values. The chosen $`a`$ may depend on $`u`$.

The characters $`y\mapsto(-1)^{\mathrm{Tr}(yb)}`$ for distinct $`b\in\mathbb F_q`$ are orthogonal over $`\mathbb F_3`$. For nonzero $`b`$, multiplication by $`b`$ is bijective and the trace is a nonzero binary linear functional. Indeed its defining polynomial has degree $`q/2\lt q`$ and is nonzero. Thus each nontrivial sign sums to zero, whereas a constant sign one sums to $`q\ne0\bmod3`$. For an isolating $`a`$ this gives
```math
q^{-1}\sum_{y\in\mathbb F_q}(-1)^{\mathrm{Tr}(yP_u(a))}
           F(z+w(a,y))=c_u\chi_u(z).
```
Each translate of $`F`$ is a linear combination over $`\mathbb F_3`$ of the evaluable features $`\mathbf1[E(z+w)=b]`$, indexed by its shift $`w`$ and an address $`b`$. Their common span $`V`$ has dimension at most $`Mq^2`$. Consequently $`\chi_u\in V`$ for every supported $`u`$ of every eligible decoder. No isolating $`a`$, coefficient $`c_u`$ or decoder value is needed by the listing algorithm.

All field operations are deterministic and polynomial in $`q`$. For example, enumerate monic binary polynomials of the required degree until finding an irreducible one, testing divisibility by all monic factors through half its degree. Even this elementary method is polynomial in the explicitly used field size.

## Listing parity characters in a public feature span

Start with the empty prefix vector. At each physical coordinate extend every surviving prefix by both coefficient bits. For a provisional list of $`h`$ distinct prefixes on $`j`$ coordinates, the corresponding Walsh characters on $`\mathbb F_2^j`$ are linearly independent. Choose $`h`$ test inputs on that prefix so the evaluation signatures are independent in $`\mathbb F_3^h`$.

The test inputs can be found in polynomial time in $`j,h`$. Start with the evaluation row at zero, the row of all ones. Multiply each retained row coordinatewise by the known signs of a physical unit input, retaining a new actual row when it increases rank. This corresponds to adding that unit to the row's test input. If the span stops growing, it is invariant under each coordinate sign multiplication and contains the row for every physical input. Character orthogonality makes its dimension $`h`$. Thus each retained row need be processed only once and at most $`jh`$ extensions are tested.

Complete each test input by zero outside the prefix. Evaluate all public translates and form the restricted feature columns, grouping rows with the same returned address for each shift. Retain a provisional parity vector precisely when its signature belongs to their column space. The $`h`$ signatures are independent, so at most $`\dim V\le Mq^2`$ survive. The prefix of a true character in $`V`$ passes because the same linear combination of features works on the chosen test rows. This proves the list bound by induction. The list can include additional frequencies that pass the finite tests.

For a target of frequency rank at most $`t`$, some at most $`t`$ listed frequencies form a basis of the actual span. The union of their coordinate supports is $`S`$. Try all unions of at most $`t`$ listed vectors and retain the smallest verified cover. For $`F=0`$, the empty union suffices. This step explains both the cover guarantee and the dependence on $`t`$.

## How many parity directions can compatible sparse decoders jointly use?

For any family of Boolean functions $`F_1,\ldots,F_\ell`$ factoring through the same $`E`$, each with modular Walsh sparsity at most $`s`$, the joint span of their true frequency vectors has dimension at most
```math
s\,H(E(X))\le s\log_2 M
```
for uniform $`X`$. This applies to the actual spectra; the public list may include extra directions.

For one function with $`h\le s`$ supported frequencies, select $`h`$ shifts with independent Walsh rows on those frequencies, as in the preceding test-set construction. The $`h`$ Boolean values at the translated inputs determine all the supported character values at the original input by inverting that matrix with its nonzero coefficient factors. If $`B`$ is a basis of the previously accumulated frequency span and $`m`$ new independent directions are added, their signs carry $`m`$ bits of conditional entropy given $`BX`$. Hence
```math
m\le\sum_{i=1}^h H(F_j(X+w_i)\mid BX)
  =h H(F_j(X)\mid BX)
  \le s H(F_j(X)\mid F_1(X),\ldots,F_{j-1}(X)).
```
Uniform translation shifts $`BX`$ by a constant, giving the equality. $`BX`$ determines all previous functions, giving the last inequality. Summing by the entropy chain rule proves the bound. The zero function adds no directions.

## Compiling a common linear map without knowing any decoder

There is a deterministic construction of a single public linear map of rank at most $`s\log_2 M`$ through which **every** compatible Boolean function of modular sparsity at most $`s`$ factors. Its output range has at most $`M^s`$ values. This statement concerns all such compatible functions, regardless of their values on graph examples. It uses a numerical upper bound $`M`$ on the public address range.

Start with the public character list. Enumerate every $`\mathbb F_3`$ polynomial of at most $`s`$ characters from it, with each used coefficient equal to $`1`$ or $`2`$. Here the polynomial is a linear combination of characters. Retain it if it takes only the Boolean values $`0,1`$. This test needs at most $`2^s`$ inputs: select physical unit vectors whose images span the evaluation map of the chosen linear forms, and enumerate their subset sums. The list includes all genuinely compatible sparse Boolean functions, along with candidates that may fail address consistency.

If the joint rank of the candidate frequencies is too large, greedily select candidates that increase the rank, stopping at the first rank $`R`$ with $`2^R\gt M^s`$. Then $`R\le s\log_2 M+s`$, since one candidate contributes at most $`s`$ dimensions. Consider the joint Boolean output vector of the selected candidates as its own address encoder. All selected functions factor through it. The entropy bound just proved forces that joint output to take more than $`M`$ different values. Enumerate one physical input for each value of a basis of the $`R`$ frequency forms, again using unit columns. Among no more than $`2^sM^s`$ inputs one obtains $`M+1`$ different joint patterns.

Query the original $`E`$ at one representative of each of these $`M+1`$ patterns. Two representatives have the same address and different joint output. Discard from the entire candidate list every polynomial that separates the pair. At least one selected polynomial disappears, and each truly compatible function survives. When the joint rank drops to the target, take a basis of the surviving frequencies as the rows of the public map. It determines every surviving candidate. Some survivors may still fail compatibility elsewhere.

The initial number of polynomials is at most $`\sum_{j=0}^s 2^j\binom{Mq^2}{j}`$. There are at most this many pruning rounds, each polynomial in that list size, $`N`$, and $`2^sM^s`$. The full running time is $`(2NM)^{O(s)}2^{O(s\log(s+1))}`$. The common map can be used as a public XOR encoder for any problem to which the compatible sparse completion applies.

## Relation to the earlier collision proof

If $`\dim(\mathbb F_2^N/\mathrm{Per}(F))=p\le t`$, some $`p`$ physical unit coordinates span that quotient. Try all choices up to size $`t`$. For an honest choice let $`W`$ be the subspace they generate and consider the tuple $`A(x)=(E(x+w):w\in W)`$. A collision $`A(x)=A(y)`$ gives equal $`F`$-values across corresponding translates representing every quotient point. Hence $`x+y`$ is a period. The tuple range has size at most $`K=M^{2^p}`$.

For completeness, the following streaming construction works for any forward map $`A`$. Maintain independent collision differences $`D`$ and a complementary subspace $`U`$ spanned by physical unit coordinates among the processed positions, on which $`A`$ is injective. Append a new physical unit to $`U`$. If there is a collision on this enlarged cube, its nonzero difference is independent of $`D`$. Add it to $`D`$ and remove any physical unit appearing in that difference from the basis of $`U`$. This restores the direct sum on the processed coordinate space. Repeat until the smaller cube is injective. The initial enlarged cube has at most $`2K`$ points, and each subsequent cube is a subset of it, so its evaluations are reused. After $`N`$ steps the annihilator of $`D`$ contains all parities constant on $`A`$-fibers and has at most $`K`$ members. On the honest shift choice it contains $`\mathrm{Per}(F)^\perp`$. Taking unions from $`t`$-tuples proves the old fixed-width guarantee. The new dictionary replaces the compound range and the coordinate guesses by a linear feature dimension polynomial in the sparsity.

## Replay

Run **python -B check_physical_parities.py**. The program uses only the standard library. It compares the streaming certificate with direct compatible parities for all 6,561 ternary three-input maps; it tests the universal extractor on all 256 binary maps and every thirteenth ternary map at that input width. Across those 761 encoders it checks 6,349 compatible graph/decoder instances and 2,288 joint-rank inequalities. It verifies individual isolation of all 560 three-frequency sets on four coordinates and all trace-character orthogonality equations over $`\mathbb F_8`$.

On a nonlinear, tagged four-to-one multiplexer, the true rank is six and the modular sparsity is 17. The 34-candidate list gave a three-vertex cover against a six-coordinate hidden support. A separate forward-only computation on 20 physical bits received eight candidate frequencies out of $`2^{20}`$ and returned ten vertices against support size fifteen, with no decoder or period vectors supplied to the extractor.

The common-map compiler was checked against every compatible two-sparse decoder of every binary three-bit map. This used 112 actual address-collision certificates. In a six-input example the public addresses consist of the first bit and the majority of the other five. At $`s=2`$ the provisional candidate directions had rank six. Two witness pairs reduced this to rank two, retaining all four genuinely compatible sparse Boolean functions. The eight surviving candidates illustrate why the public factorization conclusion concerns containment.
