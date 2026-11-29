# Recovering one cover when only the number of active essential inputs matters

Let a finite graph $G$ on $N$ vertices and an arbitrary forward evaluator $`E:2^V\to[M]`$ be given. Suppose some hidden Boolean decoder satisfies

```math
F(X)=d(E(X))= f(|X\cap S|),\qquad F(\varnothing)=0,\quad F(e)=1\quad(e\in E_G).
```

Here $S$ is the essential support. The Boolean pattern $f$ and the set $S$ are both hidden. There is a deterministic algorithm, polynomial in $N$ and $M$, returning a verified cover with at most $|S|$ vertices. It makes only forward calls on inputs of weight at most $`2\lceil\log_2(M+1)\rceil`$. In fact it suffices that the displayed symmetry identity hold on those low-weight inputs. At larger weights $F$ may be an arbitrary function of its essential inputs, including one that breaks every interchangeability suggested by the low-weight data. Graph degree, circuit size and the number of alternations of $f$ are unrestricted. The same search produces a polynomial-size list containing every compatible singleton-positive support with the stated low-weight symmetry.

If the graph is edgeless, output the empty cover. Otherwise $F(\varnothing)=0$ gives $f(0)=0$. If $f(1)=0$, every edge must have both endpoints in $S$. The set of all nonisolated vertices is then a verified cover of size at most $|S|$. Keep it as a fallback and henceforth search the case $f(1)=1$. In that case every member of the represented $S$ is essential by its singleton.

## Finite differences and rank

Put $`D=\lceil\log_2(M+1)\rceil`$ and $K=\min(N,2D)$. Enumerate all binary prefixes $f(0),\ldots,f(K)$ with the specified first two bits. Any needed suffix beyond the hidden $|S|$ can be assigned arbitrarily. There are at most $2^{2D}=O(M^2)$ guesses. Fix one guess.

Consider the first $i$ vertices. Each row of the candidate family is a distinct possible prefix support $`B\subseteq[i]`$ with a common cardinality $h$. A physical test set $`X\subseteq[i]`$ of size at most $K$ has predicted vector

```math
v_X(B)=f(|X\cap B|).
```

For every $`d`$-subset $`A\subseteq[i]`$, write $`m_A(B)=\mathbf1\{A\subseteq B\}`$. Over the rationals,

```math
\sum_{X\subseteq A}(-1)^{d-|X|}v_X(B)=a_d m_A(B),\qquad
a_d=\sum_{s=0}^{d}(-1)^{d-s}\binom ds f(s).
```

If $A\not\subseteq B$, terms cancel in pairs on a missing coordinate. If $A\subseteq B$, group by $|X|$.

For $`h\gt 0`$, put $s=\min(h,K)$ and choose the largest $d\le s$ with $`a_d\ne0`$. The polynomial interpolating $f(0),\ldots,f(s)$ on the integers has degree $d$ by the Newton basis. It is nonconstant since $f(0)\ne f(1)$. Its product with its value minus one is a nonzero polynomial having $s+1$ distinct roots. Thus $2d\ge s+1$.

Let $`L_d`$ be the linear span of the vectors $`m_A`$ with $|A|=d$. Two bounds control the number of distinct candidates when $`\dim L_d\le M`$.

* If $h\le K$, then $2d\ge h$. Write any candidate $B$ as a union of two $`d`$-subsets $A,A'$ of $B$. The entrywise product $`m_A m_{A'}`$ is one on precisely that candidate, since all candidates have the same size. All such products belong to a space of dimension at most $M(M+1)/2$: expand both factors in a fixed basis of $`L_d`$ and multiply pairs of basis vectors entrywise. The candidate unit vectors are independent. In particular there are at most $M^2$ candidates.
* If $`h\gt K`$, then $K=2D$, so $d\ge D$. On every collection of $t$ distinct Boolean points the squarefree monomials of degrees at most $`\lfloor\log_2 t\rfloor`$ span all functions on those points. Consequently, any $M+1$ candidate supports already give degree-$`d`$ rank $M+1$. To lift the smaller degrees to exactly $d$, use common cardinality $h$. For $|A|\le d$, the sum of $`m_{A'}`$ over all $`d`$-sets containing $A$ is $`\binom{h-|A|}{d-|A|}m_A`$. The coefficient is positive.

Here is a proof of the low-degree statement. Scan the squarefree monomials in degree order, breaking ties lexicographically on exponent vectors, retaining the first independent evaluation vectors. All monomials together span the point indicators, so exactly $t$ are retained. If $`m_A`$ is a linear combination of earlier monomials and $u\notin A$, multiply by the coordinate $u$. Terms already containing $u$ have smaller degree than $`m_{A\cup\{u\}}`$, and on other terms adding the common exponent preserves the order. Thus $`m_{A\cup\{u\}}`$ is also dependent on earlier monomials. Every retained degree-$`j`$ monomial has all its $2^j$ divisors retained. Hence $`j\le\lfloor\log_2 t\rfloor`$.

## Finding and using a real address collision

The vectors in $`L_d`$ can be spanned by actual monomial masks in polynomial time, even when $\binom id$ is large. Process the $i$ coordinates in order. For each degree $\ell\le d$ keep a basis of actual monomial evaluations on the candidate supports and their masks. On a new coordinate $u$, merge the old degree-$`\ell`$ basis with the old degree-$`(\ell-1)`$ basis multiplied entrywise by the membership vector at $u$. The merge spans precisely the new space by linearity. Select a linearly independent subset and retain its actual masks. Start with just the empty monomial at degree zero. All basis entries are binary and matrix dimensions are bounded by the number of current candidates. Exact row selection over the rationals has polynomial bit complexity, for instance by fraction-free elimination and the minor size bound.

The implementation works in a prime field with $`p\gt \max(N,2^K)`$. Every chosen integer difference satisfies $`0\lt |a_d|\le2^d\lt p`$. All binomial lifting coefficients remain nonzero because their factorials have arguments below $p$. Both dimension arguments work over this field, including the squarefree-monomial proof. Searching by trial division up to twice the stated bound takes polynomial time in $N,M$ by Bertrand's postulate.

Whenever the candidate group exceeds its bound ($M^2$ if $h\le K$, otherwise $M$), the rank proof supplies $M+1$ independent actual degree-$`d`$ masks. Evaluate the forward map on all subsets of those masks, at most $(M+1)2^d$ calls. The joint prediction vectors on those queried inputs span dimension at least $M+1$ by the finite-difference identity. Thus two queried inputs have the same address but different prediction vectors: otherwise there would be at most $M$ distinct vectors and rank at most $M$. Remove every candidate that disagrees between that pair. Each removal is justified by an observed equal address. Any prefix of a truly compatible support having the guessed pattern survives because all these inputs use only the processed vertices. At least one candidate is removed. Repeat if needed. The case $h=0$ has at most one member.

Begin at the empty prefix, extend each stored support by either choice for the next vertex, group by the new cardinality and prune. After pruning, at most $(i+1)M^2$ supports remain for this guessed pattern, hence each temporary pool and each sequence of pruning rounds have polynomial size. The basis computations, the at most $(M+1)2^K$ queries per round, the $N$ stages and all $O(M^2)$ pattern guesses give polynomial total time and calls. At the final stage test all candidate sets as covers and return the smallest verified result, including the fallback. The true support occurs for its true guess and passes verification. For the listing statement one may retain extraneous candidates.

More explicitly, a new fixed-cardinality group contains at most $2M^2$ candidates, coming from the preceding two cardinalities. Across all prefix stages, cardinalities and pattern guesses, at most $O(N^2M^4)$ deletion rounds occur. Each needs at most $O(NK M^6)$ prime-field operations using ordinary elimination on at most $4M^2$ binary rows of width $2M^2$ per coordinate and degree. Computing all candidate prediction vectors for that round uses at most $O(M^5)$ mask intersections and population counts. Its forward queries number at most $(M+1)2^K=O(M^3)$. A conservative total is $O(N^3K M^{10})$ prime-field operations, $O(N^2M^9)$ further mask operations and $O(N^2M^7)$ forward calls, plus polynomial bookkeeping. Each field element has $O(\log(N+M))$ bits, and each physical mask at most $N$ bits. If $M\le N^C$ and one evaluator call has polynomial cost, these bounds are polynomial in $N$ for every fixed $C$.

The inference concerns the support of the composed wide Boolean function on vertex-indicator inputs. Every edge meets the actual essential support because toggling two ignored endpoints at the empty input would preserve zero. The algorithm need not output that particular support, though its list contains it in the positive-singleton case. An ordinary MCSP instance has a total explicit truth table and a gate threshold. The inference above alone constructs no such instance and proves no new threshold gap for it.

This includes arbitrary unknown symmetric Boolean predicates on an unknown support, for example parity changing at every essential count, irregular unions of weight layers, and thresholds. It assumes the physical interchangeability of the essential variables. General fitting functions need not satisfy it. The finite replay uses opaque address refinements and independently checks the linear algebra and the collisions used for deletions.
