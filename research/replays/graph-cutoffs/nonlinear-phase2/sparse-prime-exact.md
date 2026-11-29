# Exact recovery from sparse additive encoders over prime fields

Let $`G`$ be an explicit finite abelian group of order $`M`$. A Boolean input $`X`$ gets address $`a_0+\sum_{v\in X}g_v`$, and an arbitrary decoder fits the incidence examples of a graph of maximum degree $`\Delta`$. Put $`J`$ for the ignored vertices, $`S=V\setminus J`$, and $`D_J=\Sigma(J)-\Sigma(J)`$ for the differences of their Boolean subset sums. The support $`S`$ is a cover. The extractor only receives the graph and public additive encoder.

**Theorem.** Fix a prime $`\ell`$ and $`\Delta`$. For $`G=\mathbb F_\ell^r`$ with $`M\le N^{O(1)}`$, suppose every physical column has at most two nonzero coordinates in a common basis. A deterministic polynomial-time algorithm returns a verified cover of size at most $`|S|`$ for every hidden fitting decoder. There is no bound on physical multiplicities or the excess $`|S|-\tau(G_{\rm graph})`$. The common sparse basis is needed only for the proof of the promise.

### Completing a subgroup search with exceptions

More generally suppose $`H\le G`$ satisfies
```math
\{v:g_v\in H\}\subseteq J,\qquad |\{j\in J:g_j\notin H\}|\le b .
```
With a supplied numerical upper bound $`b`$, exact cover recovery takes
```math
M^{O((\Delta+1)^3)}\,2^{O((\Delta+1)b)}\mathrm{poly}(N,M).
```
Use the deterministic heavy-subgroup search of nonbinary-signed-spans.md in the previous continuation. At any node it contracts a candidate subgroup, commits zero-labelled vertices to the independent set when they are independent, and deletes them and their neighbors. It tries a greedy maximal independent set on the remaining $`n'`$ vertices. By the heavy-subgroup theorem, when an unknown subgroup contains at least a fraction $`p'`$ of the remaining nonzero labels, one of the public children proposes a positive-order subgroup inside it. The resulting tree size is $`M^{O((p')^{-3})}`$.

Set $`p=1/(\Delta+1)`$ and use the branching threshold $`p'=p/2`$. Whenever $`n'\le 2b/p`$, solve maximum independent set exactly by enumeration on the residual. Follow a branch whose proposed subgroup is contained in $`H`$. Newly committed vertices belong to $`J`$, and their deleted neighbors do not. If the greedy residual independent set is too small to reach $`|J|`$, the residual still contains more than $`pn'`$ ignored vertices. At most $`b`$ of them lie outside the hidden subgroup. Unless the small residual solver applies, the subgroup therefore contains more than $`pn'/2`$ of the residual labels. There is an honest rank-increasing continuation. Order growth terminates the search, and the successful independent set's complement has size at most $`|S|`$. The algorithm only prunes by public rules and verifies each solution. This proof permits arbitrary $`H`$, including an unknown subgroup smaller than the full signed-sum stabilizer.

Any physical column in $`D_J`$ is ignored. Indeed, assuming an essential $`v`$ had $`g_v\in D_J`$, compare any active-only support omitting $`v`$ with the same support plus $`v`$. Two ignored subsets obtained from the signed difference would make their addresses equal. This forces their outputs equal on every such pair, contradicting essentiality. It follows that any subgroup contained in $`D_J`$ has the required first property.

As one unconditional consequence for general finite abelian groups of bounded exponent $`e`$, the preceding aperiodic-stabilizer result gives a suitable $`H`$ with a public $`b=O(e\log M\log\log(2M))`$. The residual algorithm then takes $`N^{O_{\Delta,e}(\log\log N)}`$ time for polynomial range. A family with $`b=O(\log N)`$ gives polynomial time even when the ambient group exponent grows.

### Filling a subgroup by sparse ignored columns

For $`\ell=2,3`$, the previous exact result covers all columns. Assume $`\ell\ge5`$. Define
```math
c_\ell=8\binom{\ell}{2}(3\ell-4)+\ell-1,\qquad
k=\lceil c_\ell/2\rceil .
```
Esperet, de Joannis de Verclos, Le and Thomassé proved that $`c_\ell`$ linear bases in which every vector has at most two nonzero coordinates suffice to express every vector of the ambient space as a Boolean subset sum of their multiset union. The constant displayed here is at least their Corollary 4 threshold. [Esperet et al., *Additive bases and flows in graphs*, Corollary 4](https://arxiv.org/pdf/1701.03366)

Start with $`H=0`$. We maintain a disjoint collection of already used ignored positions whose signed sums are exactly $`H`$, and coordinates in the quotient in which all remaining physical labels are still at most two-sparse. At a stage let the quotient be $`V`$ of dimension $`d`$, and let $`A`$ consist of all nonzero residual ignored positions. Stop if $`d=0`$ or $`|A|\lt kd`$. Otherwise take a nonzero subspace $`F\le V`$ maximizing $`|A\cap F|-k\dim F`$ among all subspaces including zero. Such a nonzero maximizer exists because the value at $`V`$ is nonnegative. For every $`Y\le F`$,
```math
|(A\cap F)\setminus Y|\ge k(\dim F-\dim Y).
```
The matroid union rank formula applied to $`k`$ copies of the vector matroid therefore gives $`k`$ pairwise position-disjoint bases of $`F`$ from $`A\cap F`$. To see the condition for an arbitrary subset $`X\subseteq A\cap F`$, take $`Y=\mathrm{span}(X)`$. [Edmonds and Fulkerson, *Transversals and Matroid Partition*](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)

Project $`F`$ isomorphically onto a set of $`\dim F`$ ambient coordinate positions. Such positions exist by row rank, and deleting other coordinates preserves two-sparsity. The $`k`$ chosen bases, together with their $`k`$ negatives, yield at least $`c_\ell`$ bases of the prescribed kind. Their Boolean subset sums fill $`F`$. Choosing both signs of a physical column cancels, so this says exactly that signed coefficients in $`\{-1,0,1\}`$ on the original chosen positions fill $`F`$ in the quotient. These positions avoid all previously used positions because their quotient labels are nonzero. Lifting their signed sums and adding the prior $`H`$ gives exactly the inverse image of $`F`$ as the new signed-sum subgroup.

Contract $`F`$ one vector at a time using any one of the chosen sparse bases. To quotient by $`c`$, choose $`i`$ with $`c_i\ne0`$ and send $`x`$ to the coordinates other than $`i`$ of $`x-(x_i/c_i)c`$. The kernel is the line through $`c`$. If $`x_i=0`$, the other coordinates stay as they were. If $`x_i\ne0`$, deleting $`i`$ removes a supported position and subtraction can introduce at most one other position. Thus every two-sparse vector remains two-sparse, including the later members of the chosen basis. Coordinate dimension strictly decreases at every stage.

At termination $`H\subseteq D_J`$ and fewer than $`kr`$ ignored labels lie outside $`H`$ when $`r\gt 0`$. The public exception bound $`b=kr`$ suffices. Applying the previous section proves the theorem, since $`r=\log_\ell M`$ and $`k`$ is constant for fixed $`\ell`$. The extraction algorithm never has to identify the ignored columns or find the sparse basis.

The same reasoning gives an exact conditional implication for arbitrary labels in $`\mathbb F_\ell^r`$. A dimension-independent constant for the usual additive-bases conjecture at $`\ell`$ supplies $`k=O_\ell(1)`$ without sparsity. The argument only uses its corresponding signed-basis assertion.

### Finite replay

Run **python -B check_sparse_prime.py**. It independently tests 3,660 sparse column/vector pairs over $`\mathbb F_5`$ and 16,002 over $`\mathbb F_7`$, checking every shift, line kernel, quotient size and successive signed-sum lift. A 32-vertex incidence instance with one exceptional ignored label yields an independent set of 24 against a greedy baseline of 8. Its public search used 11 nodes and four exact residual completions. This small search takes each entire finite bag as its exact frequency sample. The log is in sparse-prime-verification.md.
