# Recovering a cover from a hidden read-once completion

Let $`H=(V,E_H)`$ have $`N`$ vertices and let a public evaluator $`E`$ map the Boolean cube on $`V`$ to at most $`M\le N^{O(1)}`$ addresses. The wide sample prescribes $`F(0)=0`$ and $`F(e_u+e_v)=1`$ for each edge. An unspecified decoder $`D`$ makes $`F=D\circ E`$. Its essential support $`S`$ is a vertex cover. The algorithms here only evaluate $`E`$ on explicit strings, operate on the given graph, and return verified covers. They work with arbitrary nonlinear encoders and decoders. The writer can be evaluated at all trial budgets if the successful budget is unknown.

## Exact extraction for normalized read-once formulas

Suppose $`F`$ is a read-once formula whose essential leaves are $`x_v`$, $`v\in S`$, and whose internal gates are OR and XOR. In deterministic polynomial time one can list at most $`M^2`$ supports, one of which is $`S`$. Consequently a verified cover of size at most $`|S|`$ can be recovered.

**Consequence at the exact gate threshold.** On any graph with an edge, if some decoder yields a fitting circuit of at most $`\tau(H)-1`$ ordinary gates, the algorithm finds a minimum cover in deterministic polynomial time for that instance and evaluator. A circuit with $`g`$ binary gates has at most $`g+1`$ essential inputs. The fitting support $`S`$ is a cover, so here $`|S|=\tau(H)`$ and equality holds in the gate bound. Prune unused vertices. The connected input–gate graph has at most $`2g`$ input wires and at least $`g+|S|-1=2g`$, hence has equality, is a tree, and uses each essential input exactly once. A minimum cover is inclusion-minimal. Every $`v\in S`$ has a neighbor $`u\notin S`$, so $`F(e_v)=F(e_u+e_v)=1`$. Normalize each intermediate wire by XORing its value at zero into its gate truth table and its parent's truth table. The normalized zero input gives zero at every node. Each singleton below any node must make that node output one, or its path to the root could not change the output. Thus a binary gate sees $`00\mapsto0,\ 10\mapsto1,\ 01\mapsto1`$. Its two possibilities are OR and XOR. A single essential input and graphs without edges are handled directly.

### Coefficients over three elements

Write the unique real multilinear polynomial agreeing with $`F`$ on the cube and denote its coefficient on $`\prod_{i\in T}x_i`$ by $`c_T`$. For nonempty $`T`$,

```math
c_T=\sum_{A\subseteq T}(-1)^{|T|-|A|}F(1_A)
=\begin{cases}
0,&T\not\subseteq S,\cr
(-1)^{|T|-1}2^{b(T)},&T\subseteq S
\end{cases}
```

for a nonnegative integer $`b(T)`$. To see this, pin all inputs outside $`T`$ to zero. A gate with one zero child reduces to the other child. If $`T\subseteq S`$, the pruned tree has exactly the leaves of $`T`$. Both gates have polynomial $`x+y-\lambda xy`$, with $`\lambda=1`$ for OR and $`\lambda=2`$ for XOR. At each binary node the full monomial comes from the product of the disjoint child monomials, and its coefficient is their product times $`-\lambda`$. Thus $`b(T)`$ is the number of binary XOR nodes in the pruned tree.

Work over $`\mathbb F_3`$, where both nonzero elements square to one. With $`d_a=D(a)`$ and public $`L_T(a)=\sum_{A\subseteq T:E(1_A)=a}(-1)^{|T|-|A|}`$, this gives

```math
\mathbf 1[T\subseteq S]=c_T^2
=\sum_{a,b}L_T(a)L_T(b)d_a d_b .
```

Use the constant row $`1`$ for $`T=\varnothing`$. This row is also representable in the same tensor dimension after using a public known-positive address. Indeed, any fixed graph edge gives $`a_+=E(e_u+e_v)`$ with $`d_{a_+}=1`$. For the empty-set row set its feature equal to the $`a_+,a_+`$ coordinate vector. An alternative valid for every graph is to combine the symmetric columns for $`a,b`$ and $`b,a`$, then append one constant feature. This uses at most $`\binom{M+1}{2}+1\le M^2`$ columns for $`M\ge2`$. For $`M=1`$ the composed function is constant and its support is empty.

### A separating set of small monomials

Let $`\mathcal X`$ be any $`k`$ distinct binary points in dimension $`n`$. In polynomial time one can construct a downward-closed family $`\mathcal B(\mathcal X)`$ of $`k`$ squarefree monomials on which the point-evaluation matrix has rank $`k`$ over every field. In particular each support $`T`$ of a selected monomial has $`2^{|T|}\le k`$.

For the empty point set return the empty family. In dimension zero the single point uses the constant monomial. Split the points by their last bit and let $`U,I`$ be the union and the intersection of the projected slices, respectively. Recursively form

```math
\mathcal B(\mathcal X)=\mathcal B(U)\ \cup
\{T\cup\{n\}:T\in\mathcal B(I)\}.
```

This rule preserves inclusion between point sets by induction, since their unions and intersections of projected slices preserve inclusion. Hence $`\mathcal B(I)\subseteq\mathcal B(U)`$ and the displayed family is downward closed. Its size is $`|U|+|I|=k`$. A vanishing linear combination can be written $`p(x')+x_nq(x')`$. Subtract its values on each paired projection to get $`q=0`$ on $`I`$, so all coefficients of $`q`$ vanish by the inductive independence claim. Then $`p=0`$ on $`U`$, and its coefficients also vanish. At each recursive depth the total cardinality of nonempty point sets remains $`k`$. The construction uses polynomial time and space.

### Listing the support

Build a binary partition tree for the $`N`$ coordinates. At a singleton leaf start with both possible traces. At each internal block take every union of a retained candidate from each of its two children. These unions are distinct because the child blocks are disjoint. Assuming the children have at most $`M^2`$ candidates each, the provisional list has $`k\le M^4`$ items. Regard these items as binary points; construct their $`k`$ separating tests from the preceding lemma. Their incidence signatures $`(\mathbf 1[T\subseteq A])_{T\in\mathcal B}`$ are independent vectors in $`\mathbb F_3^k`$.

For these $`T`$, build the known $`k`$-row matrix whose row is $`L_T\otimes L_T`$, using the known-positive coordinate for its empty row. Retain each provisional support whose incidence signature lies in this matrix's column space. Since the matrix has at most $`M^2`$ columns, at most $`M^2`$ independent signatures survive. The true trace always survives because $`T`$ is in the current block and its signature is the matrix times $`d\otimes d`$. At the root the list contains $`S`$. Keep the smallest listed support that covers all graph edges.

Each test enumerates at most $`k`$ subcube points. Only observed address strings, and the known-positive address, need indices in the feature matrix. Every matrix, list, and evaluator count is polynomial in $`M,N`$. Singleton leaves respect the list bound when $`M\ge2`$, as holds for a nonempty fitting sample.

**Signed read-once formulas with a bounded number of exceptional singletons.** Let $`F`$ be any read-once fitting formula, allowing all binary gate tables, and suppose $`w`$ bounds the number of essential vertices $`v`$ with $`F(e_v)=0`$. Enumerate sets $`W`$ of at most $`w`$ vertices and restrict those inputs to zero in the public evaluator. At the correct guess the restricted formula is read-once. Its essential variables are exactly the vertices with $`F(e_v)=1`$: setting $`W`$ to zero preserves these singleton witnesses and cannot introduce other dependencies. Its gates now normalize to OR/XOR by the earlier path argument. Apply the support list procedure to this restriction, using the symmetric features and constant column so that no newly prescribed positive address is required. Adjoin the guessed $`W`$ to each candidate and check whether the result covers the original graph. At the correct guess the true $`S`$ appears, giving a verified cover of size at most $`|S|`$ in $`N^{O(w)}\mathrm{poly}(M,N)`$ time. In particular the procedure works in polynomial time for signed read-once fitting formulas with constant support excess $`|S|-\tau(H)`$ on bounded-degree graphs, by the counting bound below.

## Other hidden completions that permit exact extraction

**Every zero input is independent.** Suppose every $`X\subseteq V`$ with $`F(1_X)=0`$ is an independent set in $`H`$. Every monotone fitting function has this property. The following procedure returns a cover of size at most $`|S|`$ deterministically. Begin with the empty independent set and store one representative independent set per discovered address. For each stored representative $`Y`$, try each independent extension $`Y\cup\{v\}`$. Store it at its public address if the address is new or the new set is strictly larger. Iterate until no update is possible and take the complement of the largest representative. There are at most $`M(N+1)`$ successful updates.

Let $`J=V\setminus S`$. At least one representative has decoder value zero, since the address of the empty set remains represented. At termination take a largest zero-address representative $`Y`$. For each $`j\in J\setminus Y`$, the extended set has the same zero value by ignoredness and is independent by hypothesis. If $`|Y|\lt |J|`$, such a $`j`$ exists and its stored address must have a still larger zero representative. This contradiction proves the bound. The argument covers disjunctions on an unknown cover and needs no public operation or inversion on addresses.

The procedure also gives an additive estimate for an arbitrary fitting $`F`$. At termination each $`j\in J\setminus Y`$ has a neighbor in $`Y`$, since an independent extension would contradict the choice of $`Y`$. Every such neighbor is singleton-positive. If every zero-valued input spans at most $`b`$ graph edges, apply that bound to $`Y\cup J`$, whose value is zero. There are at most $`b`$ omitted vertices of $`J`$, so the returned cover has size at most $`|S|+b`$. Alternatively, if every *independent* zero input contains at most $`r`$ singleton-positive vertices, then $`|J\setminus Y|\le\Delta |Y\cap P|`$, with $`P=\{v:F(e_v)=1\}`$. Subtracting $`|Y\cap S|`$ gives a cover of size at most $`|S|+(\Delta-1)r`$ when $`\Delta\ge1`$.

**Bounded parity width.** Suppose the quotient of $`\mathbb F_2^N`$ by the period space $`K=\{z:F(x+z)=F(x)\ \forall x\}`$ has fixed dimension $`q`$. An instance with this promise permits deterministic recovery of a verified cover of size at most $`|S|`$, regardless of the evaluator and decoder. Choose a quotient map $`A:\mathbb F_2^N\to\mathbb F_2^q`$; then $`F(x)=h(Ax)`$, where $`h`$ has no nonzero period. The exact support is $`\{v:Ae_v\ne0\}`$.

Enumerate all guesses of $`q`$ coordinate vectors whose quotient columns could span the quotient. For each guess $`B`$, let $`E'(x)`$ be the vector of all $`E(x+z)`$ for $`z`$ supported on $`B`$. This map has at most $`M'=M^{2^q}`$ addresses. At a correct guess, equal $`E'`$-addresses at $`x,y`$ imply $`h(Ax+t)=h(Ay+t)`$ for every $`t\in\mathbb F_2^q`$, hence $`x+y\in K`$.

Maintain a subspace $`W`$ spanned by independent collision differences, initially zero. If $`\mathrm{codim}W\gt \lfloor\log_2 M'\rfloor`$, choose a subspace of dimension $`\lfloor\log_2 M'\rfloor+1`$ inside a computed complement to $`W`$. Evaluating $`E'`$ on it locates a collision, whose nonzero difference enlarges $`W`$. At a correct guess $`W\subseteq K`$ throughout. At termination its annihilator has at most $`M'`$ elements. Enumerate all its $`q`$-tuples of rows and retain the union of row supports when it is a verified cover. The row set of $`A`$ appears for a correct guess, so keeping the smallest cover works. Unknown $`q`$ within a fixed bound is handled by including each possible value. This proves exact extraction, in particular, for the OR of a bounded number of color-class parities.

## Questions distinguished by these results

The read-once proof uses the identity $`\mathbf 1[T\subseteq S]=c_T^2\bmod3`$. For an unrestricted fitting circuit with $`e`$ gates beyond the $`|S|-1`$ baseline, can a comparable family of bounded-degree modular tests recover a cover of size $`|S|+O(e)`$, up to the contribution of essential vertices without positive singletons? An arbitrary signed read-once formula need not satisfy the identity. For example $`x_1\wedge x_2`$ has both variables essential and has zero linear coefficients at the origin. On a graph of maximum degree $`\Delta`$, at most $`(\Delta+1)(|S|-\tau(H))`$ vertices of $`S`$ can have zero singleton values. Every such vertex has no neighbor outside $`S`$. An independent subset containing at least a $`1/(\Delta+1)`$ fraction of these vertices can be removed from $`S`$ while keeping a cover. This quantifies one obstruction to using the normalized identity with surplus gates. An affirmative extraction with an absolute overhead factor on the cubic family would give a range-exponent-independent lower coefficient under $`\mathrm P\ne\mathrm{NP}`$. The randomized arbitrary-encoder result gives that lower coefficient under different complexity assumptions. The deterministic group, zero-set, and parity-width arguments illustrate further mechanisms that can survive failure of the coefficient identity.
