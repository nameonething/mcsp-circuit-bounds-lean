# Exact cutoffs for an edge-indexed incidence table

The input class consists of simple triangle-free graphs of maximum degree three with a supplied numbering of the edges. Disjoint unions and matchings are allowed. On two edge labels $e,f$, let $`D(e,f)=[e=f]`$ and let $A(e,f)$ indicate that two **distinct** edges meet. With one tag on each address, the four blocks, row tag first, are

```math
T_G=\begin{pmatrix}D\lor A&D\\ A&D\end{pmatrix}.
```

For each fixed numbered graph, write $`C_G`$ for its minimum unrestricted binary-gate circuit size in the monograph's free-complement convention. An exact cutoff on that graph and integer cover budget $k$ returns an integer $`s_G(k)`$ with $`s_G(k)\ge C_G`$ if $\tau(G)\le k$ and $`s_G(k)\lt C_G`$ otherwise. The graph, numbering, address convention and resulting table remain identical for all those budget calls.

## A graph with an exact one-vertex gap

Given a 3-CNF $\phi$, adjoin a fresh guard $t$ and the unit clause $t$. For every original clause $C$ add $\neg t\lor C$. Split a length-four clause $(\neg t,a,b,c)$ using its own fresh $z$ into $(\neg t,a,z)$ and $(\neg z,b,c)$. Fixed original literals permit both new clauses to be true exactly when the original length-four disjunction is true. Taking $t=0$ permits every guarded clause to be true simultaneously. Consequently, if the resulting formula has $m$ clauses, its maximum achievable number of true clauses is exactly $m-1+b$, where $`b=\mathbf1[\phi\text{ satisfiable}]`$. Empty original clauses yield the guarded unit $\neg t$.

For a variable with $d\ge2$ occurrences use a simple cycle of length $2d$, alternating the two truth parities. For $d=1$ use a single edge. Put a separate clique of literal vertices on each clause. Connect each literal vertex to the vertex for its own occurrence on the truth parity that **falsifies** that literal. The resulting graph is simple and subcubic. Writing $P=\sum d$, every independent set has at most $P$ variable vertices and at most $m$ clause vertices. Equality forces one of the two truth parities in every variable gadget and a true literal in each clause. An assignment achieving $m-1+b$ supplies $P+m-1+b$ independent vertices. These bounds and integrality give exactly that independence number. There are $3P$ vertices, so the cover number is $2P-m+1-b$.

Let $r$ be the edge count. Replace each edge by a path of length three with fresh internal vertices. This raises both the independent optimum and the cover optimum by $r$. Indeed, for any chosen old vertices $X$ spanning $p$ old edges, the best choice of internal vertices contributes $r-p$ (one unless both old endpoints were selected). Removing one endpoint from each of the $p$ old edges produces an independent old set of size at least $|X|-p$. An old independent optimum extends with one internal vertex per path. The transformed graph is triangle-free, subcubic and has $3r$ edges. Choose one common $S=2^q\ge3r$ for all rows, and pad each row with a disjoint matching of $S-3r$ edges. The final row graph $`\Gamma_i`$ has $S$ edges and

```math
\tau(\Gamma_i)=a_i-b_i,\qquad a_i=2P_i-m_i+1+r_i+(S-3r_i).
```

Enumerate edges by any deterministic construction order and reuse that same enumeration in every copy of this row. A false padding formula may be used as an extra row.

## Two numbered graphs with close minimum circuit sizes

Let $L=2^\ell$. Build a graph for each sign using $L^2$ disjoint cells indexed by $(i,j)$ with $0\le i,j\lt L$. In the plus graph a cell contains the numbered row graph $`\Gamma_i`$ when $j\le i$; in the minus graph it contains $`\Gamma_i`$ when $j\le L-1-i$. Every other cell contains a matching of $S$ edges. Each edge label is precisely $(i,j,e)$, with an $`\ell`$-bit row, an $`\ell`$-bit cell and a $`q`$-bit local edge index. Each graph has exactly $L^2S$ edges.

The two tables both restrict to $`F(i,e,i',f)=[i=i']A_{\Gamma_i}(e,f)`$ by fixing both cell addresses to zero and the tags to $(1,0)$. Conversely, a circuit for $F$ yields either full table. Let $u,v$ be the row and column tags. Form

```math
D_*=[i=i'][j=j'][e=f],\quad
A_*=F(i,e,i',f)[j=j']\mathrm{active}(i,j).
```

The output is $`(A_*\land\neg v)\lor(D_*\land(\neg u\lor v))`$. The synthesized table on a dummy cell has only its required diagonal entries, since distinct matching edges never meet. An equality of $w\ge1$ bits costs $2w-1$ gates by XNOR and conjunction. An unsigned inequality costs at most $4\ell$ gates by a low-to-high recurrence that keeps “less or equal” on the processed bits. Comparing to the bitwise complement of $i$ uses the same cost. Combining these quantities fits $\Delta=20(q+\ell+1)$ extra gates; the replay builds the gate list. Empty bit fields represent constants. Thus

```math
C(F)\le C_+,C_-\le C(F)+\Delta,\qquad |C_+-C_-|\le\Delta .
```

Write $`w_i^+=i+1`$, $`w_i^-=L-i`$, and $`B_\sigma=\sum_i(w_i^\sigma a_i+(L-w_i^\sigma)S)`$. By additivity of vertex cover over components, the budgets are $`B_\sigma-\sum_i w_i^\sigma b_i`$. If $i$ is the only satisfiable row, the two cover optima are respectively $`k_i^+=B_+-i-1`$ and $`k_i^-=B_--L+i`$.

## Integer intervals and deletion

For each of the two fixed numbered graphs take the running maximum $`r_\sigma(k)=\max(-1,s_\sigma(0),\ldots,s_\sigma(k))`$, with $`r_\sigma(-1)=-1`$. For the true optimum $k$, $`C_\sigma`$ belongs to the integer interval $`(r_\sigma(k-1),r_\sigma(k)]`$. All smaller budget returns lie strictly below the minimum, so the running maximum preserves both inequalities.

At row $i$ use $`I_i^\sigma=(r_\sigma(k_i^\sigma-1),r_\sigma(k_i^\sigma)]\cap\mathbb Z`$. Retain its index as a possible unique satisfiable row if both intervals contain a pair at distance at most $\Delta$. Such a pair exists for the true unique satisfiable row by the circuit bound. For any two retained rows in increasing order, their chosen plus values strictly decrease, since the corresponding integer intervals are disjoint and ordered. Their minus values strictly increase. Thus the signed differences decrease by at least two between successive retained rows. All lie in $`[-\Delta,\Delta]`$, so at most $\Delta+1$ row indices are possible.

In a SAT self-reduction with several live restrictions, if the real (nonpadding) list has more than $\Delta+1$ rows, delete one real row outside this candidate set and rebuild. This cannot delete the last satisfiable restriction, since in that event the row would have been uniquely satisfiable. Deleting all excluded rows at once would lack this guarantee. Extend each surviving partial assignment by the two settings of the next variable. At the end, check each surviving full assignment directly.

All parameters may be fixed uniformly at the start from a polynomial upper bound on the guarded graph size for every restriction. One simple schedule takes $L=2^{q+10}$, which is polynomial in the source length and satisfies $L\ge2(\Delta+1)$ at every $q\ge0$. Pad to $L$ with known false rows each time. The trial budgets are polynomial in the graph sizes: $`0\le k_i^\sigma\le B_\sigma\le |V(G_\sigma)|`$, since every $`a_i\le |V(\Gamma_i)|`$ and the matching budget is $S$. The table length is $4(L^2S)^2$, polynomial too. Thus a uniform deterministic polynomial-time exact cutoff on this family gives a deterministic polynomial-time SAT decision algorithm. The conclusion uses the displayed edge writer, arbitrary disjoint unions and the fixed numbering over trial budgets. Other incidence representations require their own circuit comparison.
