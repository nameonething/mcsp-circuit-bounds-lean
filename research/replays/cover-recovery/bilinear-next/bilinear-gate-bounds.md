# When a bilinear scalar table costs more than its arity bound

For a binary matrix $A$, write $`f_A(x,y)=x^TAy`$. Delete zero rows and columns and let $n$ count the remaining input variables. Form the bipartite graph with edge $ij$ whenever $`A_{ij}=1`$. The scalars here use unrestricted Boolean gates. Assume $A\ne0$.

**Gate equality.** $`C(f_A)=n-1`$ exactly when every connected component of this graph is a complete biclique. One obtains matrices of every rank $1,\ldots,\min(p,q)$ attaining the same gate count at fixed essential left and right dimensions $p,q$.

For a biclique component compute the parity of its left variables, the parity of its right variables, and their product. XOR the independent components. Every primary occurs once, giving exactly $n-1$ gates. Conversely a circuit at the arity floor is read-once: its rooted live ancestor graph is connected, has $2(n-1)$ operand edges and $2n-1$ vertices, hence is a tree. In a formula, a gate with a genuinely nonlinear binary operation has degree equal to the sum of the degrees of its two nonconstant children, because their sets of variables are disjoint. Since the full degree is two, such a gate can only multiply affine parities up to additional linear terms and constants, and cannot have a nonlinear ancestor. The graph of resulting quadratic monomials is a disjoint union of bicliques. The left-right split within any one such component must agree with the original fields up to interchange, since no within-field quadratic terms occur. Every essential variable occurs in a quadratic monomial. Partition the two fields into the same chosen number of nonempty blocks and pair them to attain any indicated rank.

**Exact reduction on twins.** Removing one of two equal nonzero rows or columns reduces $`C(f_A)`$ by exactly one. The table depends on the two variables through parity, giving the one-gate restoration. Conversely, setting one to zero removes at least one of its direct readers. Thus duplicate rows and columns, and then zero rows or columns, may be compressed exactly at any step.

**A gate-elimination rule.** Suppose the graph is connected on more than two vertices and distinct vertices in each side have distinct neighborhoods. Every bottom gate on two primaries must have at least one of its operands read elsewhere. Indeed two exclusively used inputs can produce at most two different cofactors when the pair is assigned the four possible values. Let $`L_i,L_j`$ be their neighbor parities on the other variables and let $\epsilon$ be their mutual adjacency. After subtracting their $00$ cofactor, their four cofactor functions are

```math
0,\quad L_i,\quad L_j,\quad L_i+L_j+\epsilon.
```

For a nonedge the two parities are nonzero and distinct. If they are in different fields this follows from their disjoint supports. For an edge, connectedness ensures at least one nonzero parity; the last function has nonzero constant term and gives a third cofactor. This rules out two exclusive operands at every bottom gate. Thus some primary has at least two readers, and fixing it to zero removes at least two gates:

```math
C(f_A)\ \ge\ 2+\min_v C(f_{A-v}).
```

Here $A-v$ deletes the corresponding row or column. Variables that become irrelevant on restriction simply disappear. The inequality alone does not say which vertex a given optimum reuses.

**Explicit strict lower bound.** For $r\ge2$, take $m=2^r-1$ row labels and column labels equal to the nonzero vectors of $`\mathbb F_2^r`$, let $`A_{ab}=a\cdot b`$, and put $d=2^{r-1}$. Then

```math
C(f_A)\ \ge\ 2m+d-1.
```

Every row and column has weight $d$. Two distinct same-side neighborhoods have symmetric difference $d$ and intersection $d/2$, by the two independent parity conditions. After fewer than $d$ deletions no row or column becomes zero and no two same-side vertices acquire equal neighborhoods. At least one side has suffered fewer than $d/2$ deletions. Consequently every two vertices on the opposite side still have a common neighbor. All remaining vertices on the first side attach to this component. The graph remains connected.

Before the $`(d-1)`$st deletion the minimum degree is at least two, so deleting a vertex loses just its own essential input. Repeated gate elimination for $d-1$ steps costs at least $2(d-1)$ gates. The resulting table still has a connected twin-free graph, with at least two vertices per side, and hence cannot cost just its arity minus one. It requires at least its arity $2m-(d-1)$. Adding the bounds proves the formula. For instance $r=3$ gives a genuine 17-gate lower bound on a 14-input scalar; a full-support rank-one table on those same inputs costs 13.

The matrix has binary rank $r$, despite its $m$ distinct rows and columns. The ordinary scalar on the $2m$ *selection bits* has $2^{2m}$ full rows. A table using the $2r$ *index bits* to request a single entry $`A_{ab}`$ is a different function and has a $`(2r-1)`$-gate inner-product circuit. A construction that prints all selection-input rows in polynomial time must accordingly keep $m=O(\log(\text{source length}))$. The endpoint-index construction in the companion has polynomial length directly.

The verifier applies a general truth-table read-once decomposition to all $`2`$-by-$`2`$, $`2`$-by-$`3`$ and $`3`$-by-$`3`$ matrices, obtaining agreement on all 592 cases. It checks the incidence identities for $r=2,\ldots,7$ and directly tests every deletion set of size less than $d$ for $r=2,3$.
