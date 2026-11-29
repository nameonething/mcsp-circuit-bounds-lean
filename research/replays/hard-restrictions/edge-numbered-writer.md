# Arbitrary polynomial-time cutoffs for one edge-incidence table

This note verifies the two-grid argument forwarded by the user from a side conversation. The last section extends it to a limited form of budget-dependent renumbering. This writer is distinct from the polynomial–Hadamard graph table.

The input is an edge-numbered triangle-free simple graph G of maximum degree three, with disjoint unions allowed, and a nonnegative vertex-cover budget k. The writer honors the supplied numbering. D(e,f) is equality of two valid edge numbers, and A(e,f) means that two distinct valid edges share a vertex. On two tag bits b,c the four blocks of the explicit scalar table T_G are

    (b,c)      00        01     10      11
    output     D OR A     D      A       D.

Use enough index bits for all edges; invalid codes contribute zero. In the fixed-numbering theorem the same T_G is used for every k, and a polynomial-time cutoff s(G,k) may inspect every label, all edges and the budget. Correctness means τ(G)≤k iff C(T_G)≤s(G,k).

**Theorem 6.** Such a polynomial-time cutoff on this family exists if and only if P=NP. The theorem requires that the constructed grids can be supplied in the displayed edge order. An internal reindexing policy that discards that order needs a separate argument.

### A one-unit distinction in minimum cover

For a given 3-CNF φ with SAT bit b, construct a subcubic graph and a known a with τ=a−b. Introduce z and replace each clause C by ¬z∨C; add the unit z. Split (u∨v∨w∨t) into (u∨v∨h) and (¬h∨w∨t) with fresh h, ordering ¬z first. The result is satisfiable exactly when φ is. At z=0 all clauses except z can be satisfied simultaneously, including both clauses of each split. Omit unused variables.

For a variable of d occurrences use an alternating 2d-cycle, or one edge when d=1. Its two maximum independent sets encode the two values. Use a different position pair for each occurrence. Make each clause a clique of its literal occurrences, joining each occurrence to the corresponding variable vertex selected by the value making that literal false. Degrees are at most three. Any independent set takes at most d vertices per variable and one per clause. Equality with that sum is equivalent to a common satisfying assignment. On an unsatisfiable φ the all-but-one assignment attains exactly one less than the sum. The complement gives the required τ=a−b with a=|V|−Σd−(#clauses)+1.

Double-subdivide every edge. The optimum rises by exactly the old edge count m, and there are no triangles. A core cover lifts by choosing one internal vertex on each path. From any cover of the subdivided graph, a path missing both old endpoints uses both internal vertices. One excess internal vertex pays for adding an old endpoint to cover that old edge. Finally pad each graph with disjoint single edges to the same positive power-of-two edge count S=2^q, adjusting a by the number of added edges. All steps are polynomial. Empty or degenerate formula inputs can be handled by the standard constant true/false representatives.

### Two grids with nearby minima

Take L=2^ℓ candidate formulas φ_i, 0≤i<L. In row i of a grid of L cells, fill the first w_i cells by copies of its graph G_i and the rest by S-edge matchings. Let the plus grid have w_i=i+1 and the minus grid w_i=L−i. Denote their known baselines by B_±=Σ_i(w_i^±a_i+(L−w_i^±)S). The two cover numbers are B_±−Σ_i w_i^±b_i. Every cell and every graph is a disjoint union at this stage.

Number edges by the concatenation (i,j,e) of row, cell and local edge index. The total edge count L²S is a power of two. Both tables restrict to the same function F((i,e),(i',f))=[i=i']A_Gi(e,f) by setting both cell indices to zero and the tags to 10. All rows have an active cell zero. In the other direction, the incidence block is F AND [j=j'] AND [cell j is active in row i]. Activity is j≤i on the plus side, and j≤(bitwise complement of i) on the minus side. Full equality D is equality of the two entire addresses. The final logic is ((¬b OR c) AND D) OR (¬c AND incidence). This uses only one copy of F.

An equality of t bits takes at most 2t−1 gates. A binary lexicographic ≤ comparison takes at most 4ℓ+O(1) by iterating the prefix decision with equality and a one-bit strict comparison; complementing input literals is absorbed in the full gate basis. The equality of both cell indices, equality of all q+2ℓ bits, the activity test and the output logic together fit in Δ=20(q+ℓ+1). Thus C(F)≤C(T_±)≤C(F)+Δ in the usual full basis, and |C(T_+)−C(T_−)|≤Δ. Constant restrictions can be propagated through gates; the families here can use nonconstant F. A convention charging one extra gate for an exceptional constant can also be absorbed by the displayed slack.

### Removing one SAT candidate

For a fixed graph, set t(k)=max_{0≤j≤k}s(G,j), t(−1)=−1. This running maximum preserves correctness since all budgets below τ are negative and the true size is fixed. If τ=k, the integer C(T_G) belongs to the interval (t(k−1),t(k)]. Different budgets give disjoint ordered integer intervals, possibly empty. The maximum can be computed by polynomially many cutoff evaluations as all budgets needed here are polynomial in the graph size. Budgets outside the possible range can be discarded.

For each hypothetical unique satisfiable row i take intervals at k_+=B_+−(i+1) and k_−=B_−−(L−i). Keep i only if integers in the two intervals can be within Δ of one another. A truly unique satisfiable row survives. Among retained rows in increasing i choose any witnessing pair u_i,v_i. The plus intervals move strictly downward whenever nonempty and the minus intervals strictly upward. Therefore u_i−v_i drops by at least two at each step and lies in [−Δ,Δ]. At most Δ+1 rows can survive.

Choose polynomially bounded L>Δ+1, for example a sufficiently large power of two of order (n+2)² when n is the original SAT input length; q=O(log(n+2)) and ℓ=O(log(n+2)). Use fixed true/false encodings for small exceptions. Branch candidate formulas on successive variables and, whenever at least L are present, take a batch of L and remove *one* excluded row. If the batch contains just one satisfiable formula it survives. If the batch contains two or more, removing one leaves at least one. Other candidates stay in the list. Rebuild and repeat until fewer than L remain, then continue branching. Evaluating the surviving leaves decides SAT in polynomial time. One cannot in general throw away all excluded rows of the same batch at once. For background on deterministic list pruning see [Grochow](https://arxiv.org/abs/1610.05825).

If P=NP, compute the cover decision directly. On YES choose a conventional explicit-table circuit upper bound. On NO return cutoff zero. For every nonempty graph, fixing the two indices to the same valid edge gives ¬b∨c, which requires at least one gate. An edgeless graph is a YES at every nonnegative budget.

### The Möbius ladder checkpoint

For the 32-vertex Möbius ladder there are 48 edges and six bits per index. Its only possible 16-vertex independent sets on the cycle are the parity classes, and each contains antipodal edges. The eight even vertices from 0 to 14 together with the seven odd vertices from 17 to 29 give an independent set of fifteen. Thus τ=17. With both tags set to one, equality at (0,0) is one and flipping any bit of either index makes it zero. Both tags also matter on equal valid indices. The table therefore has fourteen essential inputs and needs at least thirteen binary gates. At a cover budget below seventeen, a cutoff of twelve certainly rejects. The 52-gate construction reported in the side conversation is an upper bound; rejection at cutoff 51 would require a lower bound of 52. This example uses no extrapolation to other graph orders.

### Extension to a limited range of budget-dependent numberings

The proof tolerates a publicly recognizable partition of the budgets into classes such that a graph's table minimum is constant within each class. At a candidate k of class c, take running maxima only over earlier budgets of c, with lower endpoint −1 if there are none. If k=τ, every earlier same-class threshold lies below the common minimum and the threshold at k reaches it. The interval therefore contains that minimum. Within one class the intervals for different budgets remain ordered and disjoint.

Suppose on the two constructed grids there are at most B_+^* and B_−^* such classes, and across all their budget-dependent tables there is a known integer δ bounding the absolute difference of a plus and a minus minimum. Partition candidate rows by the pair of classes at their predicted budgets. The ordered-interval argument now gives at most B_+^* B_−^*(δ+1) retained rows. If L exceeds this bound, the same SAT pruning succeeds. The class partition and δ need only be available as suitable polynomial-time bounds in this argument.

In particular suppose, on the canonical grids, the publicly constructed tables across budgets occupy polylog(|H|) signed-coordinate orbits per graph. These classes can be found by comparing the explicit tables in polynomial time using [Luks, Corollary 1.2](https://doi.org/10.1145/301250.301427). Suppose also that every used reindexing of the canonical edge words and its inverse have ordinary multi-output circuits of size at most h=polylog(|H|). The pair of edge arguments costs at most 2h gates to compose in either direction. Hence every cross-grid pair of minima differs by at most δ=Δ+4h. These circuits need only exist if the fixed polylogarithmic upper bound is used by the pruner. Now B_+^* B_−^*(δ+1) is polylogarithmic while L can be polynomial in the source length. Thus the same impossibility unless P=NP holds for this budget-dependent subclass. A varying signed bit permutation or complement of the supplied edge words preserves minimum exactly and is an immediate special case. Arbitrary internal renumberings remain outside this result.
