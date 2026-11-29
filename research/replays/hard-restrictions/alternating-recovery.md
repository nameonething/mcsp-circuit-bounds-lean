# One verified cover from a bounded number of changes along inclusion chains

Let $`G=(V,E_G)`$ have $N$ vertices and let a public forward evaluator $`E:2^V\to[M]`$ be available. A hidden decoder gives $F=d\circ E$ with $F(\varnothing)=0$ and $F(e)=1$ for every edge $e$. A coordinate is ignored if its addition or removal never changes $F$. Write $J$ for the ignored coordinates and $S=V\setminus J$ for the essential support. Then $J$ is independent.

Define $\mathrm{alt}(F)$ as the maximum number of changes of the value of $F$ along any strictly increasing inclusion chain. A chain may skip intermediate sets. Refining it to a chain of one-coordinate additions can only increase the number of observed changes.

**Theorem.** Given an upper bound $k$ on $\mathrm{alt}(F)$, a deterministic algorithm returns a verified cover of size at most $|S|$ with $O(N^2 M^k)$ forward calls for $M\ge2$ and $k\ge1$, and polynomial overhead per stored set. In particular the algorithm is polynomial for fixed $k$ and polynomial range. The degree of $G$ and the difference $|S|-\tau(G)$ are unrestricted. The same algorithm handles any fixed larger public budget $k$ when the actual number of changes is smaller.

## A proper subset containing every ignored vertex

Within a current set $R$, stop if it is independent. Otherwise choose an edge $e\subseteq R$. Seed a dictionary indexed by addresses with the empty set and $e$; their hidden labels differ. For every stored representative $X$, try $`X\cup\{v\}`$ for every $v\in R\setminus X$. Insert an unrepresented address, or replace its representative when the new one has strictly larger cardinality. Process each update until none changes. Each address increases its stored size at most $N$ times. Thus a call to this subroutine takes $O(N^2M)$ forward queries. Once it terminates, every final representative has had every one-vertex extension processed and that extension's address holds a representative at least as large.

Let $b=1-F(R)$, a label used only in the argument. The dictionary contains an address of label $b$, since both seed addresses persist. Let $Y$ be a largest final representative whose label is $b$. Then $Y\subsetneq R$. If some $v\in (R\cap J)\setminus Y$ were missing, the extension $`Y\cup\{v\}`$ would still have label $b$. Its address would have a representative larger than $Y$. Consequently

```math
R\cap J\ \subseteq\ Y\ \subsetneq\ R,\qquad F(Y)=1-F(R).
```

All proper final representatives of a call are publicly computable candidates for this $Y$.

## Alternating descent

Start with $R=V$. At each nonindependent node of depth less than $k$, compute its dictionary and branch on its proper final representatives. Record every independent node. Return the complement of the largest recorded independent set. A greedy independent set serves as the initial incumbent, so every returned cover is verified even on an input outside the promise.

If an independent node has not yet been reached on a chosen path retaining $J$, the lemma supplies a proper child retaining $J$ and carrying the opposite hidden label. At depth $k$, a nonindependent good node would yield one more such mathematical child, giving $k+1$ changes on the reverse inclusion chain. The promise rules this out. Thus some recorded independent set contains $J$, and its complement has size at most $|S|$. The algorithm need not identify its hidden path. With $M\ge2$ there are at most $2M^{k-1}$ calls to the subroutine, since only levels below $k$ need expansion. The empty graph is solved directly.

The same containment proof finds a verified independent set of weight at least the weight of $J$ for any nonnegative vertex weights. Candidate dictionaries may continue to maximize cardinality. Only the final comparison between independent nodes uses the weights. Likewise, a public family of forbidden hyperedges may replace graph edges when containment of a forbidden set can be tested efficiently and each such set has hidden value one.

## Classes and limits

Suppose $F$ is an arbitrary Boolean combination of $k$ increasing Boolean predicates. On an increasing chain each predicate changes at most once. Then $\mathrm{alt}(F)\le k$, irrespective of the complexity, visibility or number of input variables of the predicates.

For example, fix any nonempty graph, any cover $S$, and $2\le b\lt |S|$. The function $`F(X)=\mathbf1\{1\le |X\cap S|\le b\}`$ fits every edge and has two changes. Its essential support is exactly $S$. The algorithm recovers a cover of size at most $|S|$ for every compatible forward evaluator. The largest false set is $V$ itself and can induce an arbitrary graph. No solver for the graph induced by a largest false set is required. On a star forest with centers $S$, the replay includes a case in which the second descent finds all leaves after the first level misses them.

Alternation can be large with only two addresses: the parity of $m$ designated essential coordinates has a chain with $m$ changes. Thus cardinality of the address range alone does not supply a fixed $k$. There are separate efficient algorithms for hidden parity functions. The complexity of a general bounded-degree fitting function under an arbitrary polynomial-range forward evaluator remains open.

The finite replay exhausts small fitting functions, graph labels and refinements of the two hidden labels. It also tests actual positive interval and parity examples using only the public evaluator inside the recovery routine. The transcript records the exact scope.
