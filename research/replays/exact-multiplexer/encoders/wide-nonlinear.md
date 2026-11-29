# Extracting covers from wide incidence sketches with arbitrary decoders

Let \(H=(V,E_H)\) be a graph of maximum degree \(\Delta\) on \(N\) vertices. A polynomial-time evaluator \(E\) sends a Boolean vector on \(V\) to an address in a set of size at most \(M\). Suppose that some function \(D\) on addresses makes \(F=D\circ E\) fit the wide incidence sample, so \(F(0)=0\) and \(F(e_u+e_v)=1\) on every edge. Suppose \(F\) has \(s\) ordinary binary gates. Only \(H,E\) and a polynomial bound on \(M\) are needed by the algorithms below. The original trial budget in the monograph can be handled by running each algorithm for all budgets and taking the smallest verified cover.

## Arbitrary encoders and decoders

For fixed \(\Delta\) and \(\epsilon>0\), a randomized polynomial-time algorithm returns a vertex cover of size at most \(s+1+\epsilon N\) with probability at least \(2/3\), assuming \(M\le N^{O(1)}\). Every returned set is a verified vertex cover. There is no extra hypothesis on the accessible decoder or on singleton addresses. This also gives a deterministic quasipolynomial-time algorithm by enumerating the vertex sample.

Let \(S\) be the essential coordinates of \(F\), so \(|S|\le s+1\). Put \(P=\{v:F(e_v)=1\}\), \(J=V\setminus S\) and \(U=P\cup J\). We aim to predict positive on \(P\) and negative on \(J\). Predictions on \(S\setminus P\) are unconstrained. Every neighbor of any \(u\in J\) is in \(P\), because \(F(e_u+e_v)=F(e_v)=1\).

### An enumerable class on a small set of vertices

For a finite \(T\subseteq V\), let \(\mathcal C_T\) consist of all \(A\subseteq T\) for which a label function on the addresses of the \(T\)-subcube gives zero on all vectors with support disjoint from \(A\), and gives one when the support intersects \(A\) in exactly one element. Inputs outside \(T\) are fixed to zero. There is no condition on other vectors in this subcube. Test a candidate \(A\) by evaluating all \(2^{|T|}\) addresses and checking whether opposite prescribed bits use a common address. Thus all \(\mathcal C_T\) and their one-coordinate adjacency graph are computable in \(2^{O(|T|)}\operatorname{poly}(N)\) time. Projection to any \(T'\subseteq T\) takes members of \(\mathcal C_T\) into \(\mathcal C_{T'}\). For every \(T\subseteq U\), the true trace \(P\cap T\) belongs to \(\mathcal C_T\), since all other coordinates in \(T\) are ignored by \(F\).

Write \(d=\lfloor\log_2 M\rfloor\). The VC dimension of every \(\mathcal C_T\) is at most \(d\). If a set \(B\subseteq T\) is shattered, each singleton \(\{i\}\) for \(i\in B\) is feasible on \(B\) by projection. Its decoder recovers the bit \(x_i\) of an arbitrary vector supported in \(B\), since every such vector has zero or one member of \(\{i\}\). Hence \(E\) is injective on a \(2^{|B|}\)-point subcube.

### Leave-one-out prediction

On \(\mathcal C_T\) join two sets if their incidence vectors differ in exactly one coordinate. Every induced subgraph has average degree at most \(2d\). Here is a direct proof of the standard edge bound \(|E(\mathcal A)|\le d|\mathcal A|\) for a binary family of VC dimension at most \(d\). Split in the last coordinate, with lower and upper projected families \(L,H\). The edge count is at most the sum of the edge counts of \(L\cup H,L\cap H\), plus \(|L\cap H|\) vertical edges. The union has VC dimension at most \(d\), and the intersection at most \(d-1\) because any set it shatters extends by the last coordinate in the original family. Induction gives the assertion, including induced subfamilies. Repeatedly remove a current minimum-degree vertex and orient its remaining incident edges outward when removed. This gives an orientation of maximum outdegree at most \(2d\). Make every tie choice deterministic from \(T\) and the public evaluator, independent of the coordinate to be predicted. This is the one-inclusion graph method. [Haussler, Littlestone and Warmuth](https://doi.org/10.1006/inco.1994.1097) · [Alon, Hanneke, Holzman and Moran on partial concepts](https://arxiv.org/abs/2107.08444)

Given labels for all but one coordinate in \(T\), if just one member extends those labels use its value. If two extend, predict the bit at the head of their oriented edge. If none extends, choose either bit. On a fixed \(T\subseteq U\), the number of leave-one-out errors against the true trace is at most its outdegree, hence at most \(2d\). Orienting each full graph before looking at the held-out coordinate is essential to this count.

### Sampling, guessing labels, and repairing edges

Draw \(m=O((\Delta+1)(d+1)/\epsilon)\) distinct vertices uniformly, or take all \(N\) if fewer are available. Enumerate the \(3^m\) assignments of symbols \(+, -, *\) to the sample. For each, discard the starred sample points, keep their peers' proposed binary labels, and classify every vertex using the procedure on the retained training set together with that test vertex. Reuse any retained label if its vertex is tested. Let \(Q\) contain the predicted positives. Add both endpoints of every still-uncovered edge and keep the smallest verified cover from all the guesses. Since only \(O_{\Delta,\epsilon}(\log N)\) points enter any local class, the algorithm is polynomial-time for each fixed \(\Delta,\epsilon\) and range exponent.

For the true guess the retained sample lies in \(U\). Write \(u=|U|\), and let \(K\) be its cardinality. Conditionally on \(K\), it is a uniform \(K\)-subset of \(U\). Drawing a test point uniformly from the remainder and forgetting which one was the test makes it uniform among the resulting \(K+1\) points. Thus the expected number of errors on \(U\), including zero training errors, is at most \(u\,\mathbb E[2d/(K+1)]\). For sampling without replacement the hypergeometric identity gives

\[
\mathbb E[1/(K+1)]=\frac{N+1}{(u+1)(m+1)}\left(1-\frac{\binom{N-u}{m+1}}{\binom{N+1}{m+1}}\right).
\]

The cases \(u=0\), \(K=u\), or \(m=N\) need no test-point estimate on an empty remainder. In particular the expected error count is at most \(2d(N+1)/(m+1)\).

Every selected or repaired vertex outside \(J\) lies in \(S\). A falsely included member of \(J\) before repair counts as one prediction error. A member of \(J\) added by repair has a missed neighbor in \(P\). Consequently the final size is at most \(|S|+\#\mathrm{FP}_J+\Delta\#\mathrm{FN}_P\). Taking \(m\) with sufficiently large constant and applying Markov's inequality proves the claimed success probability. The algorithm can recognize covers directly without access to the target labels.

### Consequence for the monograph's cubic family

The graph with each core edge replaced by a three-edge path has \(N=4n\) vertices. Its cover optimum is the core optimum plus the number of core edges, and any cover projects to a core cover after subtracting at least that many vertices. Thus a deterministic polynomial-range sketch with wide gate allowance \(\tau(H)-1+cN+o(N)\) yields a randomized polynomial-time algorithm producing a core independent set within \((4c+\epsilon)n\) of optimum with constant success probability, for every fixed \(\epsilon>0\). The projected output is always a genuine independent set. The gap reduction cited by the monograph at its one-bit lower bound therefore gives the same coefficient \(\delta_3/8\) for **every** polynomial-range sketch under \(\mathrm{NP}\ne\mathrm{RP}\). In particular this conditional coefficient is independent of the range exponent. Randomized one-bit cover-OR writing suffices for the same infimum if the extraction randomness is allowed. A deterministic equality for all nonlinear sketches needs further work. [Cubic independent-set gap, proof of Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf)

Deterministic enumeration of all samples yields the same lower coefficient under \(\mathrm{NP}\not\subseteq\mathrm{QP}\). At least one sampled set works on each instance, all candidate covers can be checked, and there are \(N^{O_\epsilon(\log N)}\) samples.

## Deterministic subclasses with unrestricted decoders

**Linear encoders.** Assume \(E(x)=Mx\) up to a fixed affine translation, with \(b=O(\log N)\) bits or binary rank \(O(\log N)\) after a computed basis change. Let \(w_v=M e_v\) and \(A=\operatorname{span}\{w_v:v\in J\}\). Inputs supported on \(J\) show that \(D\) is constant zero on this subspace after normalizing the origin. For each edge, \(w_u+w_v\notin A\). Choose \(t\) independent random functionals from the annihilator of \(A\) and include vertices on whose column at least one functional is nonzero. Only members of \(S\) can be included. Any edge with both ends missed has its sum killed by all \(t\) functionals, an event of probability \(2^{-t}\). Therefore some choice leaves at most \(2^{-t}|E_H|\) uncovered edges; add one endpoint per such edge. Enumerate *all* ambient \(t\)-tuples in \(2^{tb}\) time. The procedure selects the best repaired cover without knowing \(A\). For fixed \(\epsilon\) and fixed maximum degree, choose constant \(t\) to obtain \(|S|+\epsilon N\) deterministically. The monograph recovers a cover from any one-bit writer at its original allowance. Conversely, given that cover, four-color its induced graph on this subcubic family. Parity within each nonempty color class gives a linear encoder, and the OR of these parities fits using exactly the cover size minus one gates. Hence the infimum additive coefficient for linear encoders and arbitrary decoders equals the one-bit infimum.

**Union-preserving encoders.** Identify inputs with subsets of \(V\), and suppose \(E(U\cup W)\) is determined by \(E(U),E(W)\). The resulting binary operation on the range is associative, commutative and idempotent. Let \(a=E(J)\). For every address \(b\) and one of its representative sets \(U_b\), form \(R_b=\{i:E(U_b\cup\{i\})\ne b\}\). The set \(R_a\) is contained in \(S\). If an edge \(uv\) has both ends outside \(R_a\), the union operation gives \(E(J\cup\{u,v\})=a\), contradicting \(F(J)=0\) and \(F(J\cup\{u,v\})=F(e_u+e_v)=1\). Obtain a representative of every reachable address by breadth-first search from the empty set, testing each one-element addition on a stored representative. The union hypothesis ensures well-defined transitions and completeness of the search. Taking the smallest verified \(R_b\) gives a cover of size \(\le s+1\) exactly in polynomial time. An OR over a computed cover itself gives a union-preserving one-bit encoder with cover size minus one gates.

### Additive encoders over every finite abelian group

Let \(G\) be a finite abelian group of size \(M=N^{O(1)}\), given in cyclic coordinates, and let the public encoder be \(E(x)=a_0+\sum_v x_va_v\) in \(G\). For every positive integer \(t\), a deterministic algorithm running in \(M^{t}\operatorname{poly}(N,\log M,t)\) time returns a cover of size at most

\[
|S|+4t\ln M+\Delta(2/3)^t |P|.
\]

In particular, every fixed positive additive loss \(\epsilon N\) is attainable in polynomial time, with exact search on the finitely many small sizes if needed. This includes cyclic groups of prime or composite order and groups of arbitrary exponent. The binary linear construction supplies the converse on the cubic family. Consequently the deterministic infimum of the additive coefficient on that family is the one-bit infimum for this entire class of additive writers. A public group law or coordinates are part of this structural hypothesis.

Translate out \(a_0\). Let \(\mu\) be the distribution of \(\sum_{j\in J}X_ja_j\) for independent fair bits \(X_j\), and write \(A\) for its support. For each \(p\in P\), the sets \(A\) and \(A+a_p\) are disjoint. Indeed, every vector supported on \(J\) has composed output zero, while adjoining \(p\) gives output one. The decoder is a function of the address.

For a character \(\chi\) of \(G\), put \(z_\chi=|\mathbb E_{g\sim\mu}\chi(g)|^2\), \(Z=\sum_\chi z_\chi\), and \(q_\chi=z_\chi/Z\). Orthogonality gives

\[
\sum_{g\in G}\mu(g)\mu(g-a_p)=\frac1M\sum_\chi z_\chi\operatorname{Re}\chi(a_p)=0,
\qquad
z_\chi=\prod_{j\in J}\frac{1+\operatorname{Re}\chi(a_j)}2.
\]

Call a column detected by \(\chi\) when \(\operatorname{Re}\chi(a_v)\le1/2\). The first identity gives \(\mathbb E_q\operatorname{Re}\chi(a_p)=0\), so every positive column is detected with probability at least \(1/3\). For any \(\chi\) with \(q_\chi>0\), the second identity and \(-\ln x\ge1-x\) give

\[
\tfrac12\sum_{j\in J}(1-\operatorname{Re}\chi(a_j))\le-\ln z_\chi.
\]

Its expectation is \(H(q)-\ln Z\le\ln M\), since the trivial character has \(z_\chi=1\). Each detected ignored column contributes at least \(1/4\) on the left. A character drawn from \(q\) therefore detects at most \(4\ln M\) ignored columns on average.

Take the union of the detections of \(t\) independent characters and repair every uncovered edge as above. Positive columns are missed with probability at most \((2/3)^t\), and the union bound gives at most \(4t\ln M\) expected false detections on \(J\). The repair charge proves existence of the stated cover. Enumerate all ambient \(t\)-tuples of characters, compute the verified covers, and return the smallest. Neither \(q\) nor \(J\) is supplied to this procedure. The threshold comparison is exact with integer arithmetic. Under cyclic coordinates every character value is \(\exp(2\pi i k/L)\), where \(0\le k<L\) and \(L\) can be taken to be the exponent of \(G\). The test is \(L\le6k\le5L\).

## An open deterministic question

Can the sample in the arbitrary-encoder theorem be chosen deterministically in polynomial time from \(H\) and the evaluator, while preserving an arbitrarily small additive loss? A proof would identify the infimum additive overhead for all polynomial-range sketches with the one-bit infimum. Exhaustive search over the sampling choices costs quasipolynomial time. The local concept classes have efficiently computable traces on \(O(\log N)\)-sets. A deterministic method could use that access, the bounded-degree edge constraints, or another property of the wide writer. The group and union theorems are examples where the public address operations eliminate the sampling step.
