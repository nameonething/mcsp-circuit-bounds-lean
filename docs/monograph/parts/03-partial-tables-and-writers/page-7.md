<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 6](page-6.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 7 of 7 · [Graph encodings, equality of minima and SAT self-reduction, page 1 →](../04-graph-encodings/page-1.md)

# Part 3. Partial tables, total writers and unrestricted sharing

<!-- navigation:end -->

<a id="writers-ilangolistdecoding"></a>

### 3.29  Deterministic list decoding up to the density of Ilango's zero rows

For $r\ge2$ let $`F_\pi(x,y,z)=\bigvee_i z_i(y_i\lor x_{\pi(i)})`$ and $`Z_\pi=F_\pi^{-1}(0)`$. For $0\lt \delta\le1$ there is a deterministic algorithm that, from an arbitrary complete $`N=8^r`$-row table $T$, lists all $\pi$ satisfying

```math
\mathrm{dist}(T,F_\pi)\le(1-\delta)5^r.
```

Its running time in elementary bit operations is

```math
2^{O(r+\log^2(r+1)+\log(2/\delta)\log(r+1))},
```

with the threshold supplied as an integer number of rows. In particular this is polynomial in $N$ when $\delta$ is fixed, inverse-polynomial in $r$, or even $2^{-O(r/\log(r+1))}$. In the latter regimes the list may be of exponential size in $r$ while still polynomial in $N$. The all-one table has distance $5^r$ from every permutation. Indeed the simple common table whose zeros are all addresses with $z=0$ has distance $5^r-4^r$ from every permutation. Hence a full permutation list can be forced already at relative radius $1-(4/5)^r$.

The size of the list admits a more direct bound. If $\pi,\sigma$ both meet the radius, the triangle inequality gives $`|Z_\pi\cap Z_\sigma|\ge\delta 5^r`$. If they displace $k$ indices, the nontrivial cycles of $\pi^{-1}\sigma$ have a matching of at least $k/3$ vertex-disjoint directed edges. On $`Z_\pi`$, the condition of also lying in $`Z_\sigma`$ avoids each of the corresponding independent forbidden events of probability $2/25$. Hence $\delta\le(23/25)^{k/3}$ and $k\le3\ln(1/\delta)/\ln(25/23)$. All candidates lie within this permutation distance of any one candidate. In particular the list has polynomial size in $r$ for constant $\delta$.

The scale $\log(1/\delta)=O(r/\log(r+1))$ is optimal for **explicitly listing all candidates** in table-polynomial time. Fix $k$ indices, and define a received zero set by imposing $`z_i=0`$ on those indices and the usual five-state identity-permutation condition on every other index. This set has $4^k5^{r-k}$ elements and lies in $`Z_\pi`$ for all $k!$ permutations supported on the chosen indices. Their common distance to the received table is $(1-(4/5)^k)5^r$. If $\log(1/\delta)=\omega(r/\log r)$, take $`k=\min\{r,\lfloor\ln(1/\delta)/\ln(5/4)\rfloor\}`$. Then $(4/5)^k\ge\delta$ and $\log(k!)=\omega(r)$. Writing the full list already exceeds every polynomial in $8^r$. For the BPIS half-preserving family one can cap $k$ at $r/2$ and choose the indices inside that half, with the same conclusion. This output-size lower bound permits algorithms that seek only one additional graph-valid witness.

An instance satisfying the distance bound for an unknown valid BPIS permutation therefore discloses a verifiable BPIS witness in deterministic $2^{O(r)}$ time for the displayed polynomial-time regimes. An algorithm given a graph need only check the candidates against its edges. No promise on the printed table of a NO graph is needed. Ilango's source table, restrictions and timeout in terms of the BPIS parameter appear in the original reduction. [Ilango, Section 4](https://eccc.weizmann.ac.il/report/2020/183/download/#page=20)


<a id="writers-ilangolistdecoding--few-pairs-can-be-hidden-from-the-received-zeros"></a>

#### Few pairs can be hidden from the received zeros

Put $A=T^{-1}(0)$, $W=5^r$, and fix any $\pi$ meeting the radius. Let $`S=A\cap Z_\pi`$. Since $|A|+W-2|S|\le(1-\delta)W$,

```math
|S|\ge\delta W,\qquad |S|\ge|A|/2 .
```

Conditioned on $`Z_\pi`$, the $r$ triples $`(z_i,y_i,x_{\pi(i)})`$ are independent and uniform over the five allowed states. A wrong edge from $i$ to $\pi(j)$, $j\ne i$, has a forbidden event $`E_{ij}=\{z_i=x_{\pi(j)}=1\}`$ of probability $2/25$. Events on vertex-disjoint pairs of the *latent indices* $i,j$ are independent. The algorithm does not need these indices or $\pi$.

Call a wrong edge rare if $`\Pr_S[E_{ij}]\lt 1/100`$. Consider a matching of $q$ rare edges on the latent indices, ignoring their direction. Under $S$ the expected number witnessed is at most $q/100$, so at least half of $S$ witnesses at most $q/50$. Under $`Z_\pi`$ the number witnessed is binomial with mean $2q/25$. The elementary multiplicative Chernoff bound gives

```math
\delta/2\le \Pr_{Z_\pi}[\mathrm{Bin}(q,2/25)\le q/50]
\le \exp(-9q/400)\le \exp(-q/50).
```

Here the probability refers to the $q$ independent forbidden events. Hence $q\le50\ln(2/\delta)$. A maximal matching shows that all rare wrong edges meet at most $2s$ latent vertices for $s=\lceil50\ln(2/\delta)\rceil$.


<a id="writers-ilangolistdecoding--deterministically-finding-informative-samples-without-knowing-s"></a>

#### Deterministically finding informative samples without knowing $S$

List the rows of $A$ and pad its index set with dummy vertices to a power of two $M\lt 2|A|$ (take $M=|A|$ if it is already a power of two). An empty $A$ yields the empty output list. Handle $M=1$ directly or use the one-vertex walk. On the padded vertex set the stationary density $p=|S|/M$ is at least $1/4$.

Use a regular symmetric walk with positive semidefinite transition matrix $P$, stationary uniform measure, and all nonconstant eigenvalues at most $\lambda=1/1000$. A direct construction on $`d=\log_2M`$ bits takes a field $`\mathbb F_Q`$ of characteristic two, where $Q$ is the smallest power of two at least $\max(2,d/\lambda)$. For every $`a,b\in\mathbb F_Q`$ use the additive Cayley step

```math
(\mathrm{Tr}(a b^j))_{0\le j\lt d}.
```

Take $b^0=1$ including $b=0$, and count steps with multiplicity. For each nonconstant Fourier character the eigenvalue is the fraction of $b$ at which a nonzero degree-at-most-$`(d-1)`$ polynomial vanishes. Averaging over $a$ gives this identity by nondegeneracy of the trace character. These eigenvalues are nonnegative and at most $(d-1)/Q$. Degree is $Q^2=O((r+1)^2)$. Field construction is possible by enumerating binary monic polynomials of degree $`\log_2Q`$ and trial division by monic polynomials through half that degree, in time polynomial in $Q$. This is the elementary small-bias construction by polynomial evaluation. [Alon, Goldreich, Håstad and Peralta, explicit almost-independent variables](https://doi.org/10.1002/rsa.3240030308)

Choose a stationary walk of $L=1+\lceil200\ln(2r^2)\rceil$ vertices. We will enumerate all such walks. For the existence proof its probability of staying in $S$ is at least $p^L$. In the uniform inner product put $`v=1_S`$ and $`B=1_SP1_S`$, where multiplying by $`1_S`$ denotes the diagonal restriction. Then $B$ is positive semidefinite, $\langle v,Bv\rangle\ge p^2$, and $`\|v\|^2=p`$. Jensen's inequality on the spectral measure of $v$ gives $\langle v,B^{L-1}v\rangle\ge p^L$. For a set of density $q$, its restricted transition matrix has norm at most $q+\lambda$, by decomposing $P$ into the constant projection plus an operator of norm at most $\lambda$. Thus the probability of staying in that set is at most $q(q+\lambda)^{L-1}$.

For each nonrare wrong edge, $`S\setminus E_{ij}`$ has density $q\le(1-1/100)p$ in the padded space. Since $p\ge1/4$, $q+\lambda\le(1-1/200)p$. The probability of staying in $S$ and missing this edge, divided by $p^L$, is at most $(1-1/200)^{L-1}$. The union over fewer than $r^2$ edges is less than one. Some enumerated walk therefore stays in the honest zeros and witnesses every nonrare wrong edge.


<a id="writers-ilangolistdecoding--listing-the-candidate-matchings"></a>

#### Listing the candidate matchings

For each walk discard it if it visits a dummy vertex. From the others form a bipartite graph on $r$ row and $r$ column indices. Start with all edges and delete $(i,j)$ whenever a visited address has $`z_i=x_j=1`$. On the good walk for a particular $\pi$, its edges all survive and every surviving wrong edge is rare. If the coordinates of columns are relabeled by $\pi^{-1}$ for this argument, those wrong edges all meet the at most $2s$ exceptional latent indices. Every permutation displaces at most $4s$ positions in this graph. Indeed at most $2s$ displaced positions are exceptional themselves, and each remaining displaced position must map into an exceptional position. The number of matchings is at most $(r+1)^{4s+1}$, by choosing and permuting the displaced indices.

Enumerate up to that many perfect matchings for each walk. A depth-first assignment search that first checks that its remaining bipartite subgraph admits a perfect matching has polynomial delay, since every surviving prefix extends to an output. An output limit keeps walks built from misleading received zeros affordable. Filter each proposed permutation by its actual Hamming distance and remove duplicates. The cap includes all candidates on the good walk, so each promised $\pi$ is found. The number of walks is $M(Q^2)^{L-1}=2^{O(r+\log^2(r+1))}$. Checking an individual candidate takes polynomial time in $8^r$, proving the theorem. For an integer-only implementation, powers of two can be used to upper bound the logarithms in the walk length and the matching cap.

The strong deterministic list bound is proved by the walk and counting arguments. The accompanying finite checker separately tests the exact matching decoder, distance formula and the read-once anchor rigidity. Its small examples do not run the asymptotic exhaustive-walk algorithm.

<a id="writers-simpleextensions"></a>

### 3.30  Exact AND-gated extensions of a total scalar truth table

Let $C(f)$ count the gates in a scalar circuit over all sixteen two-input Boolean operations. A signed input, signed gate output or constant can be the output. A read-once function has a formula in which each input occurs at most once. All size claims below use unrestricted gate reuse. The project's signed-projection theorem permits fixing, identifying or negating primary inputs without increasing size. Deleting a gate requires the additional arguments given below. [Circuit model](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L166)

For $d\ge1$, let $`S_d`$ consist of the $`3d`$-bit strings in which each consecutive triple has three identical bits. Write $`f_d=\mathbf1_{S_d}`$. Then $`C(f_d)=4d-1`$. For every function $H$ depending on all $k\ge1$ fresh bits,

```math
C(f_d(x)\land H(y))\le 4d-1+k
\quad\Longleftrightarrow\quad H\text{ is read-once over the full binary basis}.
```

The YES case costs exactly $4d-1+k$. Thus an unrestricted scalar MCSP query at the simple-extension budget recognizes a specific polynomial-time property of an explicitly supplied payload. Even the single equality-of-three base has this property. For the whole independent-triple family, a stronger converse also holds: every AND-gated extension meeting this budget with a common anchor has one identical read-once payload on every marked row. Its proof uses all three varying coordinates per shared bit. See [the complete classification](#writers-tripleclassification).


<a id="writers-simpleextensions--a-lower-bound-for-row-dependent-payloads"></a>

#### A lower bound for row-dependent payloads

Let $`S\subseteq\{0,1\}^p`$ have minimum distance at least three. Consider any fully specified $F(x,y)$ on $p+k$ essential bits that vanishes off $`S\times\{0,1\}^k`$. For $s\in S$, write $`H_s(y)=F(s,y)`$. Let $\pi(H)$ be the smallest count of read-once predicates whose nonempty accepting sets partition $H^{-1}(1)$. Set $\pi(0)=0$. This number is always finite because a singleton is a conjunction of literals. Assume $F$ has a nonempty support and at least one gate. Then

```math
C(F)\ \ge\ p+k-1+
\left\lceil\log_2\sum_{s\in S}\pi(H_s)\right\rceil.
```

In fact, for each trimmed circuit with $g$ gates computing $F$, the right side can be increased by $`\sum_{v:\,\deg^+(v)\ge2}(\deg^+(v)-2)`$. Outdegrees count operand occurrences. The final output wire is the root, with outdegree zero.

**Connectivity of a read-once level set.** Join two cube points when their Hamming distance is one or two. Every nonempty accepting or rejecting set of a read-once formula is connected in this graph. At a root with two nonconstant children on disjoint variables, the parent level set is a union of products $`A_i\times B_j`$, where $i,j$ are child output bits. Each product is connected by induction. Between any two allowed products whose corner bits differ in one child, choose adjacent assignments of that child with opposite outputs. Such a cube edge exists for every nonconstant function. Keep the other child fixed. If both corner bits differ, use such an edge in each child simultaneously, a move of length two. This connects their products even when both intermediate corners are absent. Constant or unary gates simplify, and unused coordinates add a connected free cube. Parity shows that length-two steps can be necessary.

**Cutting the circuit.** Trim to the output cone. Every non-output node has positive outdegree, since all inputs are essential. The $2g$ operand occurrences therefore give

```math
g-(p+k)+1
=\sum_{v\ne\mathrm{root}}\bigl(\deg^+(v)-1\bigr)
=b+\sum_{v:\,\deg^+(v)\ge2}\bigl(\deg^+(v)-2\bigr),
```

where $b$ is the number of nodes with at least two uses. Fix their $b$ bits to a pattern. Starting at the output and at each shared gate, expand its defining expression backwards until reaching a shared input to a gate, where the specified pattern supplies a constant. Require the selected output level and the specified level at each shared gate. A shared primary has a separate literal requiring its specified value. Each private primary occurs in at most one of these expressions, and occurs there only once. This follows by following its unique forward path to its first shared node or the output. Thus the accepting assignments for this pattern are a conjunction of read-once predicates on disjoint coordinates, itself read-once. Conversely, topological evaluation shows that every satisfying assignment for these constraints realizes the pattern. Different patterns give disjoint cells.

By connectivity, a nonempty cell cannot contain two different selector words. A step of at most two cannot change the selector from one codeword to another. Restrict its selector to its unique word. The cell remains read-once on the payload coordinates. Therefore each row $s$ needs at least $`\pi(H_s)`$ nonempty cells, and the total across rows is at most $2^b$. Substituting $`b\ge\lceil\log_2\sum_s\pi(H_s)\rceil`$ in the identity proves both inequalities.


<a id="writers-simpleextensions--exact-budget-completeness-and-a-failed-converse"></a>

#### Exact budget, completeness and a failed converse

Suppose $|S|=2^d$ and $`C(\mathbf1_S)=p-1+d`$. Suppose further that a fixed payload assignment $`y_0`$ accepts all $s\in S$. At the budget $p-1+d+k$, every row must have precisely one nonempty cell and hence a read-once payload. In a trimmed circuit at this budget, exactly $d$ nodes have more than one use, each has exactly two uses, and every pattern of their values appears at the anchor. In particular, no new primary can be a shared node, because every new primary is fixed at the anchor. With $t$ extra gates above the budget, the total excess fanout beyond two at shared nodes is at most $t$. These conclusions hold for every unrestricted realizing circuit within the stated budget.

For $`S_d`$, an equality-of-three circuit uses two XNOR gates and one AND. Conjoining the $d$ triple tests costs another $d-1$, giving $4d-1$. The lower bound with $k=0$ gives $3d-1+d$, since distinct codewords differ in at least three positions and each has a nonempty row. For $`F=f_d\land H`$, any accepting payload supplies a common anchor. All $p+k$ bits are essential. If $H$ is read-once on its $k$ essential inputs, its formula uses $k-1$ binary gates after simplification. Appending this formula and a final AND attains the simple-extension budget. Conversely, the bound forces $\pi(H)=1$, which means that $H$ is read-once. The argument applies to every distance-three code satisfying the same equality for its scalar circuit size.

Read-once recognition is polynomial in an explicit truth table. One direct algorithm enumerates each nontrivial root split $U|V$ of the essential variables of a current restriction. Truth tables representable as $b(g(U),h(V))$ have at most two distinct rows and at most two distinct columns in this split. Their row and column classes give the only two candidate children up to sign. With all variables essential there are exactly two classes in each direction. Conversely, the $2\times2$ quotient matrix then specifies $b$. Each child can be recovered, up to sign, by fixing the opposite side to an assignment where the child is observable. Memoize restrictions of the original table up to sign, with dummy variables deleted by fixing them. There are at most $2\cdot3^k$ such states and at most $2^k$ splits per state. Tabulating the matrices costs polynomial time in $2^k$. Ilango also discusses efficient recognition of total read-once extensions. [FOCS 2020, Section 1.2.2](https://www.rahulilango.com/papers/FOCS2020.pdf)

For a concrete obstruction to the converse for different rows, take $`S_1=\{000,111\}`$ and one new bit $y$. At $y=0$ accept both words. At $y=1$ retain only $000$. The two row predicates are $1$ and $\neg y$. Both are read-once and have the required common anchor. The unrestricted minimum is **five** gates, one more than the simple-extension budget of four. A five-gate circuit computes $`\mathbf1_{S_1}\land\neg(y\land x_1)`$. The finite enumeration below proves the lower bound. Thus a proposed Set Basis or Vertex Cover construction with different read-once predicates at the codewords requires a proof that one circuit realizes them jointly at the budget. The rowwise condition alone cannot supply completeness. A construction using a prescribed common predicate at every word is fully classified by the equivalence above.


<a id="writers-simpleextensions--one-new-bit-and-an-arbitrary-shared-wire"></a>

#### One new bit and an arbitrary shared wire

There is also an exact description for a single control on any nonconstant base $f$. Let $F(x,0)=f(x)$, $F(x,1)=g(x)\ne f(x)$, and let $s=C(f)$. Then $C(F)=s+1$ if and only if some optimal circuit for $f$ admits the following change computing $g$. Choose one primary or gate wire $w$, choose a nonempty subset of its operand occurrences (including the selected final output as an occurrence), and replace these copies of $w$ by $\phi(w)$ for a single $`\phi\in\{0,1,\neg\}`$. Retain the signs at the selected occurrences.

For the forward implication, trim an optimal circuit for $F$ and absorb all constant and unary gates. Fix $y=0$. Every distinct gate directly reading $y$ becomes unary or constant and can be removed. Since $f$ requires $s$ gates, $y$ must have exactly one such reader $J(y,w)$. Its other operand is independent of $y$. If $J(0,w)$ is constant, $J$ cannot be the output because $f$ is nonconstant. At least one successor becomes unary or constant, saving a second gate. Hence $J(0,w)$ is signed $w$. Bypass $J$ and absorb this sign into its consumers, including the sign of a final output. The resulting $`s`$-gate circuit for $f$ is optimal. The original second cofactor differs exactly at the reconnected occurrences by the unary map $J(1,w)$ with the bypass sign removed. Identity would give $f=g$, leaving precisely the three indicated possibilities. In reverse, the extra full-basis gate with cofactors $w,\phi(w)$ can feed all chosen occurrences. Fixing the control removes at least one gate from any realizing circuit, so $s+1$ is exact. This works for an output literal as well.

A specified optimal circuit with $s$ gates has at most $2s+1$ occurrences for any single wire, even with unbounded fanout. All single-wire changes on this circuit can therefore be checked in $2^{O(s)}\mathrm{poly}(2^p,s)$ time by evaluating both cofactors. For $s=O(p)$, this is polynomial in the explicit truth-table length. Consequently, selecting a subset of the uses of one wire inside a given linear-size optimal circuit cannot by itself encode an NP-hard YES criterion unless P=NP. Applying the result to every possible optimal circuit requires access to all the relevant realizations.

Ilango's 2020 result proves ETH-hardness for partial tables. Carmosino, Dang and Jackman develop more general descriptions by inserting trees at selected outgoing uses of optimal circuits. Their 2026 polynomial-time XOR classification treats De Morgan bases with charged or free negations. Here a binary XOR costs one gate. The one-control characterization specializes the splicing principle to that basis. The distance-three argument above addresses an unrestricted AND-gated extension with arbitrarily many new bits. [Ilango, FOCS 2020](https://www.rahulilango.com/papers/FOCS2020.pdf) · [Carmosino, Dang and Jackman, STACS 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2026.23)


<a id="writers-simpleextensions--finite-replay"></a>

#### Finite replay

`python check_extensions.py` enumerates every fully essential read-once table on one through five variables. It verifies the distance-two connectivity for $2,10,114,2154,56946$ tables, respectively. Independently it enumerates all $13,624$ signed four-input scalar tables of size at most four. For every nonconstant three-input base of size at most three, it tests the one-wire description against all four-input unrestricted targets at the exact one-extra-gate budget. The two enumerations agree on all $1,989$ cofactor pairs up to simultaneous complement. For the equality-of-three base at control zero, retaining neither word, only $000$, only $111$, or both words at control one has respective exact costs $4,5,5,3$. The general theorems above are mathematical arguments. The replay verifies these finite cases.

<a id="writers-tripleclassification"></a>

### 3.31  All AND-gated simple extensions of independent equality triples

Let $`S_d=\{(b_1,b_1,b_1,\dots,b_d,b_d,b_d):b_i\in\{0,1\}\}`$, with $d\ge1$. Let $F(x,y)$ be a fully specified table depending on its $3d+k$ inputs. Assume

```math
F(x,y)\le\mathbf1_{S_d}(x)\quad\text{for every }x,y,\qquad
F(x,y_0)=\mathbf1_{S_d}(x)\quad\text{for one common }y_0 .
```

Then $`C_{B_2}(F)\le4d-1+k`$ **if and only if**
```math
F(x,y)=\mathbf1_{S_d}(x)\land H(y)
```
for one read-once payload $H$. In the YES case the minimum is $4d-1+k$. In particular, even two different read-once payloads at marked rows rule out the simple-extension budget. This class of AND-gated total extensions is decidable in time polynomial in the table length. It allows arbitrary fanout, all sixteen binary gates, and a signed or constant output.


<a id="writers-tripleclassification--every-shared-bit-is-used-to-encode-selector-information-at-the-anchor"></a>

#### Every shared bit is used to encode selector information at the anchor

Take a trimmed minimum circuit with at most $4d-1+k$ gates. Use the shared-node cut and distance-two connectivity proved in `SimpleExtensions.md`. There are exactly $d$ shared nodes, each with two operand occurrences. Every assignment $`\sigma\in\{0,1\}^d`$ to their values appears on exactly one codeword $x(\sigma)$ at the anchor. Globally its accepting cell has this same selector $x(\sigma)$. This follows because the entire cell is a read-once support contained in $`S_d\times\{0,1\}^k`$, and is connected by Hamming steps of length at most two. The $3d$ selector coordinates each vary as $\sigma$ ranges over all patterns. No payload primary can be shared because the anchor fixes it.

After the cuts there is one binary formula tree rooted at the scalar output and one rooted at each shared gate. Each operand occurrence of a shared node is a boundary leaf labeled with its bit $`\sigma_j`$. A shared primary has a separate constraint fixing its input to this bit. All private primary occurrences in the trees are disjoint. Fix $\sigma$ and the anchor $`y_0`$. Each tree has exactly one satisfying assignment to its private selectors, since its conjunction with the other disjoint root constraints has exactly one complete selector assignment.

For a given private selector $v$, follow its path up to the highest subtree containing $v$ and no other private selector. Call this subtree $`T_v`$. Distinct private selectors have disjoint $`T_v`$. If $`T_v`$ is below its tree root, its parent has private selectors in both children. For each $\sigma$, both children remain nonconstant in their private selectors at the anchor. Losing dependence on a private bit would make the tree insensitive to that bit and contradict its unique satisfying assignment. Moreover, the output value attained at this parent on the satisfying assignment must have a unique preimage corner in its binary gate table. If another corner gave the same output, it could be attained by choosing assignments in the two independent children. This would give a second satisfying selector assignment. Consequently the values required of both children are fixed by the gate's unique exceptional corner and are independent of $\sigma$. At a tree root the required level is fixed for the scalar output and is $`\sigma_j`$ for a shared gate.

Count the following $3d$ resources.

* The two boundary leaves for each shared node give $2d$.
* Each shared primary has its own specified value. Each shared gate has its own variable target level. Together these give another $d$.

A varying shared selector uses its primary's specified value. Each varying private selector $v$ must have a boundary leaf inside $`T_v`$, or $`T_v`$ must be the entire tree of a shared gate so that its target level varies. Indeed, with fixed $`y_0`$, no boundary leaf in $`T_v`$, and a fixed required level, the unique value of $v$ would be independent of $\sigma$. These resources for different selectors are disjoint. All $3d$ selectors vary. Equality of the two counts forces each selector to have exactly one of these resources and leaves none unused.


<a id="writers-tripleclassification--all-shared-nodes-are-primary-selector-inputs"></a>

#### All shared nodes are primary selector inputs

If there were a shared gate, its target resource would be assigned to its tree's sole private selector $v$. That tree has no boundary leaf, since a boundary leaf would supply a second resource to the same selector. Its output is a Boolean function $B(v,Y)$ of $v$ and its private payload variables. At $`y_0`$, the unique satisfying $v$ depends bijectively on the prescribed bit $`\sigma_j`$, since the value of $v$ varies and both levels of $B$ are attained.

Fix an arbitrary local assignment $(v,Y)$ and let $b=B(v,Y)$. Pick any pattern with $`\sigma_j=b`$, and satisfy every other private tree using its anchor assignment. The trees have disjoint primary variables, and their equations enforce this pattern. Thus this is a globally accepting assignment. Its selector must be $x(\sigma)$, so $v$ must have the unique anchor value corresponding to $b$. It follows for all local assignments that $B(v,Y)$ is the same signed literal of $v$. Any of its payload variables would therefore be inessential in $F$. With no payload variables or boundary leaves, a binary gate tree cannot have just one private primary occurrence. This excludes a shared gate. Hence the shared nodes are $d$ selector primaries, which we call $`u_1,\dots,u_d`$.

There is now just one formula tree. Each of the other $2d$ private selector inputs $`v_i`$ has precisely one boundary leaf in $`T_{v_i}`$. Write $`u_{j(i)}`$ for its shared primary. No shared occurrence lies anywhere else. At the anchor, fixing the payload leaves in $`T_{v_i}`$ gives a two-variable read-once tree on $`v_i,u_{j(i)}`$. Its required level is fixed at the parent as shown above. It must have exactly one valid $`v_i`$ for each value of $`u_{j(i)}`$, and this $`v_i`$ varies between the two settings. Thus that level set on the two bits is a diagonal. In particular, the physical gate at their least common ancestor is XOR or XNOR. To see this, the two incoming paths and the path upwards to the root of $`T_{v_i}`$ act as unary maps at the anchor. Nonconstant dependence on both inputs makes all three maps signed identities. Applying signs to a gate preserves the XOR/XNOR class.

At the anchor each choice of $`u=(u_1,\dots,u_d)`$ has one accepted codeword. Equivalently the map $x\mapsto u$ is a bijection from $`S_d`$ to the $`d`$-cube. The two nonshared coordinates in each original triple are therefore determined by its shared coordinate. This also follows directly from the form of $`S_d`$.


<a id="writers-tripleclassification--every-nonempty-selector-slice-is-the-entire-code"></a>

#### Every nonempty selector slice is the entire code

Now fix any payload $y$ for which $F(\cdot,y)$ accepts at least one word. Every private selector $`v_i`$ remains essential in this slice. Flipping it alone at an accepted word leaves $`S_d`$. After fixing $y$, each of the two paths below the XOR/XNOR in $`T_{v_i}`$ is a unary map of its own input, and the path above is unary. A path with constant image on the $`v_i`$ side, or above the XOR/XNOR, would make the whole slice independent of $`v_i`$. Hence these two maps are bijections. For either value of $`u_{j(i)}`$, the output of the subtree is therefore a bijective function of $`v_i`$, even if the path on the $`u_{j(i)}`$ side has become constant.

Start with any accepting selector of this slice and remember the $2d$ outputs of the $`T_{v_i}`$. Choose the $d$ shared primaries $u$ arbitrarily. One can independently choose each $`v_i`$ to restore its remembered subtree output. All occurrences of the $`u_j`$ lie inside these subtrees, and all remaining payload bits have already been fixed. The output of the full circuit is still one. Thus every one of the $2^d$ choices of $u$ has an accepting selector. Since the slice is contained in $`S_d`$, it equals $`S_d`$.

Define $H(y)=F(0^{3d},y)$. The preceding paragraph proves $`F=\mathbf1_{S_d}\land H`$. The cut argument gives one read-once cell per codeword, so $H$ is read-once. Conversely compute each triple equality in three gates, conjoin the $d$ outputs in $d-1$ gates, and append the $k-1$ gates for an essential read-once $H$ and one AND when $k\ge1$. For $k=0$ the anchor forces $H=1$ and the base circuit suffices. The cut bound gives the matching lower size. Testing one common row function and then applying full-basis read-once recognition decides this entire promise class in polynomial time.

At $k=0$ the argument describes all optimum circuits up to absorbed signs. Each nonshared primary meets its own shared primary at an XOR/XNOR and no other selector lies below this gate. After these comparisons the remaining binary branches each require a unique exceptional corner, so the scalar output is a conjunction of the equality predicates. The $d$ shared primaries are one per triple, used twice each.


<a id="writers-tripleclassification--small-cases"></a>

#### Small cases

The independent unrestricted four-input enumeration in `check_extensions.py` verifies $d=k=1$. For $d=1,k=2$, there are $8^2=64$ pairs of two-bit row payloads accepting the common anchor $00$. Exactly 57 resulting functions depend on all five inputs. The separate one-excess circuit recognizer from the preceding research pass finds exactly five with size at most five. These are precisely the five pairs of identical fully essential payloads containing the anchor. The optional checker command is documented in `check_extensions.py`. The counting and tree arguments establish the general classification.

<a id="writers-shared-linear-wires"></a>

### 3.32  Which witness can a total linear-query table hide?

A total scalar table can have many implementations that use different internal encodings of the same data. For the family below, any implementation using exactly one shared bit per bit of independent data has a simultaneous linear replacement for all of its nonadaptive row decoders. The replacement preserves every forbidden wire in every row. This remains true when a sufficiently small constant times $1/\sqrt d$ of the possible $`d`$-bit payloads are absent. The order of this erasure tolerance is sharp. The conclusion counts shared bits and their uses. A scalar circuit can use exponentially fewer gates than the sum of these uses.


<a id="writers-shared-linear-wires--extracting-a-basis-from-the-wires"></a>

#### Extracting a basis from the wires

Let $`b_1,\ldots,b_m`$ span $`\mathbb F_2^d`$, where $d\ge1$. A writer with publicly specified payloads $`p(r)\in\mathbb F_2^d`$ prints the total table

```math
T(e,r)=b_e\cdot p(r).
```

Edge or query addresses can be padded by repeating a row. An implementation first computes any $d$ Boolean wires $y=h(r)$ independent of $e$. For each row $e$, a private Boolean decoder may inspect a fixed set $`S_e`$ of those wires and must return $T(e,r)$ for all $r$. The wire functions and decoders may be nonlinear. The decoders may share the wires. The hypotheses require all data reaching a decoder to pass through that interface.

**Theorem.** If every $`d`$-bit payload occurs, there is an invertible matrix $V$ with columns $`v_1,\ldots,v_d`$ such that

```math
b_e\cdot v_i=0\qquad (i\notin S_e).
```

Consequently the new wire vector $V^{-1}p(r)$ works for every row, with each answer given by the parity of a subset of its original allowed wires.

**Proof.** Since the queries span, their responses determine $p(r)$. Each memory word therefore determines one payload. With $2^d$ payloads and $2^d$ memory words this is a bijection $g:y\mapsto p$. For each $i$, let $`D_i`$ consist of all differences $`g(y)+g(y+e_i)`$ on edges parallel to coordinate $i$. Every query read without $i$ annihilates $`D_i`$. For any $`J\subseteq[d]`$, the images of one $`J`$-face lie in a single coset of $`\mathrm{span}(\bigcup_{i\in J}D_i)`$, by following paths in the face. Its $2^{|J|}$ images are distinct. The span therefore has dimension at least $|J|$. The linear form of Rado's independent transversal theorem now gives independent representatives $`v_i\in D_i`$. These form the required columns. Selecting differences at different base points is essential. The three-bit permutation with values $(0,1,2,4,3,5,6,7)$ in binary order has a singular matrix of edge differences at every individual base point. [Rado, *A theorem on independence relations*](https://doi.org/10.1093/qmath/os-13.1.83)

The basis can be extracted in time polynomial in the printed table and the supplied circuit, given its designated shared wires. Evaluate those wires and form the edge differences. Extend a partial choice by testing Rado's dimension inequalities in the quotient by the vectors chosen so far. Enumerating all subsets of remaining indices costs at most $2^d$ rank tests per candidate. At most $d2^{d-1}$ cube edges supply candidates.


<a id="writers-shared-linear-wires--how-much-of-this-witness-is-public"></a>

#### How much of this witness is public?

All invertible encodings of the same payload give exactly the same total table. Thus the table cannot identify which basis a particular circuit uses. It can still produce a feasible basis for **prescribed** read sets. With $B$ the matrix of query rows, wire $i$ must take a vector in $`K_i=\bigcap_{e:\ i\notin S_e}\ker b_e`$. Apply the same independent-transversal algorithm to bases of $`K_i`$. Conversely, such a transversal immediately supplies a valid linear encoding. Even if $B$ and $p$ were withheld, choose any $d$ independent columns of the table as a basis for its column space. The entries of those columns give a replacement $B$, and expressing the remaining columns in that basis gives the payloads up to a change of coordinates.

The minimum **sum** of row read counts is also publicly computable. Give a nonzero vector $v$ weight $\mathrm{wt}(Bv)$, or the weighted sum of its nonzero entries for nonnegative row costs. Among bases of $`\mathbb F_2^d`$, minimize total weight by taking the cheapest independent vectors in order. The theorem proves optimality over nonlinear encodings as well. On the full cube a private full-basis decoder with $k\ge1$ essential wire inputs needs at least $k-1$ gates by connectivity. Parity on $k$ wires attains this bound. Thus the same minimum, less one for each nonzero query row, also gives the optimal sum of private decoder gates when the encoder is free and gates inside separate decoders are counted separately. Enumerating the $2^d$ candidate vectors is polynomial in the printed table length here.


<a id="writers-shared-linear-wires--erased-payloads"></a>

#### Erased payloads

When only some payloads occur, choose one memory word for each distinct payload. They form a set $`Y\subseteq\{0,1\}^d`$ with an injective map $`g:Y\to\mathbb F_2^d`$. All addresses, including duplicates, still have prescribed answers. Define $`D_i`$ using only the edges with both endpoints in $Y$.

**Dense case.** There is an absolute $`c\gt 0`$ such that $`|Y|\gt (1-c/\sqrt d)2^d`$ still guarantees the theorem. For every set $J$ of $k\ge1$ coordinates, some $`k`$-face has at least the overall occupied fraction. In this face some occupied component has more than $2^{k-1}$ vertices. Its images are distinct and lie in one coset of the edge-difference span, giving dimension at least $k$. Rado applies as before. The new linear representation works on all observed payloads, including addresses omitted when choosing representatives.

Here is the separator bound used in that argument. A subset of $`Q_k`$ of size between $2^k/4$ and $2^k/2$ has external vertex boundary at least $`c_0 2^k/\sqrt k`$ for some absolute $`c_0\gt 0`$. Harper's vertex-isoperimetric theorem reduces this to an initial segment in simplicial order. Write it as all levels through $j$ plus part $P$ of level $j+1$. Its boundary includes the unused portion of level $j+1$ and the upper shadow of $P$. Double-counting incidences bounds the shadow below by $|P|(k-j-1)/(j+2)$. Throughout this size range, $j=k/2+O(\sqrt{k})$ by the binomial variance bound, so this ratio is bounded below by a positive constant for large $k$. Stirling's bounds give $\binom{k}{j+1}=\Omega(2^k/\sqrt k)$. Finitely many small dimensions can shrink the constant. If no surviving component exceeded half and at least three quarters of the cube survived, a union of components of size between one quarter and one half could be chosen greedily. Its entire exterior boundary would be erased. Taking $`c\lt \min(c_0,1/4)`$ contradicts the assumed density for every $k\le d$. [Harper, *Optimal numberings and isoperimetric problems on graphs*](https://doi.org/10.1016/S0021-9800%2866%2980059-5)

**Sharp order.** For even $d\ge4$, delete precisely the middle weight level of the memory cube. Map the remaining lower half injectively to payloads whose first bit is zero and the remaining upper half injectively to payloads whose first bit is one. The halves have equal size. Use $d$ copies of the first-coordinate query, requiring copy $i$ to omit wire $i$. Each copy can output one exactly when at least $d/2$ of its remaining $d-1$ wire bits are one. Include the other coordinate queries with all wires allowed, so the rows span. The image has $`2^d-\binom d{d/2}\gt 2^{d-1}`$ payloads. Any linear memory encoding distinguishing them must be invertible. For each nonzero direction $v$, two payloads in the image differ by $v$, since two sets of more than half the cube intersect after any translation. If an inverse basis column $`v_i`$ changes the first payload bit, that pair defeats the omission of wire $i$. Hence every inverse basis column would need first bit zero, contradicting independence. This rules out even a linear memory encoding with arbitrary nonlinear decoders under the prescribed omissions. The missing proportion is $\Theta(1/\sqrt d)$. A writer can realize the example as a total rectangular table by indexing the retained columns and duplicating one on padding.

**Exact test for a specified occupied set.** Suppose $`|Y|\gt 2^{d-1}`$. Some injective labeling of $Y$ admits a query family and read sets with a nonlinear solution and no linear one if and only if the following packing exists. Choose a nonempty $`J\subseteq[d]`$. Form the connected components of $Y$ using only edges in directions $J$. Their cardinalities must fit into $2^{d-|J|+1}$ bins of capacity $2^{|J|-1}$ each.

Indeed, if an injective labeling fails Rado's condition at $J$, its edge differences there lie in a subspace of dimension $|J|-1$, after extending the subspace if necessary. Each component fits in one coset, giving the packing. If a packing exists, take any subspace of that dimension and label the components by distinct points within the assigned cosets. All differences in directions $J$ lie in this subspace. For each $i$ include each query in $`D_i^\perp`$ with allowed set $`[d]\setminus\{i\}`$, and add all ordinary coordinate queries with every wire allowed. Each of the omission decoders exists because any two occupied words equal on its permitted coordinates give the same response. A linear encoding that answers these queries must be invertible by the image size. For each column $`v_i`$ of its inverse, the more-than-half intersection argument gives an observed pair differing by $`v_i`$. Therefore $`b\cdot v_i=0`$ for every $`b\in D_i^\perp`$, forcing $`v_i\in\mathrm{span}(D_i)`$. The deficient dimension for $J$ makes such a basis impossible. Conversely, when every labeling satisfies Rado's condition its transversal works for any row family and permitted read sets.


<a id="writers-shared-linear-wires--an-unrestricted-scalar-circuit-can-share-across-all-rows"></a>

#### An unrestricted scalar circuit can share across all rows

Take every parity query, addressed by its $`d`$-bit mask $b$, and set $p(r)=r$. Every nonlinear $`d`$-wire representation has at least $d2^{d-1}$ total row-wire dependencies, since a linear basis change permutes the masks and exactly half use each coordinate.

The same sum lower bounds the **worst-case decision-tree depths summed over rows**, even for adaptive row decoders. For any bijective encoding, the $2^d$ functions $y\mapsto(-1)^{b\cdot g(y)}$ form an orthogonal basis. Rows whose decoder depth is at most $t$ lie in the real multilinear polynomial space of degree at most $t$, of dimension $`\sum_{i=0}^t\binom di`$. This follows by expanding the leaf indicators of each decision tree. The number of such rows is at most this dimension. Summing the corresponding lower bound on rows of depth greater than $t$ over $0\le t\lt d$ gives $d2^{d-1}$. Reading the coordinates in each mask attains equality.

The ordinary scalar complexity of the same fully specified table is **exactly $`2d-1`$**. Compute $d$ coordinatewise ANDs and combine them with $d-1$ XORs. All $2d$ input bits are essential. A connected binary output cone with $s$ gates can use at most $s+1$ distinct primary inputs, so the construction is optimal. Any transfer to ordinary MCSP that charges private row costs must account for this sharing, including when the storage width is optimal. An unrestricted circuit can also mix address and payload before it forms its shared wires. A general circuit normalization with a charged cost for such mixing remains missing. The exact support theorem concerns zero-redundancy interfaces. Circuit and data-structure linearization with more storage and other cost measures has a wider literature. [Ko, *Lower Bounds for Linear Operators*](https://arxiv.org/abs/2509.02730)


<a id="writers-shared-linear-wires--finite-replay"></a>

#### Finite replay

Run Python on the companion checker. It verifies every one of the 40,320 permutations and all 40,320 one-erasure injections at fixed erased memory position in dimension three. Input translation gives the other positions. Exactly 1,344 of the complete permutations have singular edge derivatives at every individual base point. It checks the middle-layer examples in dimensions four, six and eight, and the inner-product counts for all 20,160 invertible four-bit bases. Exhausting damaged memory patterns with more than half occupancy through dimension four gives no obstruction in dimension two. The first damaging patterns require three erasures out of eight in dimension three and six out of sixteen in dimension four. The general erasure and unrestricted gate statements above are mathematical proofs. [Finite checker](../12-replay-and-sources.md#verification)

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 6](page-6.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 7 of 7 · [Graph encodings, equality of minima and SAT self-reduction, page 1 →](../04-graph-encodings/page-1.md)

<!-- navigation:end -->
