<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 5](page-5.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 6 of 7 · [Page 7 →](page-7.md)

# Part 3. Partial tables, total writers and unrestricted sharing

<!-- navigation:end -->

<a id="writers-signedorbitcompletion--what-the-signed-action-actually-recognizes"></a>

#### What the signed action actually recognizes

For a generating set, make a graph on the $N$ addresses, labelling the edge from $x$ to $gx$ by $\chi(g)$. The reverse edge has the same label. A component with no closed walk of odd label sum has exactly two equivariant Boolean orientations, obtained by choosing a root bit and propagating along paths. A component with an odd walk has an odd stabilizer at its root, and by conjugation at every vertex. No equivariant orientation exists there. Thus an explicit partial instance can specify one arbitrary root bit on each orientable component and leave every other component unspecified. Breadth-first search propagating bits detects contradictory cycles and writes its full partial table in time polynomial in $N$ and the explicit generator description. Adding the canonical zero on the contradictory components gives the scalar table above.

This is a nonvacuous partial-to-total compiler for the circuit-size problem of computing consistent signed orientations. It permits a different odd stabilizer element at every hole and requires no small circuit deciding component orientability. If one tries to place the SAT decision solely in whether a given explicit-graph vertex has an odd stabilizer, the same breadth-first search decides that test in polynomial time. An NP-hard orientation-size promise satisfying the stated gap and action-evaluation costs remains to be constructed.

**A logarithmic list can be necessary for this AND construction.** Let $`G=\mathbb F_2^d`$, $d\ge2$, and $`\chi(g)=g_1`$. For each nonzero linear character $\beta\ne\chi$, choose $`h_\beta`$ with $`\chi(h_\beta)=\beta(h_\beta)=1`$, take the hole orbit $`G/\langle h_\beta\rangle`$, and on that orbit choose the completion $`C([u])=(\chi+\beta)(u)`$. This is well-defined and assumes both bit values. Include two more hole orbits for $\beta=\chi$, with any odd $h$ and constant completions 0 and 1. One additional regular orbit can be specified with $p(u)=\chi(u)$.

For a list of at most $d$ elements, its affine difference span has dimension $\lt d$, so a nonzero $\beta$ is constant on the list. On the corresponding orbit the adjusted evaluation equals $`C([u])\oplus\beta(g)`$. Choose a point with all such evaluations equal to 1, using the appropriate constant-copy orbit if $\beta=\chi$. Thus this list fails. The list $`0,e_1,\ldots,e_d`$ succeeds because every nonzero $\beta$ varies on it. There are $O(2^{2d})$ addresses. Unused binary addresses can be added as singleton hole orbits fixed by all elements; the exhibited list still succeeds there. The lower bound concerns this particular evaluator form and this completion.


<a id="writers-signedorbitcompletion--the-translated-linear-sharing-test"></a>

#### The translated linear-sharing test

The explicit partial-MCSP reduction of Hirahara uses linear secret reconstruction followed by XOR masking. Fix a local formula and seed. In a binary linear sharing scheme let $`L\le\mathbb F_2^q`$ be the support of all clear shares of a fair secret, and let $`\ell:L\to\mathbb F_2`$ be its nonzero plaintext form. At pad $a$, specified ciphertexts are $a+L$ and their labels are $\ell(c-a)$. The witness recovery circuit for the fixed header uses an affine extension of this form. [Hirahara, Lemma 4.5, Lemma 8.3 and Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/).

Suppose one public map $\tau$, independent of $a$, preserves the translated specified domains with fixed sign $s$ for **every** pad $`a\in\mathbb F_2^q`$. Exactly the following condition is necessary and sufficient:

```math
\tau(c)-c\in L\quad\hbox{and}\quad\ell(\tau(c)-c)=s\qquad\text{for all }c.
```

Necessity follows by choosing $a=c$, for which the clear share is zero. Sufficiency follows by linearity at every translated specified row. Consequently any affine extension satisfies $`C_a(\tau(c))\oplus s=C_a(c)`$ on the *entire* ambient space. More strongly, a transformation fixing any $c$ must have $s=0$. Thus such a pad-independent same-header action cannot supply an odd stabilizer for any hole. A key-dependent action, cross-header action, or different sharing construction would require a separate argument.

In every active affine fiber the given affine decoder returns 1 on exactly half the ambient words and on exactly half the specified words. It therefore has exactly $(2^q-|L|)/2$ positive holes. This count explains the cost of listing its corrections when $L$ has large codimension. It does not prove a lower bound on a different circuit for the completed table.

There is a further constraint on eliminating all holes by replacing the sharing scheme. Consider any perfect secret sharing of an unbiased bit whose combined share support is the full Cartesian product of its local alphabets. The Boolean secret is determined by the shares of every authorized set. On a full product, if a function depends only on coordinates in $S$ and only on coordinates in $T$, it depends only on $S\cap T$. Splice the $S$ coordinates of one assignment and the $T$ coordinates of another agreeing on the intersection. Applying this successively to the authorized sets shows that their intersection determines the nonconstant secret. Perfect privacy forces that intersection to be authorized. The access structure therefore consists of exactly the supersets of one fixed authorized set. A formula with incomparable minimal authorized sets cannot have such a full-support perfect scheme.

<a id="writers-fillercollision"></a>

### 3.23  What a scalar cutoff can recover from a filled partial table

Let $N=2^n$ and let $`C_*(p)`$ be the smallest number of unrestricted full-binary-basis gates for a completion of an $`n`$-input partial table. This note treats two classes of deterministic compilers. In each class the gate cutoff may use the source cutoff and both label counts as well as the hole count.


<a id="writers-fillercollision--one-address-dependent-default"></a>

#### One address-dependent default

Fix *any* total Boolean default $d(x)$ at this arity. The writer uses the specified values of $p$ and puts $d(x)$ at every hole. For every sufficiently large $n$, two partial tables have exactly the same written Boolean table, exactly the same three symbol counts, and optima

```math
C_*(p_{\rm Y})=0,\qquad C_*(p_{\rm N})=\Omega(N/n).
```

Thus even allowing the scalar cutoff to depend arbitrarily on the **entire written table** and the symbol counts cannot distinguish the pair. The default may be computationally unbounded. It can be chosen as any function of the arity, the common source cutoff and the predetermined histogram $(N/16,N/16,7N/8)$.

**Proof.** Some $`b\in\{0,1\}`$ has color class $D=d^{-1}(b)$ of size $M\ge N/2$. Among the first two input coordinates there is one for which both sides contain at least $M/4$ members of $D$. Otherwise the intersection of the two majority sides would contain more than $M/2\ge N/4$ members, exceeding the capacity of that fixed two-coordinate cell. Choose sets $U,V$ of size $k=N/8$ on those two opposite sides. This is an even integer for $n\ge4$.

Choose a balanced subset $A\subseteq U$ of size $k/2$. Both partial tables prescribe $1-b$ on $A$. The YES table prescribes $b$ on any $k/2$ members of $V$. The NO table prescribes $b$ on $U\setminus A$. Every remaining row is a hole. The literal that is $1-b$ on $U$ and $b$ on $V$ completes the YES instance. Filling either instance with $d$ produces $d$ with exactly the positions of $A$ flipped. Both positions and labels of the remaining specified entries disappear from this total table.

On $U$ the NO instance gives a full balanced assignment. The $\binom{k}{k/2}\ge 2^k/(k+1)$ choices produce distinct restrictions to $U$. All $`n`$-input circuits of size at most $g$ realize at most $`(2(n+g)+2)[16(n+g)^2]^g`$ restrictions, even with free input and output negations. For $g=\lfloor N/(64n)\rfloor$ and large $n$ this is less than $2^k/(k+1)$. Choose an omitted assignment. Every completion of its NO instance costs more than $g$. The argument needs a common default for the pair. A compiler that chooses the default from the full input may distinguish their specified domains.

For the all-zero default there is also an explicit witness at every $n\ge2$ with a gap of $n-1$ gates. Both tables specify one at $0^n$. The NO table specifies zero at the $n$ unit vectors, forcing all $n$ variables to be essential, and the size-$`(n-1)`$ conjunction of their negations completes it. The YES table instead specifies those $n$ zeros at distinct addresses having first bit one. A negated literal completes it. Both fill to the single positive minterm.


<a id="writers-fillercollision--any-cheap-row-code-with-three-public-codewords"></a>

#### Any cheap row code with three public codewords

A second writer selects fixed words $`c_0,c_1,c_*`$ on $r$ tag bits and prints $`E(p)(x,z)=c_{p(x)}(z)`$. It may choose any number of tag bits. Suppose one public circuit with $D$ gates computes a row's coded bit from the tag, a specifiedness flag and a Boolean label, with the label ignored on holes. Set $T=\lfloor N/(32n)\rfloor$ and suppose $D\le\lfloor T/2\rfloor$.

For $n\ge16$ there are partials of matching histogram $(N/16,N/16,7N/8)$ with $`C_*(p_{\rm Y})=0`$ and $`C_*(p_{\rm N})\gt \lfloor T/4\rfloor`$. If the three codewords are not all equal one can arrange

```math
C(E(p_{\rm Y}))\gt T,\qquad C(E(p_{\rm N}))\le T.
```

This reverses the required ordering for ordinary MCSP for every common scalar cutoff. It covers a fixed ternary row encoding with cheap public codeword selection even when it is injective. Every ordered fixed-tag weight statistic agrees because the coded pattern at any list of tags depends only on the symbol, and the three symbol populations coincide. If all codewords coincide, every written table is independent of the input and the same two source optima still preclude a common cutoff.

**Large output on some YES.** Choose $b$ and tag $z$ with $`c_b(z)\ne c_*(z)`$. Fix a half of the address cube and specify exactly $N/16$ occurrences of $b$ at any subset of that half. Specify $N/16$ occurrences of $1-b$ at predetermined positions of the other half. A signed coordinate always completes the table. At the fixed tag, the $\binom{N/2}{N/16}\ge 8^{N/16}$ choices give distinct Boolean functions. Fewer than $2^{3N/16}$ functions on $n$ inputs have at most $T$ gates. Indeed the logarithm of the circuit-count bound is at most $(2n+4)T+n+2\lt 3N/16$ for $n\ge16$. One tag restriction therefore costs more than $T$, and so does the full output.

**Small output on some NO.** In the codimension-three subcube $`x_1=x_2=x_3=0`$, specify one balanced function $h$ of its remaining $m=n-3$ bits, leaving every other position unspecified. Then $`C_*(p_{\rm N})=C(h)`$ by restriction and addition of ignored coordinates. Put $s=\lfloor T/4\rfloor$. There is a balanced $h$ with $s\lt C(h)\le s+2m$. To see this, there are at least $2^{N/8}/(N/8+1)$ balanced functions on $m$ bits, exceeding the number of size-$`s`$ circuits. Start from a balanced coordinate and connect it to any balanced function of cost $`\gt s`$ by swaps of one zero and one one. Each swap changes circuit size by at most $2m$, since one changed row costs a size-$`(m-1)`$ minterm and one XOR, and the change is reversible. The first crossing gives $h$.

The specifiedness flag takes two AND gates with signed inputs. Supply this flag, $h$ and $z$ to the public codeword circuit. This costs at most $D+s+2m+2\le T$ for $n\ge16$, as $2m+2\le T/4$. The full specified subcube is balanced, giving the required identical histogram.

The first argument uses equality of the two total words. The second uses a strict inversion of their gate costs under a common weight-based threshold. Neither establishes a lower bound for unrestricted deterministic partial-to-total reductions. A compiler may use the source-specific organization of the partial labels or a cutoff with additional information. The proof of NP-hardness for partial MCSP uses randomized polynomial-time reductions. [Hirahara's partial-MCSP theorem](https://eccc.weizmann.ac.il/report/2022/119/)

<a id="writers-selectorweights"></a>

### 3.24  A selector swap preserves total circuit size and separates partial optima

Let $C(f)$ denote ordinary full-binary-basis circuit size with free constants and negations. Let $`C_*(p)`$ be the minimum $C(f)$ over total functions agreeing with every specified row of an explicit ternary table $p$. A natural single query stores all publicly chosen constant fills of the holes behind a selector. Fix any nonconstant Boolean function $\gamma$ on $r$ bits. The proposed total table is

```math
E_\gamma(p)(y,z)=
\begin{cases}
p(y), & p(y)\in\{0,1\},\cr
\gamma(z), & p(y)=* .
\end{cases}
```

The choice $\gamma(z)=z$ on one bit stores both constant completions and lets the reader recover the entire partial table. Even with that full information in the output, no gate cutoff based on the weight statistics below can capture the optimum of the partial table.


<a id="writers-selectorweights--theorem"></a>

#### Theorem

For every $m\ge1$, $t\ge0$, nonconstant $\gamma$, and Boolean function $h$ on $m$ bits, there are two partial tables $P,Q$ on $n=m+t+1+r$ bits with the following properties.

1. $`E_\gamma(P)`$ and $`E_\gamma(Q)`$ are related by a permutation of their $n+r$ input wires. In particular their minimum circuit sizes are identical.
2. $`C_*(P)\le t+C(\gamma)+1`$, while $`C_*(Q)=C((w,v)\mapsto h(w)\land\gamma(v))`$. In particular $`C_*(Q)\ge C(h)`$. For $\gamma(v)=v$ and nonconstant $h$, the exact latter optimum is $C(h)+1$.
3. On every coordinate subcube obtained by fixing at most $t$ source bits, $P$ and $Q$ have identical counts of $`0,1,*`$. More strongly, arbitrary payload and data-selector bits may be fixed in addition, provided at least one of the $t+1$ specified mask coordinates stays free. Therefore all fixed-tag completion weights and joint tag-pattern counts agree on each such subcube.

Consequently one scalar cutoff computed from these histograms, the source size bound, the parameters, and any input-permutation-invariant statistics of the packed table gives the same answer to the two inputs. The gap can grow as $\Omega(2^m/m)$ by choosing a hard $h$ by counting. For fixed $r,t$ this is $\Omega(2^n/n)$ against a constant YES bound. Choosing $h$ to be parity gives a fully explicit family with $`C_*(Q)=m`$ for the one-bit selector. This statement concerns a fixed selector with public, address-independent hole behavior. Hirahara's NP-hard source uses randomized reductions and imposes additional structure on its partial tables. [Hirahara, Section 8](https://eccc.weizmann.ac.il/report/2022/119/download/#page=26) · [Repository partial-table model](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/PartialMultioutput.lean)

At any of the allowed faces, if there are $o$ fixed ones and $j$ holes, the Hamming-weight generating polynomial for **all** completions of the restricted table is $X^o(1+X)^j$. The two instances therefore have identical complete weight distributions on every such face individually. Any common source cutoff between the two partial optima exhibits the failure, including a growing cutoff when $h$ has growing complexity.


<a id="writers-selectorweights--construction-and-proof"></a>

#### Construction and proof

Write a source address as $(w,x,v)$, where $w$ has $m$ bits, $x$ has $t+1$ mask bits, and $v$ has $r$ bits. Let $A$ be the parity of $x$ and put $B=A\oplus h(w)$. Introduce two $`r`$-bit blocks $u,v$. Depending on $A,B$, define a Boolean table $G$ by

| $A$ | $B$ | $G(w,x,u,v)$ |
|---|---|---|
| 0 | 0 | $0$ |
| 0 | 1 | $\gamma(u)$ |
| 1 | 0 | $\gamma(v)$ |
| 1 | 1 | $\gamma(u)\land\gamma(v)$ |

For fixed $w,x,v$, the function of $u$ is exactly one of $0,1,\gamma(u)$. Record the corresponding symbol $`0,1,*`$ as $P(w,x,v)$. Use the same convention with $v$ as the varying block to define $Q(w,x,u)$. Nonconstancy of $\gamma$ makes the three cases distinct. Then

```math
E_\gamma(P)(w,x,v,z)=G(w,x,z,v),\qquad
E_\gamma(Q)(w,x,v,z)=G(w,x,v,z).
```

Swapping the last two blocks costs zero gates in both directions. The construction can be written deterministically in time polynomial in the input and output table lengths when $h,\gamma$ are given by their tables.

When $A=0$, every specified value in $P$ is zero. When $A=1$, the specified values all agree with $\gamma(v)$. Thus $A\land\gamma(v)$ completes $P$. For $Q$, the restriction $x=0^{t+1}$ is fully specified and equals $h(w)\land\gamma(v)$. The same function independent of $x$ completes all of $Q$. Indeed, for $A=1,h(w)=1$ the entire row-function is a hole. For $A=1,h(w)=0$ its only specified entries have $\gamma(v)=0$ and label zero. Restricting constants into circuit gates costs zero, proving exact equality for $Q$.

For a single selector bit $v$, $h\land v$ costs exactly $C(h)+1$ for nonconstant $h$. One AND gate gives the upper bound. In an optimal circuit take a live gate directly reading $v$. The output depends on both $`h`$'s payload and $v$, so such a gate exists. Setting $v=1$ makes this gate constant or unary. Its consumers can absorb it into their two-input truth tables, and an output sign is free. At least one gate disappears, giving $C(h)\le C(h\land v)-1$. Parity on $m$ bits costs $m-1$ by its XOR chain and the fact that a connected fan-in-two circuit with $g$ gates reads at most $g+1$ distinct inputs.

For the histogram claim, fix $w,v$. If $h(w)=0$, then $A=B$, and interchanging the two special blocks leaves the truth rule symmetric. The symbols in $P$ and $Q$ coincide at that row. If $h(w)=1$, the rule is either $\gamma(u)$ or $\gamma(v)$, and flipping any one mask bit exchanges the two symbols $`*`$ and $\gamma(v)$ in $P$ and $Q$. On any face leaving that mask bit free, the flip bijects its rows. This equality actually holds separately at each fixed $w,v$. Every fixed-tag pattern is a deterministic function of the ternary symbol itself, giving the final claim.

There are $2^{2^m}$ payload functions. The number computable with $g$ gates is at most $`(2(m+g)+2)[16(m+g)^2]^g`$, counting gates in topological order and padding unused gates. Taking $g=\lfloor 2^m/(8m)\rfloor$ leaves fewer circuits than functions for large $m$. The resulting near-Shannon example is existential. The parity example and the finite witness below require no hard-table search. [Repository's circuit-counting formalization](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/CircuitCounting.lean)


<a id="writers-selectorweights--a-small-exact-witness"></a>

#### A small exact witness

Take $m=3$, $t=0$, $\gamma(v)=v$, and three-bit majority for $h$. The tables $P,Q$ each have 32 rows, and the packed tables have 64. Their partial optima are exactly one and five. Majority costs four gates by $(a\land b)\lor(c\land(a\lor b))$ and exhaustive exclusion through three gates in the accompanying checker. For $P$, one gate suffices. A fixed $w$ of majority one at $x=1$ forces dependence on $v$ with positive polarity, while a fixed $w$ of majority zero at $x=0$ gives zero even when $v=1$. Hence no constant or signed literal completes $P$.

Run `python check_completion.py` in this directory to check the example, the wire permutation, and the weight identities. The script also checks the other fixed-filler construction.

<a id="writers-localcnf"></a>

### 3.25  A gap 3-CNF with small circuits for context-dependent local witnesses

Put $\alpha=1/160000$. For every $n\ge9$ there is a 3-CNF on $n$ variables with $32n$ distinct clauses such that every global assignment falsifies more than $1/16$ of them, while every collection touching at most $\lfloor\alpha n\rfloor$ distinct underlying parity equations is simultaneously satisfiable. In particular every batch of at most $\lfloor\alpha n\rfloor$ clauses is satisfiable. For sufficiently large $n$ one can additionally choose the formula so that a uniformly sampled batch of up to $\lfloor n/16\rfloor$ parity equations is simultaneously satisfiable with probability at least $1-486/n^2$.

Given the *actual descriptors* of a batch of $k$ clauses and a variable address $i$, one uniform full-binary-basis circuit returns the $`i`$th bit of a single assignment satisfying the batch whenever its associated parity system is consistent. For $k\ge1$ and $`\ell=\lceil\log_2 n\rceil`$, a gate bound is

```math
128k^3+128k^2(\ell+1).
```

These results refute local soundness based solely on checking satisfaction within the disclosed batch at a gate budget admitting this circuit. The local assignment may depend on the batch.


<a id="writers-localcnf--the-formula-and-its-global-gap"></a>

#### The formula and its global gap

Choose $m=8n$ distinct unordered triples of distinct variables uniformly without replacement, in random order, and choose their right-hand sides independently and uniformly in $`\mathbb F_2`$. The construction is defined for $n\ge9$, since $\binom n3\ge8n$. For each equation $`x_i+x_j+x_k=b`$, add a 3-clause forbidding each of the four assignments of parity $1-b$ on that triple. A violated equation contributes exactly one false clause and a satisfied equation contributes zero. Distinct triples, and distinct forbidden assignments within a triple, give distinct clauses.

Conditioned on the triples, the number $Z$ of parity violations by a fixed global assignment is binomial with parameters $(8n,1/2)$. Since $`\mathbb E[3^{-Z}]=(2/3)^{8n}`$,

```math
\Pr[Z\le 2n]\le 3^{2n}(2/3)^{8n}=(256/729)^n .
```

A union bound over the $2^n$ assignments gives failure probability at most $(512/729)^n$. Outside this event, each assignment violates at least $2n+1$ of the $32n$ clauses.


<a id="writers-localcnf--all-small-row-sets-and-typical-larger-batches"></a>

#### All small row sets and typical larger batches

A nonzero linear relation over $`\mathbb F_2`$ is a nonempty selection of rows summing to zero. Every occupied variable then occurs at least twice. If the selection contains $t$ rows, there are $3t$ occurrences, so $t$ is even and at most $u=3t/2$ variables are occupied. A relation of size two is excluded by distinct triples. Thus any relation has $t\ge4$.

Suppose $t$ is even and $4\le t\le\lfloor\alpha n\rfloor$, so $u\le n$. For a fixed $`t`$-set of row positions, the probability all its triples lie in a fixed $`u`$-set of variables is at most $(\binom u3/\binom n3)^t\le(u/n)^{3t}$ by sampling without replacement. Pad any smaller union to a $`u`$-set. The probability of a relation of size $t$ is therefore at most

```math
\binom{8n}{t}\binom n{3t/2}(3t/(2n))^{3t}
\le \left[8e^{5/2}(3/2)^{3/2}\sqrt{t/n}\right]^t
\le a_t:=\left[180\sqrt{t/n}\right]^t .
```

For consecutive integer indices with $t+1\le\alpha n$, the ratio $`a_{t+1}/a_t`$ is at most $180\sqrt{e(t+1)/n}\lt 3/4$. Summing even terms by the entire geometric majorant gives failure probability at most $`4a_4=4\cdot360^4/n^2`$. If $\lfloor\alpha n\rfloor\lt 4$, row independence is automatic. Otherwise $n\ge640000$ and this bound is less than $1/6$. The gap failure is less than $1/2$ already for $n\ge2$. Hence both properties hold for some formula at every stated $n$, and their joint probability tends to one. Independent rows give a surjective linear map onto their right-hand sides, so every selected subsystem admits a solution. Multiple clauses from one row can be satisfied together by satisfying that one equation.

For the larger random batch, let $`k_0=\lfloor n/16\rfloor`$. Draw a uniformly random $`k_0`$-subset of the $8n$ parity rows. Marginally it is a uniform $`k_0`$-subset of all triples. The same union bound replaces $\binom{8n}t$ by $`\binom{k_0}t`$ and the coefficient $180$ by $180/128$. Now the term ratio is at most $(180/128)\sqrt{e/16}\lt 3/5$ throughout the entire batch. The probability of any dependence is at most $(5/2)(2\cdot180/128)^4/n^2\lt 243/n^2$. This probability averages over formula and batch. By Markov's inequality, at least half the formulas have conditional batch failure at most $486/n^2$. For sufficiently large $n$ the gap and universal small-set properties have joint probability greater than one half, so a single fixed formula enjoys all three conclusions. Coupling by taking a random prefix gives the same bound for every smaller batch size. For a uniform sample of signed CNF clauses, the touched row set is uniform conditional on its cardinality because every parity block has four distinct clauses. The bound therefore also holds for up to $`k_0`$ uniformly sampled clauses, with or without replacement.

Expansion and local consistency of random CSPs have a substantial proof-complexity history. Schoenebeck proves a stronger relaxation lower bound for random XOR-type CSPs, and Ben-Sasson and Wigderson use small-set expansion of clause hypergraphs. The constants and descriptor-level circuit above follow from the elementary arguments here. [Schoenebeck, FOCS 2008](https://schoeneb.people.si.umich.edu/papers/LasserreNew.pdf) · [Ben-Sasson and Wigderson, Section 6.3](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf)


<a id="writers-localcnf--an-addressed-circuit-given-the-clauses"></a>

#### An addressed circuit given the clauses

Each signed clause specifies three variable IDs and the unique three local bits $`d_1,d_2,d_3`$ falsifying it. Under the stated construction its parent parity equation has right-hand side $`1\oplus d_1\oplus d_2\oplus d_3`$. This takes two XORs and an output sign. Direct parity descriptors may supply the right-hand side as an input. Padding to $k$ slots uses an activity bit per row and puts zero in the augmented row for an inactive slot.

Sort the $3k$ variable-ID occurrences. Use a column for the first occurrence of each name and leave later copies as zero columns. Form a $k$ by $(3k+1)$ binary augmented matrix by equality comparisons between each active row's three IDs and the sorted slots. A column's coefficient is their parity, gated by its first-occurrence and activity bits. All variables outside the list will take value zero.

Scan the $3k$ columns in order. At each column select the first unused row with a one in that column, if one exists. Broadcast its augmented row using one-hot selection and clear the column in every other row by adding that pivot wherever needed. Mark the selected row used and record its index in one-hot form. A missing pivot broadcasts zero. This leaves previous pivot columns intact. At the end each pivot column is a unit column. Set its variable to the right-hand side on its pivot row and set nonpivot variables to zero. Consistency ensures the remaining zero rows have right-hand side zero. Comparing the addressed $i$ against the sorted names returns the desired bit. Sorting gives the same assignment after reordering or repeating descriptors of the same equations.

For a gate count, a fixed adjacent compare-and-swap network uses at most $(3k)(3k-1)/2$ comparators. Comparison and exchange of two $`\ell`$-bit words takes at most $12\ell$ binary gates, including all bit multiplexers. Constructing the coefficient matrix needs at most $9k^2$ word-equality tests and a constant number of gates per cell for parity, activity and duplicate removal. Adjacent duplicate tests and the final address tests together use at most $12k\ell$ gates. In each of the $3k$ elimination stages, broadcasting the pivot and updating all rows costs at most $4k(3k+1)$ gates. First-eligible selection and row flags need at most $6k$ more. The final pivot-row reads use at most $6k^2$ gates. These counts fit the displayed bound, including matrix setup and the final OR. The loops generate a fixed Boolean circuit for each $(k,\ell)$ in time polynomial in its size. An empty batch uses the constant-zero answer.


<a id="writers-localcnf--which-soundness-tests-fail"></a>

#### Which soundness tests fail

A verifier may sample the submitted descriptors from anywhere in the global formula. When the entire batch is available to the answering circuit, repeated addressed queries with that batch return bits of a common local assignment. Every test of the disclosed clauses passes on every batch in the universal regime. For the uniform larger batches above, the same program passes with probability at least $1-486/n^2$. Its size is polylogarithmic in $n$ when $k$ is polylogarithmic. A linear batch generally gives a larger gate bound. A proposed circuit-size soundness theorem must include this cost in its own cutoff.

If the circuit instead receives only a short query index, recovering all descriptors costs additional gates. A shared multioutput descriptor generator of size $L$ gives total cost at most $L+128k^3+128k^2(\ell+1)$. A polynomial-time writer with access to all of the input formula need not have a generator of the requested circuit size. On the other hand, returning simultaneously the $n$ bits of a local assignment permits the elimination work to be shared and adds $O(nk\ell)$ gates for address comparisons and output selection. A single addressed output and this entire vector have different costs.

A test comparing answers to the same variable under different batches can detect disagreements. A committed global assignment fails at least $2n+1$ clauses. Receiving the complete descriptors also differs from online answering before later clauses are disclosed. The random-batch result gives an average over a specified uniform sampling law, while an adversary choosing a larger batch may deliberately include a contradictory subsystem. Accordingly this family tests the local-satisfaction claim on UNSAT inputs. Recognizing the displayed XOR encoding and testing its consistency by ordinary Gaussian elimination is possible in polynomial time.


<a id="writers-localcnf--reproducible-12-variable-instance"></a>

#### Reproducible 12-variable instance

`fixture12.cnf` is a 384-clause DIMACS formula generated by the fixed SHA-256 ordering in `check_local_cnf.py`. All 4,096 assignments were tested independently against both 96 parity equations and all 384 signed clauses. The minimum number of violated clauses is **31**, attained twice. The least minimizing assignment as a little-endian variable bit mask is 2085. All **147,537** distinct parity-row subsets of sizes zero through three are linearly independent and have jointly satisfying witnesses. Four equations, with variables numbered from zero, give the first possible size of a dependence:

| Row index | Variable triple | Right-hand side |
|---|---|---|
| 12 | $(2,5,10)$ | 0 |
| 13 | $(1,3,8)$ | 1 |
| 14 | $(1,5,8)$ | 0 |
| 17 | $(2,3,10)$ | 0 |

Their sum is $0=1$. Taking all sixteen CNF clauses from these four blocks is consequently inconsistent. Merely taking one clause from each need not be inconsistent, although reconstructing and enforcing all four parent equations will report a contradiction. The finite fixture separately demonstrates nonvacuous rank independence up to three rows. At $n=12$ the general formula $\lfloor\alpha n\rfloor$ is zero.

Run `python check_local_cnf.py` from this directory. It verifies the shipped DIMACS file against its deterministic definition, the global optimum, every row subset through size three, and 1,074 signed-descriptor batches including repeat and reorder checks. As a concrete cross-batch difference, the implemented canonical solver answers zero at DIMACS variable 1 for the batch consisting only of $(1,4,-9)$, and one for the batch consisting only of $(1,8,10)$. Each response belongs to a locally satisfying assignment.

<a id="writers-localpolynomialwitnesses"></a>

### 3.26  Expander-walk tests can require many witnesses that are cheap to select

Let `h=2m`, `q=2^h`, and `D=q/2`. A witness supplies the coefficients of a polynomial `w∈GF(q)[X]` of degree strictly less than `D`. A query at `a` accepts when `w(a)=a^D`. For `m≥2`, there is an explicit family of **`q⁴` rows** of `k=1+h` queries such that any list containing an accepting witness for each row must contain **more than `2q^(1/16)` different polynomials**. Nevertheless one circuit of size `O(k²h³)` selects an accepting coefficient vector from the row label. This is a separation between the number of different values of a selector and its scalar-gate cost.


<a id="writers-localpolynomialwitnesses--fixed-witnesses-and-the-walk"></a>

#### Fixed witnesses and the walk

For fixed `w`, the nonzero monic polynomial `X^D−w` has at most `D` distinct roots, so the agreement set has density at most one half. This is exact as a family of tests: for **every** half-set `B⊆GF(q)`, the polynomial `w_B=X^D−∏_{a∈B}(X−a)` has degree below `D` and agrees precisely on `B`. Every smaller possible agreement set is contained in a half-set of this form. Hence the maximum number of rows passed by one polynomial can be found by optimizing over half-sets.

Identify field elements with vertices `(x,y)∈(Z/(2^m))²` by concatenating their two binary indices and using a fixed binary polynomial basis for the field. On the vertices use these four maps and their four inverses:

```text
(x+2y,y),   (x+2y+1,y),   (x,y+2x),   (x,y+2x+1).
```

Coordinate arithmetic in the walk is modulo `2^m`. Keep parallel edges and loops with their labels. This undirected eight-regular graph has normalized second eigenvalue at most `λ=5√2/8`. The original spectral construction is due to Gabber–Galil and Jimbo–Maruoka. Karayel's formalization states the numerical bound in `mgg-numerical-radius`. [Jimbo and Maruoka's original expander construction](https://doi.org/10.1145/22145.22155) · [Formal proof of the MGG bound](https://isa-afp.org/thys/Expander_Graphs/Expander_Graphs_MGG.html) · [The four maps and the spectral theorem, §8.1](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf)

Take a uniform start and `k−1` uniform direction labels. For a vertex subset `B` of density `β`, the probability of staying in `B` throughout is at most

```text
β (β+(1−β)λ)^(k−1).
```

To see this, let `P` be the normalized adjacency matrix and `P_B=1_B P 1_B` its restriction by the diagonal mask. In the uniform inner product, for any vector `v` supported on `B`, decompose it into its mean and mean-zero part. The squared norm of its mean part is at most `β‖v‖²` by Cauchy–Schwarz. The Rayleigh quotient of `P_B` is therefore at most `β+(1−β)λ`. The symmetric nonnegative matrix has operator norm at most the same value, since `|vᵀP_Bv|≤|v|ᵀP_B|v|`. The walk probability is `⟨1_B,P_B^(k−1)1_B⟩`, which proves the inequality.

With `β≤1/2`, a single polynomial covers at most the fraction `½α^(k−1)`, where `α=(8+5√2)/16≤17/18`. Covering every labeled row therefore needs at least `2α^{−(k−1)}` distinct polynomials. For `k=1+h≤D`, there are exactly `q·8^h=q⁴` labels. The lower bound exceeds `2q^(1/16)` because `(18/17)^16>2`. More generally, `k=1+c h` for any fixed positive integer `c` works at every sufficiently large length, gives `q^(1+3c)` rows, and raises the exponent in the witness lower bound by a factor of `c`.


<a id="writers-localpolynomialwitnesses--an-accepting-coefficient-vector-on-every-row"></a>

#### An accepting coefficient vector on every row

Given its query tuple `(a₁,…,a_k)`, form the monic polynomial `Q(X)=∏ⱼ(X−aⱼ)` and return

```text
R(X) = X^D mod Q(X).
```

Then `deg R<k≤D`. Each `aⱼ` annihilates `Q`, so `R(aⱼ)=aⱼ^D`. This remains true when a vertex occurs multiple times. The field division algorithm only uses the known leading coefficient one.

On the `h+3(k−1)` input bits specifying the walk, its vertices take `O(kh)` binary gates to compute by modular additions and shifts. The product of the linear factors takes `O(k²)` field operations. Starting with `X mod Q`, perform `h−1` polynomial squarings with reduction modulo `Q`, which gives `X^(2^(h−1)) mod Q`. Each squaring-and-reduction costs `O(k²)` field operations. Binary field multiplication and reduction by a fixed degree-`h` irreducible polynomial take `O(h²)` Boolean gates by schoolbook arithmetic. Thus the first `k` coefficient words have a multi-output ordinary circuit of size `O(k²h³)`. The other `D−k` words share the zero output. A scalar random-access circuit taking a coefficient and bit index can select the requested bit or zero with polynomially many additional gates in `k,h`. Writing out the entire coefficient vector uses `D h` positions. An irreducible polynomial for the field representation can be constructed uniformly in polynomial time in `h` at fixed characteristic two. [Shoup's deterministic field construction](https://www.shoup.net/papers/detirred.pdf)

The list-size lower bound is also within an exponential-in-`k` upper bound. For `k≤q/4`, a uniformly random half-set contains any fixed row's distinct vertices with probability at least `3^{−k}`: each required inclusion has conditional probability `(q/2−j)/(q−j)≥1/3`. Some list of at most `⌈3^k(ln(q·8^(k−1))+1)⌉` such half-sets covers all rows by the union bound. Each set has the explicit polynomial witness `w_B` above.


<a id="writers-localpolynomialwitnesses--finite-replay"></a>

#### Finite replay

Run `python check_local_rs.py`. The checker uses carryless binary-field arithmetic and enumerates all labeled walks and all half-sets at both test sizes. It checks each half-set's exact global agreement polynomial and each row's local remainder. At `q=4` it also enumerates all 16 legal polynomials independently.

| Field size | Queries | Labeled rows | Rows with repeated vertices | Exact maximum rows for one witness | Different local remainder vectors |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 32 | 16 | 12 | 8 |
| 16 | 5 | 65,536 | 55,808 | 11,650 | 1,709 |

All rows accepted their chosen remainder. The `q=16` fixed-witness maximum is exhaustive over the 12,870 half-sets, which gives a lower bound of six witnesses to cover these rows. The witness-count proof for unbounded `q` uses the spectral theorem. A verifier that requires one polynomial to be fixed before the row is sampled continues to have soundness at most one half for one query, and less for the full walk. The efficient local selector applies when its polynomial may depend on the row.

<a id="writers-ilangocompletion"></a>

### 3.27  Recovering the hidden permutation from a completed Ilango table

Let $r=2n$. Ilango's deterministic construction for Bipartite Permutation Independent Set (BPIS) prints a partial table on $3r$ bits. The possible optimum YES tables are

```math
F_\pi(x,y,z)=\bigvee_{i=1}^r z_i\bigl(y_i\lor x_{\pi(i)}\bigr),
\qquad x,y,z\in\{0,1\}^r.
```

The following two conclusions use this exact family. First, the permutation characterization at $3r-1$ gates extends from the paper's De Morgan basis to the full binary basis $`B_2`$. Second, a minimum-weight perfect matching recovers $\pi$ from its full $`8^r`$-row table with fewer than $4\cdot5^{r-2}$ arbitrary erroneous rows. This is the optimal unique decoding radius for the family. The companion list decoder still recovers every candidate within $(1-\delta)5^r$ errors in deterministic time polynomial in the printed table length when $`\delta\gt 0`$ is fixed or inverse-polynomial in $r$. [Ilango, Section 4, including the gate basis, BPIS definition, source tables and structural lemma](https://eccc.weizmann.ac.il/report/2020/183/download/) · [Carmosino, Dang and Jackman, Section 2, reconstruction of the source reduction](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.23/LIPIcs.STACS.2026.23.html)


<a id="writers-ilangocompletion--the-anchor-restrictions-in-the-full-binary-basis"></a>

#### The anchor restrictions in the full binary basis

The partial table specifies four complete restrictions:

| Restriction | Required output |
|---|---|
| $x=0^r$ | $`\bigvee_i(y_i\land z_i)`$ |
| $x=1^r$ | $`\bigvee_i z_i`$ |
| $z=1^r$ | $`\bigvee_i(x_i\lor y_i)`$ |
| $z=0^r$ | $0$ |

These force every one of the $3r$ inputs to be essential for any completion. In a connected output cone with $g$ fan-in-two gates and $3r$ input vertices, there are at least $g+3r-1$ edges and at most $2g$ input slots. If $g\le3r-1$, equality holds throughout. Consequently the live circuit is a binary read-once tree with one leaf per input, no repeated operand, and no gate fan-out above one. Every gate is essential in both children, since a degenerate gate would erase some entire set of essential leaves. The six degenerate binary operators are thereby excluded.

A genuinely binary operator over $`B_2`$ is either XOR/XNOR or an AND with possible input and output complements. Every AND-type operator has a fixed direction of monotonicity in each operand. In any essential read-once subtree, assignments to sibling subtrees can be chosen independently to transmit one chosen subtree output to the root, possibly complemented. In particular, a monotone read-once function cannot contain a live XOR/XNOR gate with two nonconstant children. To see this, choose an essential leaf of one child and two inputs differing only at that leaf so its output changes. Vary the other child between zero and one, holding the path above the gate sensitive. This forces changes in both directions for that same leaf.

Suppose an XOR-type gate occurs in our tree. In the monotone restriction $z=1^r$, all $x,y$ variables remain essential at the root. A child containing any such variable stays nonconstant. If both children contained $x$ or $y$, the preceding argument would contradict monotonicity, so one child has only $z$ leaves. Likewise at $x=0^r$, monotonicity and essentiality of all $y,z$ imply one child has only $x$ leaves. Thus every XOR-type gate has one pure $x$ child and one pure $z$ child. No two XOR-type gates can lie on the same root-to-leaf path, since the upper XOR's children are pure and the lower XOR would contain both sorts of leaf.

Write $U$ for the function of the pure $x$ child of one such XOR. At $z=1^r$, fix all $x,y$ outside that child to zero. The required output is the OR of exactly the variables of $U$. The surrounding circuit now gives a unary function of $U$. It must be nonconstant, so $U$ is this OR up to complementation. In particular $U(0)\ne U(1)$. Take any $`z_i`$ in the pure $z$ child. Every gate on its path except the single XOR is AND-type and hence has a fixed monotonicity direction along that path. Changing the restriction from $x=0^r$ to $x=1^r$ flips the sign contributed by the XOR, reversing the monotonicity direction in $`z_i`$. The two prescribed restrictions both depend essentially and positively on $`z_i`$. This contradiction excludes every XOR-type gate.

Each remaining binary gate can be represented by one AND/OR gate and free negations. Ilango's read-once structural lemma now applies to these same four restrictions. The function is precisely $`F_\pi`$ for some permutation. The two prescribed half-OR slices force $\pi$ to preserve the two $`n`$-element halves. For each forbidden BPIS edge joining $(j,k)$ in the first half and $(j',k')$ in the second, the source tests the row with $y=0$, $z$ having ones at $j,n+j'$, and $x$ having zeros at $k,n+k'$ and ones elsewhere. Its required value one excludes exactly the conflicting joint placement among half-preserving permutations. Conversely a satisfying $\pi$ gives its circuit with $r$ ORs, $r$ ANDs and $r-1$ final ORs. This proves the original partial-table equivalence with unrestricted $`B_2`$ at exactly $3r-1=6n-1$ gates. [Ilango, proof of Theorem 11 and Lemma 12 in the ECCC version](https://eccc.weizmann.ac.il/report/2020/183/download/#page=21)


<a id="writers-ilangocompletion--exact-distance-and-fast-unique-decoding"></a>

#### Exact distance and fast unique decoding

Write $`Z_\pi=F_\pi^{-1}(0)`$. On each coordinate $i$ there are five allowed triples $`(z_i,y_i,x_{\pi(i)})`$: all four choices when $`z_i=0`$, and only $(1,0,0)$ when $`z_i=1`$. Thus $`|Z_\pi|=5^r`$, and uniformly sampling $`Z_\pi`$ gives $r$ independent uniform five-state blocks.

For a received total table $T$ form the nonnegative cost matrix

```math
a_{ij}=\#\{(x,y,z): T(x,y,z)=0,\ z_i=1,\ x_j=1\}.
```

Return a minimum-weight perfect matching. If $`T=F_\pi`$, the cost of each true edge $(i,\pi(i))$ is zero. For $j\ne\pi(i)$ the two conditions occur independently on $`Z_\pi`$, with probabilities $1/5$ and $2/5$, giving cost $2\cdot5^{r-2}$. A candidate $\sigma$ displacing $k$ indices therefore costs $2k\cdot5^{r-2}$ more than the truth.

Flipping one received row changes the cost difference between $\sigma$ and $\pi$ by at most $k/2$. In fact the affected row contributes, up to sign, $`\sum_i z_i(x_{\sigma(i)}-x_{\pi(i)})`$. On the $k$ displaced indices the two binary sequences have the same number of ones. Thus the differences contain equally many $+1$ and $-1$ entries, with each count at most $k/2$. The $`z_i`$ can select at most this many excess terms of either sign. It follows that fewer than $4\cdot5^{r-2}$ row changes leave $\pi$ the unique minimum-cost matching. Building the cost matrix takes $O(r^2 8^r)$ elementary row updates, and even subset dynamic programming for the assignment takes only $O(r2^r)$ arithmetic operations. These costs are polynomial in the explicit table length.

For completeness, the minimum pairwise distance for $r\ge2$ is exactly $8\cdot5^{r-2}$. Given $\sigma\ne\pi$, choose two consecutive edges of a nontrivial cycle of $\pi^{-1}\sigma$. On a uniform $`Z_\pi`$ row, each of the two events $`z_i=x_{\sigma(i)}=1`$ has probability $2/25$. Consecutive events cannot both occur, since this would force $`z_j=x_{\pi(j)}=1`$ in their shared block. Hence $`|Z_\pi\setminus Z_\sigma|\ge4\cdot5^{r-2}`$. Both zero sets have the same size, doubling this for the Hamming distance. When $\sigma$ is obtained by a transposition the two events account for every error, giving equality. A midpoint of two such words exhibits ambiguity exactly at half the distance. When the permutations must preserve two halves, the same example works for $n\ge2$ using a transposition inside a half.


<a id="writers-ilangocompletion--consequence-for-a-canonical-writer"></a>

#### Consequence for a canonical writer

Suppose a deterministic writer, given a BPIS instance, produced one total $`3r`$-input table in $2^{O(n)}$ time. If on each YES input its table is within the unique decoding radius of **some satisfying** $`F_\pi`$, one can decode and verify the proposed permutation against the original graph. On a NO input, candidate verification always fails, whatever the writer printed. The companion theorem proves the same implication at the larger list radius by verifying all candidates. A writer allowed polynomial time in Ilango's full partial-table length has this runtime. It would decide BPIS in $2^{O(n)}$, contradicting the known $2^{o(n\log n)}$ lower bound under deterministic ETH. In particular an exact, correctly filled YES table at the native $6n-1$ budget discloses its witness even against unrestricted $`B_2`$. The original construction's $8^r=2^{6n}$ rows also exceed polynomial length in the BPIS graph description. This analysis covers the native row addresses and proximity to the permutation family. A transformed table whose small YES evaluations encode the witness differently requires its own argument. [Ilango's BPIS lower bound and running time](https://eccc.weizmann.ac.il/report/2020/183/download/#page=20) · [Lokshtanov, Marx and Saurabh, source hardness](https://doi.org/10.1137/16M1104834)

<a id="writers-ilangorepair"></a>

### 3.28  The exact cost of a shared-OR repair of the BPIS permutation circuit

For a BPIS instance with two halves of size $n\ge2$, let $r=2n$ and write $`\gamma_G`$ for Ilango's partial table. The companion proof shows that its completion optimum over full $`B_2`$ equals $3r-1$ exactly when the BPIS instance is YES. The next unrestricted gate count, $3r$, already occurs on NO instances at every such $n$. A single graph-independent total function also completes **every** $`\gamma_G`$ with at most $3r-1+\lceil n/2\rceil$ gates. These conclusions use the actual edge tests and all six anchor and half-OR restrictions of the source. [Ilango, reduction and correctness proof](https://eccc.weizmann.ac.il/report/2020/183/download/#page=21) · [Carmosino, Dang and Jackman, Table 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.23/LIPIcs.STACS.2026.23.html)


<a id="writers-ilangorepair--a-rounding-formula-for-the-original-gate-skeleton"></a>

#### A rounding formula for the original gate skeleton

Start from a permutation $\pi$ preserving the two halves and its $3r-1$ gate circuit $`\bigvee_i z_i(y_i\lor x_{\pi(i)})`$. For each term one may replace its $x$ literal by a signal $`\bigvee_{j\in S_i}x_j`$, where $`S_i`$ lies entirely in the same half and contains $\pi(i)$. All these signals may share a positive, binary-OR preprocessing circuit. The original term gates and final OR tree are retained. The theorem describes the exact number of added preprocessing gates in this template.

Form a bipartite graph $`H_\pi`$ on the two sets of row positions. Its edges are the pairs $(i,i')$ for which the simultaneous choices $\pi(i),\pi(i')$ are forbidden by $G$. Then the minimum repair cost is

```math
\min_{\pi}\ \min_{U\text{ a vertex cover of }H_\pi}
\left(\left\lceil\frac{|U\cap L|}{2}\right\rceil+
      \left\lceil\frac{|U\cap R|}{2}\right\rceil\right).
```

All replacements preserve the native anchors. For example, at $z=1^r$ the OR of all the $`x`$-side signals is exactly $\mathrm{OR}(x)$ because each contains its own permutation literal and their union covers every coordinate. The two half-OR restrictions follow separately in each half. At a graph test, $y=0$, precisely one $z$ is active per half, and $x$ is all ones except for one zero in each half. A signal with at least two distinct members is therefore one at **every** such test. A singleton signal is zero exactly when its unique member is the forbidden column.

Hence the enlarged positions $`U=\{i:|S_i|\ge2\}`$ must cover $`H_\pi`$. Every original input $`x_{\pi(i)}`$ with $i\in U$ has to enter some preprocessing gate on a path to its enlarged signal. Distinct marked positions mean distinct primary inputs. Each binary gate has only two primary-input slots. Gates contributing to first-half outputs can read only first-half variables, since positive OR cannot cancel a cross-half variable. Thus at least the displayed sum of ceilings is needed.

Conversely, take any cover $U$. Pair its marked positions within each half. For each pair, one OR of the two designated inputs feeds both terms. If a half has an odd leftover marked position, pair its original input with any distinct input of the same half and feed that OR to the leftover term. The singleton terms retain their original literals. This satisfies every graph test and attains the bound. If some chosen output signal already exists, it can be reused and does not raise the bound. In particular, correcting one conflict graph of given $\pi$ provides a concrete ordinary circuit completion. Computing a globally minimizing $\pi$ can itself require solving the BPIS instance.


<a id="writers-ilangorepair--consequences-at-the-original-no-boundary"></a>

#### Consequences at the original NO boundary

Choose any $\pi$, for example the identity, and take $U=L$. The construction is independent of $G$ and adds only $\lceil n/2\rceil$ gates. It is a deterministic canonical fill with that gate budget on both YES and NO inputs.

For an exact one-gate counterexample, fix $`i_0\in L`$, $`i'_0\in R`$ and forbid all $n^2$ pairs of columns at those two rows. Every permutation violates one of these pairs. For the identity permutation, the one-vertex set $`\{i_0\}`$ covers its conflict graph. One additional OR gate gives a completion of size $3r$, and unrestricted anchor rigidity rules out $3r-1$. The NO optimum is therefore exactly $3r$.

This also works on nearly complete input graphs. Keep that one-gate repair of the identity and include **every** forbidden-pair test at which it outputs one. Of the $n^4$ possible cross-half edges in the original bipartite presentation, exactly $(n-1)n$ tests get zero. These are the matching identity columns for each pair of rows whose first row is not $`i_0`$. All edges at the fixed row pair are included, so the resulting instance is still NO, with the same exact optimum.

The native partial NO guarantee thus supplies no extra gate of uniform slack for a reduction that rounds the YES completion upward. A writer selecting a specific harder table on NO could prove soundness through a different argument. At $n=2$ the graph-independent ceiling itself is one. Consequently every native BPIS partial instance at that size has exact full-basis optimum 11 on YES and 12 on NO. Among the $2^{16}$ bipartite graphs there are $15^4=50{,}625$ NO cases. Each possible edge rules out precisely one of the four pairs of two-element permutations, whose four disjoint groups must all be hit. The companion checker enumerates them all.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 5](page-5.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 6 of 7 · [Page 7 →](page-7.md)

<!-- navigation:end -->
