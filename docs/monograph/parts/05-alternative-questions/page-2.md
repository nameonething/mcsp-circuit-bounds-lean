<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 3 · [Page 3 →](page-3.md)

# Part 5. Alternative questions about hardness and exact synthesis

<!-- navigation:end -->

<a id="questions-hardnessevidence--what-forms-of-evidence-can-one-check"></a>

##### What forms of evidence can one check?

- A propositional encoding of bounded circuit synthesis has polynomial size in the complete table length for every relevant cutoff. A truth-table lookup circuit of size $O(N)$ gives a universal cutoff. A checked refutation of the synthesis formula certifies the particular pair $(T,s)$. Polynomial time in the *refutation length* allows proofs superpolynomial in the instance length. [Cook and Reckhow, *The Relative Efficiency of Propositional Proof Systems*](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf) · [Müller and Pich, *Feasibly Constructive Proofs of Succinct Weak Circuit Lower Bounds*](https://eccc.weizmann.ac.il/report/2017/144/)
- An **antichecker** is a set $S$ of rows on which every size-at-most-$`s`$ circuit makes at least one error. Checking a claimed $S$, given $T$, is polynomial-time interreducible with the complement of partial MCSP. Erase rows outside $S$ in one direction. In the other, fill unspecified rows with zero and designate exactly the original specified rows. Hirahara proves NP-hardness for partial MCSP under randomized polynomial-time reductions. If all candidate circuits have uniform error at least $\eta$, then $m$ independent uniform rows fail to catch some candidate with probability at most $A(1-\eta)^m$, where $A$ counts the candidates. This yields short lists in the gap regime. Verifying a given list still requires the universal assertion. [Hirahara, *NP-Hardness of Learning Programs and Partial MCSP*](https://eccc.weizmann.ac.il/report/2022/119/download/) · [Oliveira, Pich and Santhanam, *Hardness Magnification near State-of-the-Art Lower Bounds*](https://eccc.weizmann.ac.il/report/2018/158/)
- A finder combined with a sound checker that succeeds with probability $\varepsilon$ on uniform tables distinguishes them with advantage $\varepsilon$ from any distribution supported on size-at-most-$`s`$ circuits. The probability includes the finder's coins. This gives a natural-proofs obstruction whenever the small-circuit distribution fools ordinary polynomial-time algorithms at this advantage in the **full table length**. Mere existence of short witnesses supplies a nondeterministic test. [Razborov and Rudich, *Natural Proofs*](https://www.cs.toronto.edu/tss/files/papers/1-s2.0-S002200009791494X-main.pdf)
- One elementary certificate works for unrestricted fan-in-two circuits. Exhibit a pair of rows differing only at coordinate $i$ with opposite labels, for each of $r$ distinct coordinates. A connected output cone with $g$ gates has at most $g+1$ distinct primary inputs, by counting edges in the underlying graph. Thus $C(T)\ge r-1$. The row pairs can be found and checked in time polynomial in $N$.


<a id="questions-hardnessevidence--an-alternative-research-question"></a>

##### An alternative research question

**Can a uniform algorithm print one certified hard complete table at every large arity, for a specified cutoff $s(q)$?** Assume $s(q)$ is computable in time polynomial in $N$. If one may choose the verifier, printing an accepted pair $`(T_q,\pi_q)`$ from $1^N$ in polynomial time in $N$ for every sufficiently large $q$ is equivalent to the existence of $L\in\mathrm E=\mathrm{DTIME}(2^{O(q)})$ with $`C(L_q)\gt s(q)`$ for every such $q$.

In one direction, compute $L(x)$ by running the printer and reading row $x$. In the other, print the table by evaluating the machine for $L$ on all $N$ inputs. A verifier can recompute the table, check the cutoff and the finite starting arity, and accept equality with the generated table using an empty proof. Its soundness follows from the family lower bound. For a question specifically about *proof discovery*, fix a structural verifier in advance and ask which bounds it can certify with constructible proofs. Korten's Hard Truth Table problem provides a related search target at a near-maximal cutoff. [Korten, *The Hardest Explicit Construction*](https://arxiv.org/abs/2106.00875)

<a id="questions-originalreductiongenerators"></a>

### 5.8  When can one generate large essential NO tables for the original reduction?

Assume $\mathrm P\ne\mathrm{NP}$ and ordinary explicit, total, single-output $`B_2`$-MCSP is NP-complete under deterministic polynomial-time many-one reductions. The following statements are equivalent.

1. For every such reduction $R$ from SAT and every fixed $`A\gt 0`$, a deterministic polynomial-time algorithm on $1^n$ outputs an unsatisfiable formula $`F_n`$ with $`n\le |F_n|\le\mathrm{poly}(n)`$. For some $`\gamma\gt 0`$ and infinitely many $n$, the table $`R(F_n)=(T,s)`$ has $p$ essential inputs, $2^p\ge n^\gamma$, and $`s\gt p-1+A\log_2 |F_n|/\log_2\log_2 |F_n|`$.
2. The complement of every NP-complete language contains an infinite P-printable subset.

A set is P-printable if a deterministic algorithm prints exactly its strings of length at most $m$ in time polynomial in $m$. Success in statement 1 concerns the particular pair written by $R$. All generated formulas must be unsatisfiable, including at indices where the two bounds fail. The gate cutoff in this statement is the logarithmic-excess cutoff from Chapter 6. Revision 5, Chapter 6 · [Glaßer et al., definition of P-printability, §5](https://cse.buffalo.edu/documents/selman/NPpairs.pdf)


<a id="questions-originalreductiongenerators--from-generators-to-printable-subsets"></a>

#### From generators to printable subsets

Fix an NP-complete language $L$ and deterministic Karp reductions $a:\mathrm{SAT}\to L$ and $b:L\to\mathrm{MCSP}$. Apply statement 1 to $b\circ a$. Every $`y_n=a(F_n)`$ is outside $L$. Choose constants $c,d\ge1$ such that the explicit output of $b$ has at most $c(|y|+2)^d$ rows on valid instances. On every successful index,

```math
n^\gamma\le 2^p\le c(|y_n|+2)^d.
```

Choose an integer $`k\gt d/\gamma`$. Retain $`y_n`$ when $`n\le (|y_n|+2)^k`$. This test retains all sufficiently large successful indices, which have unbounded output lengths. To print the retained set through length $m$, run the construction for $n\le(m+2)^k$, perform the test, and print each distinct retained string of length at most $m$. This takes polynomial time. This direction uses only the lower bound on essential table length. If a binary reduction sometimes outputs malformed MCSP strings, the success hypothesis already ensures well-formed output on the indices used in the inequality.


<a id="questions-originalreductiongenerators--from-printable-subsets-to-generators"></a>

#### From printable subsets to generators

Fix $R,A$. Use a standard polynomial-time parsable formula encoding in which a fixed contradiction can be padded with tautologies to a length between $n$ and $\mathrm{poly}(n)$. For a valid formula of length $m$, compute $R$, discard dummy inputs, and let $N=2^p$ be the remaining table length. Discarding dummy inputs preserves the minimum by restriction in one direction and by ignoring the deleted inputs in the other. A malformed MCSP output, if permitted by the binary encoding, decides the source instance negatively.

Use the integer threshold $`k_B(m)=\lceil Bh/\max(1,\lfloor\log_2 h\rfloor)\rceil`$, with $`h=\max(2,\lceil\log_2(m+2)\rceil)`$ and an integer $`B\gt A`$. This eventually exceeds the cutoff term required in statement 1. Define $H$ to consist of valid formulas with valid outputs satisfying $p\ge2$, $`s\gt p-1+k_B(m)`$, and $N\ge m^\delta$, for a sufficiently small fixed positive rational $\delta$ chosen below. The comparisons, including the rational-power comparison by integer powers, are polynomial time. Set

```math
L_R=(\{0,1\}^*\setminus H)\ \cup\ \mathrm{SAT}.
```

Thus $`L_R\in\mathrm{NP}`$, malformed source strings belong to $`L_R`$, and every string outside $`L_R`$ is an unsatisfiable formula satisfying both bounds for $R$.

**$`L_R`$ is NP-complete.** Run the following procedure on SAT inputs.

- If the current formula lies in $H$, retain it as an instance of $`L_R`$. The two languages agree there.
- Decide arities zero and one, trivial cutoffs, and malformed inputs directly. When $p\ge2$ and the excess is at most $`k_B(m)`$, use the exact low-excess algorithm of Chapter 6. Its time bound $2^{O(s+\max(0,s-p+1)\log(p+s+2))}\mathrm{poly}(2^p)$ is polynomial in $m$ because $`p=O_R(\log m)`$. A cutoff below $p-1$ gives NO.
- In the remaining case $N\lt m^\delta$. Cap $s$ at a universal synthesis bound, for example $(p+1)N$, which preserves membership. The resulting MCSP instance admits a polynomial-size SAT encoding since a gate list can be verified by evaluating it on all $N$ rows. Choose a fixed exponent $D$ bounding this construction's encoded formula length by $N^D$ for large $N$. Taking $\delta\lt 1/(2D)$ gives an equivalent SAT instance of length at most $\sqrt m$ for large $m$. Repeat. Solve finitely many small lengths directly.

This procedure takes polynomial time by geometric shrinkage. If $H$ contained no unsatisfiable formula, treating every retained input as YES would decide SAT in polynomial time. Hence $`L_R`$ has a NO string. For a fixed reduction one can obtain a constant NO representative by enumerating formulas in $H$ and deciding them exhaustively until the first unsatisfiable one is found. Map decided branches to this representative or to a fixed YES string. This completes a uniform deterministic many-one reduction from SAT to $`L_R`$. The search for the constant is independent of the input length. The low-excess enumeration uses polynomial-time truth-table isomorphism under permutation of input positions. Monograph, Chapter 6 · [Luks, STOC 1999](https://doi.org/10.1145/301250.301427)

Apply statement 2 to $`L_R`$. On input $1^n$, print its guaranteed infinite complementary subset up to length $n$. Return a member of length $n$ if one exists, choosing the least one when necessary. Otherwise return the padded contradiction. At every occupied length the original formula has length $n$ and $N\ge n^\delta$. Infinitely many lengths are occupied.


<a id="questions-originalreductiongenerators--fixed-exponents-and-the-index-convention"></a>

#### Fixed exponents and the index convention

For any fixed $R,B,\delta$ as above, an infinite P-printable subset of $`\overline{L_R}`$ is equivalent to an always-unsatisfiable, source-honest polynomial-time generator with infinitely many outputs in $H$. For the reverse implication, enumerate all generator outputs of index at most $m$, keep those in $H$ of length at most $m$, and remove duplicates. The source-length lower bound makes the enumeration complete.

To keep *the same exponent* in the index-based inequality $N\ge n^\delta$ when $`|F_n|`$ may exceed $n$, use a pair language. Fix $C\ge1$ and use the unambiguous encoding $1^n0F$. Define $H'$ by $n\ge1$, $n\le |F|\le(n+2)^C$, and the conditions above with the tests $`s\gt p-1+k_B(|F|)`$ and $N\ge n^\delta$. Accept every string outside $H'$ and accept a string in $H'$ exactly when $F$ is satisfiable. The same reduction outputs the pair with $n=|F|$ on a retained formula. Its complement has an infinite P-printable subset exactly when an always-unsatisfiable generator with that length bound reaches the index-based tests infinitely often. A printer through length $M$ can enumerate generator indices $n\le M$. A generator at scale $n$ can print all pairs through length $n+1+(n+2)^C$ and extract one at its index. A padded contradiction supplies the fallback. Choose $C$ large enough for the chosen padding convention, or restrict the fixed-$`C`$ statement to encodings with a contradiction in the specified interval at each index.

An honest deterministic reduction from SAT to $`L_R`$ suffices for the construction by mapping padded contradictions and choosing padding long enough to pay for its honesty polynomial. One known sufficient condition uses both Hypotheses A and B of Glaßer, Pavan, Selman and Sengupta. Their Theorem 4.4 gives uniform length-increasing reductions under their derandomizing pseudorandom generator and secure one-way permutation assumptions. Under those assumptions an arbitrary NP-hard $`L_R`$ receives a length-increasing reduction even from the empty language, so applying it to $0^n$ gives a qualifying formula on every sufficiently large index. Each invocation here adds an explicit structural or cryptographic hypothesis. The central equivalence leaves statement 2 as the outstanding assertion. [Glaßer et al., Theorem 4.4](https://cse.buffalo.edu/faculty/selman/properties.pdf) · [Berman and Hartmanis, on polynomial-time isomorphisms](https://doi.org/10.1137/0206023)


<a id="questions-originalreductiongenerators--a-proof-system-assumption-forces-a-polynomial-cutoff"></a>

#### A proof-system assumption forces a polynomial cutoff

Assume there is no subexponentially optimal propositional proof system. For every correct deterministic Karp reduction $R$ from SAT to ordinary MCSP, there is a polynomial-time unary generator of unsatisfiable formulas of length between $n$ and $\mathrm{poly}(n)$, and a constant $`\sigma\gt 0`$, such that at infinitely many indices both the original cutoff $s$ and the essential table length $2^p$ are at least $n^\sigma$. Under the stronger assumption that there is no infinitely-often subexponentially optimal propositional proof system, both bounds hold at every sufficiently large index. These conclusions use Theorems 10 and 11 of Goldberg, Juvekar and Kabanets, which state the corresponding uniform hard-sequence characterization based on Krajíček and Pudlák. [Goldberg, Juvekar and Kabanets, §2.2](https://eccc.weizmann.ac.il/report/2026/091/download/)

For a fixed deterministic procedure $D$ deciding SAT, define a propositional proof system as follows. A proof consists of a formula $F$ and a unary time allowance $1^t$. Output $F$ if it is well formed and $D(F)$ rejects within $t$ steps. Otherwise output a fixed contradiction. This runs in time polynomial in the proof length and has range exactly UNSAT. A rejecting computation taking $T$ steps gives a proof of length $O(|F|+T+1)$ in a linear-size pairing convention. The cited theorem supplies polynomial-time constructible unsatisfiable formulas $`\psi_n`$ of length $n$ whose shortest proofs in this system have length at least $2^{n^\varepsilon}$, for some $`\varepsilon\gt 0`$, infinitely often. Theorem 11 gives the same lower bound eventually under the stronger assumption.

Choose $D$ to compute $R(F)$, remove dummy inputs, and decide the result by exhaustive circuit enumeration. If the fixed proof-system encoding differs from the input encoding of $R$, first convert $F$ to an equisatisfiable formula in that encoding and pad to between $|F|$ and $\mathrm{poly}(|F|)$ bits. Use this converted formula as the generator output. Write $N=2^p$ for the essential table length. Handle malformed outputs, constant and unary functions, and cutoffs at or above a universal synthesis bound $U=(p+2)N+2$ directly. A disjunctive normal form supplies this bound. On every remaining NO, $s\lt U$. With $n=|F|$, the explicit output bound gives $N\le\mathrm{poly}(n)$ and $p=O(\log(n+2))$. Enumerating gate lists of length at most $s$ and checking all rows takes

```math
\mathrm{poly}(n)\, 2^{O((s+1)\log(n+2))}
```

steps, since each gate uses two predecessor indices and one of sixteen gate types. A directly decided NO has a polynomial-length proof. At every sufficiently large hard index the displayed running time and the proof lower bound therefore give $s=\Omega(n^\varepsilon/\log n)$. The synthesis bound then gives $N=\Omega(n^\varepsilon/(\log n)^2)$. Choosing $\sigma=\varepsilon/2$ gives the joint assertion for the pair that $R$ actually wrote.

**An exponential circuit lower bound in E.** Under the first proof-system assumption and ordinary MCSP NP-hardness, some language in $\mathrm E=\mathrm{DTIME}(2^{O(\ell)})$ requires at least $2^{c\ell}$ full binary gates on infinitely many lengths $\ell$, for some $`c\gt 0`$. Under the stronger assumption the lower bound holds at every sufficiently large length. To see this, fix the generator above and choose an integer $d$ such that its original table on index $n$ has at most $d h$ input positions whenever $n$ has $h$ binary digits, for all sufficiently large $h$. Such a $d$ exists because the writer outputs an explicit table in polynomial time. On a string of length $\ell$, take $h=\lfloor\ell/(d+1)\rfloor$. Decode the first $h$ bits as a positive $`h`$-digit index $n$, generate its source and table, remove dummy inputs, and return the table bit addressed by the next $p$ bits. Return zero on a malformed output, a missing leading one, insufficient address space or $h=0$. This takes $\mathrm{poly}(n+\ell)=2^{O(\ell)}$ time.

At a successful $`h`$-digit index $n$, take $\ell=(d+1)h$. Fixing the prefix to $n$ and all arguments after the $`p`$-bit address to zero restricts this language to the essential table. Substitution of constants costs no extra gates. Thus its circuit size on length $\ell$ exceeds $s\ge n^\sigma\ge 2^{\sigma(h-1)}$. Infinitely many successful indices give infinitely many different $h$. Under the eventually-hard hypothesis, for **each** sufficiently large $\ell$ choose $h=\lfloor\ell/(d+1)\rfloor$ and $n=2^{h-1}$. This index is successful, has $h$ digits, and leaves at least $d h$ address bits. The restriction bound implies size at least $2^{c\ell}$ for any fixed $0\lt c\lt \sigma/(d+1)$, once $\ell$ is large enough.

The first proof-system assumption also implies statement 2 independently of MCSP. Fix any NP-complete $L$ and reduction $a:\mathrm{SAT}\to L$. Apply the same timed proof system to the SAT decider that computes $y=a(F)$ and exhausts the polynomial-length witnesses for $y\in L$. Its time is at most $\mathrm{poly}(n)2^{O((|y|+2)^k)}$ for a fixed $k$. The hard sequence gives $`y_n=a(\psi_n)\notin L`$ at every index and $`|y_n|\ge n^\eta`$ at infinitely many indices for some $`\eta\gt 0`$. Filtering and printing as in the first direction yields an infinite P-printable subset of $\overline L$.

<a id="questions-lengthwindows"></a>

### 5.9  Hard lengths and uncertain advice in the one-query record reduction

The certified key can be selected from conflicting advice without knowing which advice is hard. The auxiliary hitting list can be written even when its hard source word is produced with logarithmically many oracle answers shared across the entire word. The two theorems below retain the deterministic, graph-polynomial reduction to a single complete scalar $`B_2`$-MCSP table and the constant YES/NO gap from [UniformShortRecords](../02-conditional-reduction/page-1.md#records-conditional-reduction). They are conditional. Their circuit lower-bound consequences explain what an unconditional construction would establish.

Write $K^{2^{Dm}}(X)$ for the shortest deterministic, time-bounded program that gives every addressed bit of an $`R=2^m`$-bit word. The program can depend on the length. For the nondeterministic version, charge the program and its read-only advice, bound every path, and require recognition of the exact graph $(x,b)$ of the word. All logarithms have base two. The target gap $h$, the demi-bit and the compact proof-system hypotheses are fixed as in the source.


<a id="questions-lengthwindows--1-certified-keys-from-a-bounded-hamming-packing"></a>

#### 1. Certified keys from a bounded Hamming packing

Fix a polynomial-time bit certifier $V(a,x,b,w)$ and integer bounds $|a|\le A m$, $|w|\le Bm$ for $|x|=m$. Retain an advice string if for every $x$ exactly one of the two proposed bits has a witness. Every retained string specifies a complete word. Let $`\mathcal T_m`$ contain their distinct words. One may also use any deterministically $`2^{O(m)}`$-enumerable sublist of pairs (word, valid advice). Validity of every pair can be checked by exhaustive search. No evaluation oracle for the intended word is needed.

**Key theorem.** There is a sufficiently large fixed deterministic clock $`D_0`$ with the following property. Suppose there are constants $`\delta\gt 0`$, rational $0\le\epsilon\lt 1/2$, and integers $C\ge1,c\ge0$, with $`H_2(\epsilon)\lt \delta`$. For every sufficiently large $u$, some $`m\in[u,u+c]`$ has both properties below.

1. A word $`X\in\mathcal T_m`$ satisfies $`K^{2^{D_0m}}(X)\ge\delta 2^m`$.
2. At most $C$ words of $`\mathcal T_m`$ can have all pairwise Hamming distances greater than $\epsilon 2^m$.

Then the certified-key role in the record construction is satisfied at its required clock, with positive constant rate, a uniform deterministic E writer, and $O(k)$ correct verifier-advice bits at packed key arity $k$. The reduction computes those bits.

**Proof.** Enumerate all candidate advice, inputs, bits and witnesses in $2^{(A+B+1)m}\mathrm{poly}(m)$ time, apart from harmless fixed constants. Visit valid advice lexicographically. Keep a representative word only when it is farther than $\epsilon R$ from all earlier representatives, stopping after $C$ representatives. At a good length, every word is within $\epsilon R$ of a retained representative. Indeed, a missed word after early stopping would extend the $C$ mutually separated representatives to $C+1$.

Set $`t=\lceil\log_2((c+1)C)\rceil`$ and $u=k-t-c$, working at sufficiently large $k$. Use $t$ tag bits for one representative at one length $m=u,\ldots,u+c$. Each block answers the addressed bit of that representative, ignoring $k-t-m$ padding bits. Empty and unused blocks are zero. This gives an E writer and an exact compact certifier. Supply the retained advice strings and presence flags for this constant number of blocks in the compact statement. Their total length is $O(k)$. The writer finds them with the enumeration above. The shared YES circuit hardwires them. These are the verifier-advice fields used in the [round-5 argument](../02-conditional-reduction/page-3.md#records-keyadviceandanchor).

Let $Y$ be a representative within $\epsilon R$ of the hard $X$. A program for the packed key gives a program for $Y$ by fixing the tag and padding. Supply the weight and combinatorial rank of their error set. They need at most $`H_2(\epsilon)R+O(m)`$ bits, because $`\sum_{j\le\epsilon R}\binom Rj\le 2^{H_2(\epsilon)R}`$. A Pascal table and integer unranking recover any desired correction in a fixed polynomial in $R$. The wrapped simulation has $k-m\le t+c=O(1)$. Choose $`D_0`$ in advance large enough for the polynomial unranking and simulation of the fixed raw-key decoder clock in the record proof. The constants $A,B,C,c,\delta$ and the eventual graph parameters only affect the finite starting length. On a fixed efficient universal model, delimiting the program and auxiliary information costs $O(m)$ when testing descriptions of length $O(2^k)$. Thus the packed key at the required clock has description length at least

```math
(\delta-H_2(\epsilon))\,2^m-O(k)
\ \ge\ \tfrac12(\delta-H_2(\epsilon))2^{-(t+c)}2^k
```

for all sufficiently large $k$. Choose the hyperedge arity after this fixed rate, as in the original NO proof. The original key hypothesis is the singleton case after enumerating its uniform E table. Other examples covered by the theorem include a constant amount of unknown length advice to an E evaluator, with exact certifier advice checked separately for each candidate. The Hamming condition also permits exponentially many distinct candidates at arity $m$. Merely knowing one member of an unbounded list is hard gives no constant rate by this block-packing calculation. $\square$

There is a necessary clock constraint even before the packing step. A program can store the correct $`O(m)`$-bit advice for a given word and enumerate all witnesses for bit 1 in $2^{Bm}\mathrm{poly}(m)$ time. If $`B\lt D_0`$, this contradicts the first condition at all sufficiently large good lengths. In particular, the linear witness constant in this conditional theorem must be large enough for the protected clock.


<a id="questions-lengthwindows--2-the-hitting-word-may-come-from-a-list-and-from-a-multiplicative-window"></a>

#### 2. The hitting word may come from a list and from a multiplicative window

Fix an integer $J\ge1$, for instance $J=2$, and an integer $q\ge0$. At arity $\ell$, allow up to $R^q$ candidate words of length $R=2^\ell$, listed in deterministic $R^{O(1)}$ time. The exponent in the writer's running time can depend on its algorithm. For $q=0$ this is a singleton. Examples for $`q\gt 0`$ are an E evaluator with $q\ell$ unknown length-advice bits, or a deterministic constructor of the **whole word** on input $1^\ell$ making at most $q\ell$ Boolean queries, adaptively, to any fixed oracle. For the latter, simulate each of the $2^{q\ell}$ answer transcripts, discard malformed outputs, and enforce the stated time bound on all simulations. A per-address oracle-query bound allows independent transcripts on different addresses and does not give this enumeration.

**Hitting theorem.** Given the fixed record primitives, $J$ and $q$, there is one protected clock $`D_*`$, chosen before $\beta$, such that the following suffices. For some $0\lt \beta\le1$ and every sufficiently large $j$, at least one $`\ell\in[j,Jj]`$ has a candidate $V$ whose exact bit graph requires program plus advice length at least $R^\beta$ against all-path nondeterministic time $`R^{D_*}`$. The deterministic SAT-oracle version of this same lower bound also suffices. The language, listing-time exponent and $\beta$ may depend on this clock.

**Proof.** On a NO hypergraph $E$ on $n=2^L$ vertices, the record proof gives a set of density below $3/4$,

```math
A_E=\mathrm{range}(g_d)\ \cup
     \{y:\mathrm{CC}(F_{y,E})\le 2hS\},
\qquad S=\left\lceil C_s N/(\tau\log N)\right\rceil,\quad
d=C_d\log N.
```

Its membership has a nondeterministic verifier taking at most $N^{v}$ time for a fixed $v$. It guesses a preimage or checks a candidate circuit against every row of the complete record table. Fix the key, $\tau$, the demi-bit and one compact proof system before choosing the powers of $n$ below. The grid arities and packed key-advice fields can be supplied as compact public data to the same relation. The address and proof have length $O(\log N)$ with constants independent of the grid scale. Key evaluation takes a fixed polynomial in $N$. These observations make $v$ independent of $a,\eta,\beta$.

For every source entropy $`k_0`$, GUV at error $1/8$ and loss $1/2$ has at most $`R^{c_s}`$ seeds, polynomial evaluation time at most $`R^{c_e}`$, and at least $`k_0/2`$ output bits. Fix its exponents in advance. Choose an integer $`P\gt J(q+c_s)+2`$. For an integer $a$ to be fixed below, set $N=n^{Pa}$, $\lambda=N/n$ and visit every $`\ell\in[aL,JaL]`$. Hence $N\le R^P$. Extraction, residue computation, checking one $`A_E`$ witness per seed, and fixed universal simulation run in $`R^{D_*}`$ time for a single fixed $`D_*`$ depending on $`v,P,c_s,c_e`$. For the SAT-oracle choice include the polynomial cost of encoding this verifier as SAT. None of these computations runs the candidate-word constructor. [Guruswami, Umans and Vadhan, Theorems 1.5 and 4.19](https://eccc.weizmann.ac.il/report/2006/134/revision/1/download/)

Choose a rational $\eta\in(0,\beta)$, then a large integer $a$ with $`a\eta\gt \tau+2`$. Take $`k_0=\lceil R^\eta\rceil`$ and truncate the extractor output to $d+1$ bits. These bits fit for all large $n$. For each candidate, use every seed and discard outputs in the demi-bit image by exhaustive preimage testing. The total number of words before filtering is at most

```math
(JaL+1)n^{Ja(q+c_s)}.
```

Multiplying by $O(\log N)$ for storage and a direct Boolean multiplexer still costs $o(N/(\tau\log N))$. The YES cover circuit therefore handles the entire filtered list at the original cutoff $2S$. All enumeration, filtering and output writing is ordinary deterministic polynomial time in the graph input, since $R\le n^{Ja}$ and all exponents are fixed.

On NO, fix a good $\ell$ in this window and its hard candidate $V$. Fewer than $`2^{k_0}`$ source words have all extracted outputs in $`A_E`$, by the extractor guarantee. If $V$ belonged to this exceptional set, a prime of at most $`k_0+O(\log R)`$ bits and the corresponding residue would isolate $V$ in it. To see this, the product of the nonzero differences from $V$ has fewer than $`R2^{k_0}+1`$ distinct prime divisors, and a prime outside those divisors exists with the stated length by the standard prime-counting bound. A nondeterministic bit recognizer guesses one exceptional word and its $`A_E`$ certificates for all seeds, checks the residue, and accepts the requested bit if it agrees with that word. Uniqueness of the word gives exactness of both bit values. In the deterministic SAT-oracle version, **one** SAT query per requested bit suffices: ask whether such a witness with addressed bit 1 exists. The advice in either case, including $E,n$, costs $`2k_0+O(\log R)+O(n^\tau\log n)=o(R^\beta)`$. This contradicts the chosen hardness. A retained slice exceeds $2hS$ and fixing its index lower-bounds the one output table. $\square$

In particular, an assumption stated for every clock can let the exponent $`\beta_D`$ depend on the clock. The argument uses one $`D_*`$ per fixed record construction, $J$ and $q$. The multiplicative window guarantees success on every sufficiently large graph size. Unbounded gaps between good arities do not provide this guarantee.


<a id="questions-lengthwindows--3-what-an-unconditional-construction-would-prove"></a>

#### 3. What an unconditional construction would prove

**The key alone would give a uniform NP language with linear witnesses and general Boolean circuit complexity $2^{\Omega(t)}$ at every sufficiently large input length $t$.** The compiled key has $K\ge\delta'2^k$ at a clock sufficient to evaluate gate lists. Consequently its circuit complexity is $\Omega(2^k/k)$, since a list of $s$ ordinary gates uses $O((s+1)\log(s+k+2))$ description bits. Let $`A_k`$ be its correct advice for the compact certifier, padded to $`C_A k`$ bits for an integer $`C_A`$. On a length-$`t`$ input, set $`k=\lfloor t/(C_A+2)\rfloor`$, parse a candidate advice and a $`k`$-bit address, and test whether bit 1 has an accepting witness. This is an ordinary uniform NP language with linear witness length. Fixing the advice and padding gives the compiled key. Thus its circuit complexity is $\Omega(2^k/k)$ at every sufficiently large $t$. In particular the weakened key hypothesis implies $\mathrm{NP}\not\subseteq\mathrm P/\mathrm{poly}$ and $\mathrm P\ne\mathrm{NP}$. The argument only requires the verifier's exactness at its selected advice.

**Even a polynomial list containing an auxiliary hard word within each multiplicative window implies almost-everywhere exponential nondeterministic circuit lower bounds for a uniform E language.** Define a master language on inputs $`1^\ell0\,i\,x\,b\,0^*`$ with $q\ell$ index bits and $\ell$ address bits. It enumerates the list and checks whether the indexed word has bit $b$ at $x$, rejecting missing indices. Its time is $2^{O(t)}$ for total input length $t$. For each sufficiently large $t$, take $j=\lfloor(t-2)/(J(q+2))\rfloor$. A good $`\ell\in[j,Jj]`$ fits with padding, and $\ell=\Omega(t)$. Fix the hard word's index, prefix and padding. Any small nondeterministic circuit for the master language gives one for the exact bit graph. A circuit with $s$ gates can be described in $O((s+1)\log(s+t+2))$ bits and evaluated nondeterministically in $\mathrm{poly}(s+t)$ time by guessing its used witness wires. Choosing a sufficiently small constant $`\gamma\gt 0`$ makes $s\le2^{\gamma t}$ violate both the advice and clock bounds. Under the SAT-oracle version, a nondeterministic gate list is evaluated by a single SAT query, giving the same consequence.

The same embedding transfers bounded-time descriptions, with a constant rescaling of arity and protected clock. A short fast recognizer for the master language at $t$, together with the $O(t)$ bits that specify its restriction, gives a short fast recognizer for the good word's bit graph at $\ell=\Omega(t)$. In particular, proposals that quantify over arbitrarily high clocks with a uniform $q,J$ can absorb this rescaling. The single-clock hitting theorem above states exactly how much the original reduction uses.

The hitting hypothesis alone therefore implies $\mathrm{AM}=\mathrm{NP}$ by the Shaltiel–Umans generator for nondeterministic circuits. Apply it to the nondeterministic predicate on Arthur's coins that some Merlin message convinces the verifier. The generator preserves the completeness/soundness gap, and an NP verifier can enumerate its polynomially many seeds and guess convincing messages for a majority. The exponential demi-bit hypothesis in the original reduction independently implies the same ordinary circuit hardness, as explained below. [Shaltiel and Umans, JACM 2005](https://users.cms.caltech.edu/~umans/papers/SU01-final.pdf)

**A concrete candidate for the uniform hitting-word hypothesis.** Define $`B_c(p_M x)`$ to be the acceptance bit of a deterministic machine $M$ on $x$ within $`2^{c|p_Mx|}`$ steps, using a self-delimiting machine prefix $`p_M`$. Give malformed inputs value zero. For every fixed $c$ the language belongs to E. Suppose the original uniform hitting-word hypothesis holds at arbitrarily high clocks. Given a target protected clock $D$, take a hard $W$ at a clock large enough for universal simulation of $`2^{D(m+|p_M|)}`$ time, let $M$ compute $W$ in E, and choose $c$ exceeding its evaluation exponent. Then $`B_c(p_Mx)=W(x)`$. A bit-graph program for $`B_c`$ at $`m+|p_M|`$ yields one for $`W_m`$ by fixing the prefix, with constant description overhead up to delimiters. Any target advice exponent strictly below the one for $W$ absorbs this additive shift. Good arities in every $`[j,Jj]`$ transfer into the same type of window by applying the premise at $`j-|p_M|`$. This works with either nondeterminism or a SAT oracle in the *adversary*. It identifies an explicit bounded-halting family at which one could try to prove the requisite lower bound. Oh and Shaltiel give the deterministic analogue. [Oh and Shaltiel, Definition 3.5 and §9.1](https://eccc.weizmann.ac.il/report/2025/107/download/)

Hirahara and Ilango's restriction lemma converts a near-maximum circuit lower bound into bounded-time incompressibility inside $\mathrm P^{A}/\mathrm{poly}$. Its choice of a hard restriction is nonuniform. Li's unconditional theorems supply near-maximum circuit lower bounds in symmetric exponential time and pseudodeterministic NP-oracle constructions of hard strings. The linear NP certification of the key and the deterministic small list containing a word with the specified nondeterministic hardness remain additional conditions. [Hirahara and Ilango, Lemma V.6 and Theorem V.7](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) [Li, Theorem 1.2 and Corollaries 1.3 and 1.6](https://eccc.weizmann.ac.il/report/2023/156/revision/1/download/)

Exhaustive diagonalization over all descriptions of $\delta 2^m$ bits costs at least $2^{\lfloor\delta 2^m\rfloor}$ trials for that approach. At $m=\Theta(\log n)$ this exceeds every polynomial in the graph size. At $m\le\log\log n+O(1)$, the complete word itself contains only $O(\log n)$ bits. Repeating such a word at the raw-key scale has an $`O(\log n)`$-bit literal description plus the address map. It also falls far short of the graph advice in the auxiliary isolation proof. These calculations concern direct enumeration and padding. The circuit consequences above apply to every construction satisfying the two theorems' hypotheses.


<a id="questions-lengthwindows--4-a-scale-obstruction-to-using-the-demi-bit-twice"></a>

#### 4. A scale obstruction to using the demi-bit twice

The original exponential demi-bit $`g_d`$ has this security guarantee. Every nondeterministic circuit of size at most $2^{\alpha d}$ that rejects its image accepts at most a $2^{-\alpha d}$ fraction of $`(d+1)`$-bit words. Its off-image predicate $B(y)$ is in uniform E by enumerating all preimages. An exact nondeterministic circuit for $B$ at the security size would accept at least half the domain while rejecting the image. Thus $B$ gives almost-everywhere exponential nondeterministic circuit hardness. Its exhaustive algorithm takes $2^d\mathrm{poly}(d)$ time. The hitting theorem protects a longer computation.

This tradeoff has an information-theoretic limit $\alpha\le1/2$. If a larger exponent were available, decrease it to one strictly between $1/2$ and 1. A DNF hardwiring $\lfloor 2^{\alpha d}/(C d)\rfloor$ distinct outsiders, for a sufficiently large constant $C$, respects the size cap. Its acceptance probability is of order $2^{-(1-\alpha)d}/d$, exceeding the promised bound.

Consider the direct padding attempt that lists at most $R^q$ restrictions of the long off-image table, each with $R=2^\ell$ addressed points. Suppose its proposed security contradiction builds a circuit accepting only inside the union of those restrictions and pays the full $R^D$ clock charge when it simulates a putative fast procedure. Put $d=K\ell+O(1)$. For an acceptance rate above the security error, the union's cardinality gives the necessary condition

```math
R^{q+1}/2^{d+1}\gt 2^{-\alpha d},
\qquad (1-\alpha)K\le q+1
```

in asymptotic exponents. Fitting the charged simulation within the security-size bound also requires $D\le\alpha K$. Hence

```math
D\le \frac{\alpha}{1-\alpha}(q+1)\le q+1.
```

The hitting proof's scale has $`P\gt J(q+c_s)+2`$ and a verification clock chosen above $P$. The two requirements conflict. This excludes direct restriction-list proofs with both the stated support restriction and the full clock charge. A reconstruction that recognizes off-image points beyond the listed union or simulates the particular recognizers more cheaply falls outside the calculation.

<a id="questions-boundedexcess"></a>

### 5.10  Total MCSP a bounded number of gates above the essential-input bound

This note develops the residual method in the special case where every shared signal is retained. The supplied monograph's enumeration up to input permutations gives the faster general excess bound in §6. The application to circuits with few simultaneously live signals, even when total excess is large, is proved in the accompanying LiveRegisters.md.

**Theorem.** Let a complete truth table have length $N=2^q$ and depend on $v\ge2$ of its inputs. Over the full binary Boolean basis, its unrestricted single-output circuit-size threshold $s=v-1+e$, for $e\ge0$, can be decided in deterministic time

```math
2^{O((e+1)2^e)}N^{O(1)}.
```

The polynomial exponent is absolute. Backpointers give a circuit on acceptance. In particular the decision is polynomial in the table length whenever $(e+1)2^e=O(\log N)$. The theorem applies to any sharing pattern permitted by the budget.

The circuit convention is that of `McspLean/B2Circuit.lean`, with arbitrary two-input gates and a free constant or signed output wire. Detect essential coordinates by comparing each pair of opposite faces of the table. Fix all other coordinates to zero. Restriction and projection preserve the optimum, since constants and unary Boolean operations introduced at gates can be propagated into their consumers or the output. Functions depending on at most one coordinate have size zero. Below the threshold $v-1$ every table on $v\ge2$ essential coordinates is rejected.


<a id="questions-boundedexcess--cutting-a-minimum-circuit-into-trees"></a>

#### Cutting a minimum circuit into trees

Trim to the output cone. All $v$ primary inputs occur and every nonsink vertex has positive outdegree. Count the two incoming pins of each gate separately, even when they coincide. A circuit with $g$ gates has $v+g-1$ nonsink vertices, so

```math
\sum_{w\ne\mathrm{sink}}(\deg^+(w)-1)=2g-(v+g-1)=g-v+1.
```

Call a vertex with outdegree at least two a donor. There are $d\le e$ donors, and their total outdegree $k$ satisfies $k-d=g-v+1\le e$. Cut every outgoing donor edge, placing a separate labelled socket at its consumer. The result is a forest of $d+1$ full binary trees. The roots are the donors and the output. Each tree leaf is an original primary input used exactly once across the forest, or one of the $k\le2e$ distinct donor sockets. A donor primary becomes a singleton tree. Topologically order donor trees and place the output last, so every socket names an earlier donor.

Conversely, glue any such family of trees along the specified sockets. There are $v+k$ leaves in $d+1$ trees, hence $v+k-d-1\le v-1+e$ gates. If singleton trees have signed leaf wires, absorb their signs into later gate arguments or the final output. It suffices to enumerate all $d\le e$, fanouts at least two whose sum minus $d$ is at most $e$, and a destination among later trees for each socket. This takes $2^{O((e+1)\log(e+2))}$ possibilities. The algorithm below locates the primary leaves and tree shapes.


<a id="questions-boundedexcess--histories-recover-complete-local-targets"></a>

#### Histories recover complete local targets

Fix such socket incidences. A subset $P$ of the primary bits has been allocated to the first $j$ donor trees. Let $\mathcal R(P)$ be the distinct residual tables on the remaining primary bits obtained by fixing all bits in $P$. Each is read directly from the given complete table. In a realization the $j$ donor outputs form a history $`h\in\{0,1\}^j`$; two assignments to $P$ with the same history have the same residual. Thus $|\mathcal R(P)|\le 2^j$. Store as state $(P,\pi)$, where $\pi$ is a partial map from histories to indices in $\mathcal R(P)$. The empty history initially maps to the input table. Its invariant is that every prefix input to the synthesized trees reaches a listed history and its residual is the indicated table. A listed history may be unreachable. A true minimum circuit has a state at every stage listing exactly its reachable histories.

Try every next block $B$ of remaining primary bits, including the empty set when sockets can supply the tree leaves. For each listed history $h$, take the rows of $\pi(h)$ obtained by fixing the bits in $B$. These rows are tables over the remaining suffix. There can be at most two distinct rows, because only one new donor bit is emitted. Enumerate the following transitions independently by history.

* If there are two distinct rows, try both bijections between the rows and bits. Define $\pi'(hb)$ to be the row with bit $b$. Each assignment to $B$ now imposes a uniquely determined output bit on the donor, giving a complete local target table.
* If every row equals $R$, either list just $h0$ or just $h1$, both with residual $R$ in their respective choices, and demand the constant chosen output. A third choice lists both continuations with residual $R$ and imposes no output constraint throughout this history.
* More than two rows rejects this transition. An absent history has both continuations absent.

The new tree takes the primary inputs in $B$ and the prescribed socket occurrences. The history fixes all socket bits. Its local requirements are complete target functions at some histories and wholly unconstrained at the rest. Use the tree algorithm below to test simultaneous realization. If it succeeds, store $(P\cup B,\pi')$. At the output tree, use every remaining primary bit and demand exactly the table $\pi(h)$ at each listed history. A successful final test yields the requested size bound by gluing the trees. The invariant gives correctness for every original row by induction. Conversely the true circuit supplies a sequence of successful transitions. An unobservable intermediate bit with two attainable values is covered by the choice listing both equal residuals. This case avoids imposing arbitrary labels on an unobservable bit.


<a id="questions-boundedexcess--a-read-once-tree-in-several-socket-settings"></a>

#### A read-once tree in several socket settings

There are $b$ data leaves and $k'\le2e$ separate socket leaves, each with fixed values in each of at most $H=2^e$ settings. Each root target is a complete Boolean table on the data leaves or one wildcard for the whole setting. Use subset dynamic programming to build a single full binary tree with the specified leaves and one binary operation per node shared by all settings.

For a leaf subset $S$ and a setting with complete root table $T$, partition the assignments of the data variables in $S$ by their *row profiles*, the full vectors of $`T`$-values on all assignments of the data variables outside $S$. The possible requirement labels at $S$ are wildcard, the two constants, and, only when there are exactly two row profiles, their canonical indicator and its complement. Use a fixed lexicographic choice for the first row profile. For a wildcard root setting, wildcard labels on every node suffice. At most $5^H$ requirement vectors occur per subset.

A singleton leaf is checked by evaluation. For a binary split pick one of the sixteen gates and two feasible child labels in each setting, using the same gate and tree split for all settings. At every data assignment, view a wildcard child as allowing either bit. Require the gate to produce the parent bit for **every** choice of allowed child values whenever the parent is constrained. A wildcard parent imposes no condition. This defines sound transitions and exhaustive search over parent and child states.

For completeness, consider an actual qualifying tree in one fixed setting with complete root target. A subtree computing a constant can be labelled with that constant. For a nonconstant subtree, fixing all data outside it leaves a unary map from the subtree output to the root. If any such map distinguishes the bits, its output is globally observable. Its two output classes then give exactly the two row profiles, determining its local function up to complement. Label this subtree by its actual local function. Label each other nonconstant subtree by wildcard. If a parent is constant, the actual ranges of the two children can be combined independently because they have disjoint data leaves and all socket values are fixed. Any pair permitted by the child labels at a given assignment therefore yields that constant. If a parent is observable and a nonconstant child is unobservable, the gate is insensitive to that child's bit at every attainable sibling value. Otherwise combine a distinguishing sibling value with an outside setting observing the parent. This would observe the child too. These facts prove every transition of the actual tree passes the universal test. Empty data blocks and constant root requirements are included. When several settings give identical socket readings the simultaneous tree requirement enforces consistency automatically.


<a id="questions-boundedexcess--time-and-consequences-for-reductions"></a>

#### Time and consequences for reductions

For fixed $P,j$ discard stages with more than $2^j$ distinct residuals. There are at most $(2^j+1)^{2^j}$ history maps. All residual lists can be obtained by scanning the explicit table for each of the $2^v\le N$ subsets. The number of ordered disjoint pairs $(P,B)$ is $3^v$. At a transition there are at most $3^{2^j}$ per-history choices. For the local tree algorithm the number of ordered subset splits is at most $3^{v+2e}$. Checking parent and child requirement vectors costs at most $5^{3H}$ choices per split times a polynomial in $N$ and $H$. These bounds give the stated running time.

* A deterministic polynomial-time reduction from SAT whose outputs satisfy $(e+1)2^e=O(\log N)$ above the essential-input bound would put SAT in P. The count uses the actual number of essential inputs, so adding unused address bits does not raise the baseline.
* For more general cutoffs $s=O(q)$, enumerating $(16(q+s)^2)^s$ candidate circuit descriptions and checking their rows takes $N^{O(\log\log N)}$ time. If $s=O(q/\log(q+2))$, enumeration already takes polynomial time. For a polynomial-length SAT reduction the former gives a quasipolynomial SAT algorithm, contradicting ETH on sparse 3-CNF. A near-linear gate lower bound by itself gives no NP-hardness reduction at this scale.
* Ilango's permutation-independent-set reduction runs in $2^{O(n)}$ time and writes a partial table with $6n$ essential inputs and cutoff $6n-1$. Its source requires $2^{\Omega(n\log n)}$ time in the ETH sense that no $2^{o(n\log n)}$ algorithm exists. A totalization preserving the decision with length polynomial in that **partial table** and bounded excess would give a $2^{O(n)}$ algorithm. The same conclusion holds for excess satisfying the displayed polynomial-time criterion. The reduction in the paper already has exponential size in its permutation parameter. [Ilango, Theorems 10–11](https://www.rahulilango.com/papers/FOCS2020.pdf)

The remaining range for this route consists of larger excesses. Carmosino, Dang and Jackman's STACS 2026 analysis of simple extensions studies the optimal circuits of a fixed base family under De Morgan and Red'kin costs. The theorem here uses unrestricted binary gates and the total excess of fan-out. [Simple Circuit Extensions for XOR in PTIME](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.23/LIPIcs.STACS.2026.23.html)

<a id="questions-liveregisters"></a>

### 5.11  Exact synthesis with a bounded number of live signals

**Theorem.** Let $T$ be a complete $`N=2^q`$-row truth table and let $s$ be a gate budget in binary. The existence of a full-binary-basis circuit of size at most $s$ admitting the decomposition below with $w$ live signals is decidable in deterministic time

```math
2^{O((w+1)2^w)}\,\mathrm{poly}(N,\log(s+2)).
```

The polynomial exponent is independent of $w$. When $w$ is fixed this holds at every gate budget. The algorithm searches over the decomposition, the order of inputs, all intermediate signals, and the gate types.

**Decomposition.** A sequence of binary formula trees consumes disjoint blocks of fresh primary inputs. Each fresh variable occurs once in its tree. A tree can also read any previously retained signal any number of times. After evaluating a tree, discard any subset of the old signals and export the one-bit tree result. At most $w$ signals may be retained between trees. The last tree outputs the function. A tree with no fresh inputs is allowed. Its inputs come from the retained signals and Boolean constants. Terminals can be signed at no charge. The gate budget is the sum of the tree gate counts. Unfolding the sequence into gates and wiring a retained result to all its uses gives an ordinary acyclic circuit. Signs and hardwired constants fold into its consuming full-basis gates or its final output. Conversely, any circuit cut into trees at all shared wires, and optionally at selected single-use wires, admits this representation, with width equal to the maximum number of earlier tree roots still needed after a cut. This measures communication between formula trees. A single tree can have arbitrarily many fresh input leaves.

Remove unused primary inputs first. The resulting $v\le q$ essential inputs form the data variables below. Fixing unused inputs and simplifying preserves ordinary circuit cost and this representation. The constant and literal cases can be decided directly.


<a id="questions-liveregisters--recovering-the-truth-tables-at-each-cut"></a>

#### Recovering the truth tables at each cut

For a subset $P$ of data variables let $\mathcal R(P)$ be the distinct residual functions on the remaining variables after assigning $P$. Compute them directly from the input. A partial program retaining $r\le w$ Boolean signals has a history $`h\in\{0,1\}^r`$. All prefix assignments reaching a given history must have the same residual in a successful program. There are at most $2^r$ distinct residuals. A vertex of the search graph consists of $P,r$ and a partial function $\pi$ assigning residuals from $\mathcal R(P)$ to register histories. The empty history at $P=\varnothing$ initially has residual $T$.

The invariant of a path is that every input to its synthesized prefix reaches a listed history with the indicated residual. A history listed but unreachable is harmless. A correct program supplies a path listing just its reachable histories. If $`|\mathcal R(P)|\gt 2^r`$ omit the vertex. There are at most $(2^r+1)^{2^r}$ maps for a fixed admissible $P,r$.

Choose any disjoint block $B$ for the next tree. At each listed $h$, list the distinct rows of $\pi(h)$ indexed by assignments of $B$, with the unconsumed variables as columns. The new signal is one bit. The following cases exhaust the ways it can determine the next residual.

* More than two row profiles rules out this step.
* For two rows, choose a bijection to bits. The tree has a complete prescribed local Boolean table on $B$ at $h$, obtained by tagging each assignment by its row. Each successor $hb$ has the residual tagged $b$.
* For a single row $R$, one may require the new output to be constantly zero or constantly one, listing just that successor with residual $R$. The third choice lists both successors with residual $R$, with the whole local table at $h$ left unconstrained.

An absent history creates no successor. Choose old registers to retain and project each listed $hb$ to those registers followed by the new bit. Require any projected histories that collide to carry identical residuals. Use their common residual to form the next vertex. Reject a choice exceeding $w$. For the final tree take all remaining variables and prescribe $\pi(h)$ itself at each listed $h$.

These tests account for correlations among old register values. An unobservable choice can be forgotten whenever the complete continuations it merges agree. For any actual correct program, taking its reachable bit choices and its actual register projection passes the tests. Conversely, a tree satisfying the imposed tables preserves the path invariant. At each concrete input its actual bit leads to a listed successor that gives the original residual restricted by that input's block assignment. This proves correctness through all stages.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 3 · [Page 3 →](page-3.md)

<!-- navigation:end -->
