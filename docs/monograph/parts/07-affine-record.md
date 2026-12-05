<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Quadratic varieties, finite witnesses and explicit extraction, page 5](06-quadratic-varieties/page-5.md) · [Contents](../README.md) · [Verification ledger](../verification.md) · [Related Lean work: the joshlf/pnp project, page 1 →](08-joshlf-pnp/page-1.md)

<!-- navigation:end -->

<a id="record"></a>

# Part 7. The affine record attempt

The supplied plan is a proposal. These are the claims supported by the revised affine-disperser paper, the potential inequalities, the explicit tight traces and the separate robustness and signed-pair arguments. Optimality of the circuits exhibiting the long traces is an additional condition.

- [Testing the record-attempt plan against the affine gate-elimination proof](#record-affine-record-attempt)
- [Affine dispersers, circuit restrictions and Hamming distance](#record-affinerobustness)
- [How many errors must a circuit below the four-n bound make?](#record-erroramplification)
- [Which overlapping promises preserve an affine flat?](#record-signedpromises)

<a id="record-affine-record-attempt"></a>

### 7.1  Testing the record-attempt plan against the affine gate-elimination proof

The supplied plan asks where a coefficient beyond four could come from in the Mishra–Santhanam method. Revision 1 proves $g\ge4n-10d$ for an affine disperser of dimension $d$ over the full binary basis. An existing Lean development in cslib-frontier has the affine statement with $9d$ in its cost convention. For $d=O(\log n)$ either result gives the same leading coefficient. [Revised preprint, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/) · [Pinned Lean theorem](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L150-L169)


<a id="record-affine-record-attempt--an-exact-limit-on-reweighting-the-published-cases"></a>

#### An exact limit on reweighting the published cases

Give a gate weight $`w\gt 0`$, a used unpaired parameter weight $u$, and a pair weight $p$. Let $c$ be the desired potential decrease for each unit of available affine dimension lost. The published pair-creation case requires $c\le2w+2u-p$. The two-child release case requires $u\le2w+p$. Add them to get $c-u\le4w$. The leading gate coefficient $(c-u)/w$ is therefore at most four using these case estimates, including all rational choices of weights. The revised values $(w,u,p,c)=(1,6,4,10)$ attain both constraints. In the first paper version, the discount on isolated parameters adds one more variable to the binding inequalities. Summing its three relevant rows gives $2(c-u)\le7w$, explaining its coefficient $3.5$. The coefficients and the arithmetic implications have independent Python and Lean checks. [Verification and replay](12-replay-and-sources.md#verification)

The original potential $W=s+4q+6I$ also gives an exact accounting identity. Set $a=m-q$, let $`u_0`$ denote the initial number of used parameters, and for each step record $`\sigma_i=W_i-W_{i+1}-10(a_i-a_{i+1})`$. A completed trace for a dimension-$`d`$ disperser satisfies

```math
g=4n-10d+6(n-u_0)+10(d-a_{\rm end})+W_{\rm end}+\sum_i\sigma_i .
```

This follows by telescoping from $`a_0=n`$ and $`W_0=g+6u_0`$. All four corrections are nonnegative on a complete trace meeting the paper's step estimates and stopping condition. Proving a linear total correction along some permitted trace for every minimum circuit would yield a higher coefficient. The constructions below exhibit allowed traces with many successive zero corrections per step, including for a logarithmic-dimension disperser. They use circuits with redundant gates. A statement about all strategies or about minimum circuits would require another argument.



<a id="record-affine-record-attempt--exact-equality-through-consecutive-pair-reductions"></a>

#### Exact equality through consecutive pair reductions

For every $k\ge1$ there is an ordinary $`B_2`$ circuit on $n=2k+2$ inputs computing an affine disperser at dimension $d=k+2$, and a topological order and permitted sequence of choices for which the revised Mishra–Santhanam calculus performs $k-1$ complete Case 4 / Case 1b cycles, then one more Case 4. All Case 4 iterations have $\Delta W=-10$ and $\Delta a=-1$. All Case 1b iterations have $\Delta W=\Delta a=0$. Thus $k+1$ blocks realize $k$ complete cycles. The last creation in the stated indexing reaches $a=d$, while the paper's iteration lemma requires $`a\gt d`$. [Mishra and Santhanam, revision 1, §§2.6, 3.1 and 4](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="record-affine-record-attempt--circuit-and-disperser-dimension"></a>

##### Circuit and disperser dimension

Use parameters $`t,u,x_0,y_0,\ldots,x_{k-1},y_{k-1}`$ and indices modulo $k$. Start with the ordinary XOR gates $`A_i=x_i+y_i`$, $`B_i=x_i+y_{i+1}`$. Next list $`G_i=x_i y_i`$ and $`H_i=G_i+B_i`$ in the order $`G_0,H_0,G_1,H_1,\ldots`$. Start an accumulator at the gate $tu$ and XOR in $`A_0,H_0,A_1,H_1,\ldots,A_{k-1},H_{k-1}`$, using one gate for each added term. This circuit has $6k+1$ gates. Both cyclic sums of the $`y_i`$ cancel, and each $`x_i`$ occurs twice in the affine terms. The output is

```math
Q(t,u,x,y)=tu+\sum_i x_i y_i.
```

Its polar bilinear form is nondegenerate on dimension $2k+2$. If $Q$ is constant on a flat $v+U$, taking a second derivative in two directions in $U$ shows that the polar form vanishes on $U\times U$. Hence $U\subseteq U^\perp$ and $\dim U\le k+1$. The subspace $`t=x_0=\cdots=x_{k-1}=0`$ attains equality. So $k+2$ is the exact disperser dimension. Computing only the displayed formula takes $2k+1=n-1$ gates. Since the function depends on all $n$ inputs, this is also its minimum circuit size.


<a id="record-affine-record-attempt--normalization"></a>

##### Normalization

On the first pass the compulsory affine moves turn all $`A_i,B_i`$ into equations. Each row has three terms including its auxiliary variable, and the auxiliary matrix is the identity. The remaining ordinary XORs each have an AND ancestor. The selected output is always the last XOR. This fails the paper's syntactic early-output test, which inspects its actual gate or wire. [Revision 1, §§2.3 and 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

After any number of completed cycles, a processed block $j$ has its two accumulator slots filled by $`y_j,y_{j+1}`$. Its $`G_j,H_j,A_j,B_j`$ have been deleted and $`x_j`$ has been fixed to zero. Every unprocessed $`x_j`$ has the three distinct children $`G_j,A_j,B_j`$. Each unprocessed $`y_j`$ has $`G_j,A_j`$ and either equation $`B_{j-1}`$ or the accumulator slot formerly occupied by $`H_{j-1}`$. A processed $`y_j`$ retains two separate uses, at its own first slot and either the preceding equation or the preceding block's second slot. The two slots remain distinct even when $k=1$. The only degree-one parameters $t,u$ feed the anchor gate.

D1 in the paper concerns a constant or a literal of a gate's **own** input, with a further provision for a constant throughout the pair promise. The surviving AND gates on unpaired coordinates have four possible input pairs. For each surviving $`H_j`$, the unprocessed product $`G_j`$ can still take both values and $`B_j`$ is nonconstant. The product and $`B_j`$ cannot agree up to a constant: with all $`x_\ell=0`$, the first is zero while the second follows $`y_{j+1}`$. These assignments obey any pending block promise. Each accumulator is $tu$ plus a function of the block variables. Its right input is nonconstant and independent of $t,u$, so its output is nonconstant and is no literal of either input. This also covers an accumulator that happens to repeat an earlier *nonparent* value.

All surviving gates have a child or are the designated output, as required by D2. All surviving equations have three syntactically distinct terms, and every auxiliary still feeds a gate. No isolated unpaired parameter has an equation as its unique child, as required for D4. The same arguments hold immediately after a Case 4 with pending promise $`x_i y_i=0`$ and with $`H_i`$'s slot now reading $`B_i`$. [Revision 1, §§2.6 and 3.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="record-affine-record-attempt--exact-transitions"></a>

##### Exact transitions

When there is no pair, Cases 1–3 do not apply. The first surviving ordinary gate is $`G_i`$. Its two inputs are parameters, so reparameterization is unnecessary. Case 4 creates the pair $`\{x_i,y_i\}`$, deletes $`G_i`$ and reroutes $`H_i`$ to $`B_i`$. The two new paired parameters each previously had weight six, and the new pair has weight four. In the next eligible iteration, $`x_i`$ has exactly two children, equations $`A_i,B_i`$. Choose it in Case 1b. Setting $`x_i=0`$ resolves the pair and changes the equations to $`A_i=y_i`$, $`B_i=y_{i+1}`$. D3 deletes the two equations and replaces the two uses. The returning $`y_i`$ is a used unpaired parameter, regaining weight six.

Here $I$ counts used unpaired parameters and the paper's $s$ counts gates plus equations.

| Operation | $\Delta m$ | $\Delta s$ | $\Delta q$ | $\Delta a$ | $\Delta I$ | $\Delta W$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Case 4 | 0 | −2 | 1 | −1 | −2 | −10 |
| Case 1b | −1 | −2 | −1 | 0 | 1 | 0 |

After $j$ completed cycles, $m=a=n-j$, $q=0$, $s=6k+1-4j$, and $W=s+6m$. A further Case 1b after the final creation would be a valid circuit identity. Its starting value $a=d$ is outside the stated lemma.


<a id="record-affine-record-attempt--finite-checks-and-scope"></a>

##### Finite checks and scope

The replay in the verification appendix uses Python 3.10 or later. It builds the initial ordinary circuit, moves the affine gates, counts distinct gate and equation children, computes D1 eligibility by exhaustive enumeration on the current promise, checks D2–D4 and the syntactic output test, applies the two rewrites, and verifies the recomputed output against every surviving original input. The simulation obtained respectively $1,2,3,4,5$ tight creations and $0,1,2,3,4$ complete cycles at $n=4,6,8,10,12$. It independently checked all 30 affine three-flats at $n=4$ and all 2,604 affine four-flats at $n=6$. Further small circuits in the test exercise product and affine inputs to the accumulator.

The construction supplies arbitrarily long legal runs without a strict gain in the two potential estimates. It uses the displayed topological order and chooses $`x_i`$ in Case 1b. The initial circuit is nonminimal, and its exact affine-disperser threshold grows linearly. The example permits another strategy, a normalization recognizing equal nonparent gates, or an argument using circuit minimality or a logarithmic disperser dimension. The general family is proved here on paper and tested on finite inputs in Python.


<a id="record-affine-record-attempt--tight-runs-for-logarithmic-dimension-affine-dispersers"></a>

#### Tight runs for logarithmic-dimension affine dispersers

For arbitrarily large $n$ there are uniformly constructible polynomial-size $`B_2`$ circuits computing affine dispersers of dimension $O(\log n)$, with an explicitly specified legal sequence of $(n-O(\log n))/2$ consecutive tight Case 4 / Case 1b cycles in the revised Mishra–Santhanam calculus. Circuit size, minimality and strategy matter here. The example exhibits a particular run on a circuit with substantial redundant computation. It establishes no limitation on near-minimal circuits or on an algorithm choosing different reductions. The following construction is a mathematical proof, with finite checks of the compiler and the normalization claims. [Mishra and Santhanam, revision 1, §§3–4](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="record-affine-record-attempt--preserving-the-affine-disperser"></a>

##### Preserving the affine disperser

Use the $k$ blocks and the $tu$ accumulator from the preceding construction. Write $`A_i=x_i+y_i`$ and $`B_i=x_i+y_{i+1}`$ for their affine outputs, with indices modulo $k$. Their common kernel in the block variables consists of the all-zero and all-one inputs. Indeed, the $`A_i`$ imply $`x_i=y_i`$, and the $`B_i`$ then give equality of all $`y_i`$. Since $`\sum_i(A_i+B_i)=0`$ is the unique linear relation between the $2k$ forms, removing any one leaves $m=2k-1$ independent ones. Let $L$ be this list.

Take an explicit $`m`$-input affine disperser $h$ for dimension $`d_0=O(\log m)`$, for example one output bit of Xin Li's affine extractor with a fixed error smaller than $1/2$. Fix a polynomial-time uniform family of polynomial-size binary circuits evaluating $h$. Introduce $\ell=O(\log k)$ new input bits for the compiler below. They cancel out in the computed function

```math
F=h(L)+tu+\sum_i x_i y_i
```

up to an immaterial constant output bit. This is an $n=2k+2+\ell$ input function. The map from all $n$ variables to $L$ has kernel dimension $\kappa=\ell+3$. [Li, *Two Source Extractors for Asymptotically Optimal Entropy, and (Many) More*](https://eccc.weizmann.ac.il/report/2023/023/)

On any affine $`D`$-flat, the quadratic $`tu+\sum x_i y_i`$ is constant on a subflat of dimension at least $\lceil D/2\rceil-1$. To see this, take a totally isotropic subspace of the polar form of dimension at least $\lceil D/2\rceil$ by taking the radical and one direction per hyperbolic pair. The quadratic is affine on a translate of this subspace, and one level of the affine function loses at most one further dimension. The $`L`$-image of the resulting subflat has dimension at least $\lceil D/2\rceil-1-\kappa$. If $F$ were constant there, so would be $h$ on the image. Thus $`D=2(d_0+\kappa+1)=O(\log n)`$ suffices for dispersal.


<a id="record-affine-record-attempt--implementation-with-three-independent-wire-masks"></a>

##### Implementation with three independent wire masks

First write the circuit for $h$ using binary AND and XOR gates with two distinct wire names per gate, and an optional constant output flip. For each original wire carry its value at all-zero input separately, so the new represented bit vanishes on that input. Each resulting binary operation has ANF $\alpha u+\beta v+\gamma uv$ since its constant term vanishes. Implement that expression, simplifying zero inputs and repeated operands by the binary identities and suppressing copies. Delete wires outside the fan-in of the output. This handles complemented or constant gates, arbitrary sharing and repeated operands with constant overhead per original gate.

Suppose there are $W$ remaining wire names, counting the selected input variables. Use $`\ell=1+\lceil\log_2 W\rceil`$ independent seed input bits $s$. Give each name $i$ a distinct mask $`r_i=(1,\mathrm{id}_i)\cdot s`$. Any three distinct such masks are independent. The corresponding binary vectors are distinct and nonzero, and the sum of three has first coordinate one. An affine mask linear form is computed from its distinct seed inputs by an ordinary XOR chain, reusing any completed mask if convenient. An intermediate prefix and its next bit are independent. Only nonzero mask forms are needed.

Represent the logical value $`v_i`$ by the physical wire $`M_i=v_i+r_i`$. For a logical input $`v_i`$ use a single XOR of the original relevant $`A_j`$ or $`B_j`$ and $`r_i`$. For an XOR gate with distinct parents $u,v$ and output $i$, use two gates to compute

```math
M_i=(M_u+M_v)+(r_u+r_v+r_i).
```

Compute the parenthesized mask directly as a nonzero form in the seed. For an AND gate, start at $`r_i`$ and add, at four consecutive XOR gates, the outputs of four multiplication gates

```math
M_u M_v,\quad M_u r_v,\quad M_v r_u,\quad r_u r_v.
```

Their sum is $`v_uv_v`$. In the original block accumulator, after its $2k$ block terms, add each $`s_j`$ twice at separate XOR gates. Finally add $`M_{\mathrm{out}}`$ and $`r_{\mathrm{out}}`$ at two more XOR gates. These last two operations unmask the answer. Keep the block pairs $`G_i,H_i`$ in their specified topological order ahead of all other nonlinear gates. This gives a polynomial-time compiler with $O(W\log W+k)$ total gates. All seed bits are ordinary inputs, and the final function is independent of them.


<a id="record-affine-record-attempt--verification-of-normalization"></a>

##### Verification of normalization

Let $Y$ denote the assignments with every $`x_i=0`$, leaving $`y_i,t,u,s`$ arbitrary. The image of $Y$ remains available throughout the proposed run, since it obeys every new pair and every imposed zero. A truth value that has both values on $Y$ is nonconstant on every current promise. If a gate on $Y$ differs from constants and literals of both parents, it is ineligible for D1. The following checks also account for changes from affine-gate moves.

- **Input masking.** Every primitive $`A_i`$ or $`B_i`$ restricts to some $`y_j`$ on $Y$. It and the seed mask are independent. This remains true when the primitive is rerouted directly to $`y_j`$.
- **Internal XORs.** Fix all logical input values attained at some fixed block coordinates in $Y$ and vary the seed. Then $`M_u,M_v`$ are independent because $`r_u,r_v`$ are independent. Their sum and the mask $`r_u+r_v+r_i`$ are also independent by the fresh third mask. Both physical XOR gates therefore have full two-input support.
- **Internal ANDs.** At those same fixed logical inputs, each of the four product gates has independently varying inputs. Every product is a nonconstant function of $`r_u,r_v`$. Each succeeding partial sum is $`r_i`$ plus a function of $`r_u,r_v`$, so it is independent of the next product. These gates remain genuine binary gates even if a logical value vanishes everywhere on $Y$ or two different logical wires agree there.
- **Outer accumulator.** It always contains the independent term $tu$. Every new term is nonconstant on $Y$ and independent of $t,u$. Its XOR with the accumulator is nonconstant and differs from each parent and its complement. The two uses of each $`s_j`$ are distinct child gates. Repeated use of a seed or a mask is intentional.
- **Affine equations.** Move every physical affine gate having no AND ancestor at the beginning. This yields triangular defining equations with their own new auxiliary on the left. For a new compiler equation, the two physical parents of its original affine gate take all four combinations on $Y$ as proved above. They consequently stay distinct and nonconstant after any block rerouting, so the equation keeps three terms. The only compiler gate with a direct primitive $`A_i`$ or $`B_i`$ as input is the corresponding input masking XOR. At that input it can become $`y_j`$, which is distinct from its seed-mask parent. All other references use the named masks or the masked physical wires. New AND ancestors remain present throughout the simulation. Every ordinary affine gate left outside the system has such an ancestor.
- **Unused and isolated vertices.** Compile only logical wires in the output's fan-in and construct only mask forms used by a gate or output. Every intermediate has a successor, or has been moved to an affine equation whose auxiliary is used. Thus D2 creates no extra deletion and the auxiliary matrix stays triangular after eliminating the block definitions. Each seed bit has at least two fixed direct children from the outer accumulator. Each $t,u$ remains a parent of the anchor AND. Each processed $`y_j`$ keeps its two old block children, and each unprocessed $`y_j`$ retains the block children identified in the basic construction. Extra reads of the $`y_j`$ after rerouting may increase their degrees. Each surviving $`x_i`$ appears directly only in $`G_i,A_i,B_i`$. Hence D4 never applies.
- **Terminal test and choices.** The output is an XOR gate and the independent anchor survives, so the paper's syntactic terminal condition never takes effect along the run. Before a block the promise set of pairs is empty. Its first ordinary gate is $`G_i`$. Immediately after Case 4 the paired $`x_i`$ has precisely the two equation children $`A_i,B_i`$. Choosing it in Case 1b performs both D3 deletions, substituting the surviving $y$ into all uses at once. Every old unpaired weight remains unchanged. The same two rows of potential changes in the preceding construction therefore hold.

After $k$ such cycles the available dimension is $`n-k=k+2+\ell\gt D`$ for all sufficiently large $k$. Every one of the $k$ creations and $k$ resolutions meets the lemma's stopping guard. The argument uses the paper's D1 rule on constants and literals of a gate's own inputs. A rule comparing arbitrary nonparent signals could remove additional gates.


<a id="record-affine-record-attempt--reproduction-and-scope"></a>

##### Reproduction and scope

The verification appendix includes both checks. In a 10-input compiled instance, the logical core is majority on $`A_0,A_1,B_0`$ and a logical intermediate $`A_1+B_0`$ vanishes identically after all $`x_i`$ are fixed. The checker tests every promised input after each operation, all D1–D4 conditions, every potential change, duplicate inputs to the original logical gates, and equality with the original function. The unmasked six-input function was checked on all 2,604 affine four-flats by the companion checker, giving dimension eight with the four unused mask inputs. The guarded trace has two tight creations and one resolution. A separate 12-input circuit exercises general binary operations and an output flip. It passes the local checks through three complete cycles, with no disperser claim for this additional test.

The all-length inference uses Li's published construction and the compiler proof. These finite Python checks test the compiler on concrete circuits. The files contain no Lean formalization of the compiler. The result excludes a mandatory strict saving in bounded windows for every correct polynomial-size circuit, every legal order and every permitted choice, even at logarithmic disperser dimension. Using minimal circuits, a size close to $4n$, different orders, or stronger simplification rules can change the conclusion.

A companion follow-up separates those four mechanisms directly. Adding single-hyperplane parameter and equation restrictions, equation-preferring `Case 4` selection, and `Case 2` diagonal/neighbor resolutions breaks both tight families above on Step 1, eliminates all unbranched unique-bottom caterpillars of depth $t\ge2$ with surplus $\sigma\ge t-1$, triggers two-step domino and pure-`AND` cycle collapses, and yields $\sigma\ge+4$ on the canonical $`\le 9`$-gate witness circuits across all $192$ $`\mathrm{AGL}(5,2)\times\mathbb Z_2`$ orbits with $g\ge3$ on five inputs ($`2^{32}`$ functions). Conversely, decoupling $`x_iy_i`$ into a dedicated accumulator spine and masking shifted equations $`x_i+y_{i+1}`$, $`x_i+y_{i+2}`$ with fan-out-one nonlinear seed-product pairs (or a seed-free balanced spine of length $`r=n/4`$) produces explicit $`(4n-1)`$-gate and $>4n$ circuits plus a uniform polynomial-size $`O(\log n)`$-dimension disperser compiler on which every bounded-horizon local choice—including exact promise-semantic nonparent wire deduplication—retains $\sigma_t=0$, while collapsing to $2.5n+O(1)$ gates by $`\mathbb F_2`$-bilinear factoring. Global invariants are therefore necessary to surpass $4n$: replacing local top-down elimination by global cubic-kernel cutwidth (McGuire–Schlesinger–Williams) with anisotropic universal-cover tree weights $`(41/59,30/41)`$ proves $`C(f)\gt 4.6177n`$ unconditionally for Li's sumset affine extractor. [Minimum-circuit and product-mask analysis](../../../research/proofs/minimal-circuit-4n-analysis.md) · [Nine-part Python replay](../../../research/replays/minimal-circuit-4n/probe_4n_minimal_cycles.py) · [Anisotropic $>4.6177n$ cutwidth proof](../../../research/proofs/anisotropic-cutwidth-46177.md)

<a id="record-affinerobustness"></a>

### 7.2  Affine dispersers, circuit restrictions and Hamming distance

Let $`f:\mathbb F_2^n\to\{0,1\}`$ take both values on every affine flat of dimension $d$. Distances below count individual rows of the complete truth table. Circuits have one output, all binary Boolean gates, free constants and free wire signs.

**A constant-flat distance bound.** If $g$ is constant on a flat of dimension $d+r$, it differs from $f$ on at least $2^r$ rows. Partition the flat into $2^r$ parallel $`d`$-flats and choose one row of the opposite color in each. The affine embedding ensures these are distinct ambient rows. Thus every $g$ with $\mathrm{dist}(f,g)\lt 2^r$ is an affine disperser at dimension $d+r$.

**More points per slice.** When $r\ge1$, the lower bound strengthens to $(d+2)2^{r-1}$. In any $`(d+1)`$-flat, each color class of $f$ must affinely span the whole flat. Otherwise that class lies in an affine hyperplane, whose parallel complementary hyperplane is a monochromatic $`d`$-flat. A spanning set in dimension $d+1$ needs at least $d+2$ points. Apply this to all $2^{r-1}$ parallel $`(d+1)`$-flats in the original flat. For $r=1$ and $d\ge2$, this count is sharp. In dimension $m=d+1$, color $`0,e_1,\ldots,e_m`$ one color and everything else the other. The second class contains the all-ones vector and its $m$ immediate neighbors. Each class consequently spans the ambient space and meets both sides of every hyperplane.

**Circuit consequence.** The proof of Theorem 4.1 in ECCC TR26-260, revision 1, gives a deterministic polynomial-time procedure that takes a circuit with $g\lt 4n-10k$ gates and returns a constant affine flat of dimension at least $k$. This structural step depends only on the supplied circuit. Reduce the returned basis to $k$ basis vectors to get exactly that dimension. At $k=d+r$, the preceding bounds therefore apply to every such circuit. Every function within the corresponding strict Hamming radius of $f$ requires at least $4n-10(d+r)$ gates. [Revision 1, Lemma 4.2 and proof of Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

**Li's explicit center.** Li's Corollary 7.14 supplies an explicit one-bit affine extractor $`F_n`$ with any fixed error $\varepsilon\lt 1/2$ at every entropy $`k\ge c_\varepsilon\log_2 n`$. It has at least $\lceil(1/2-\varepsilon)2^k\rceil$ points of each color on each $`k`$-flat. Hence every circuit of size below $4n-10k$ disagrees with $`F_n`$ on at least that many rows. With $\varepsilon=1/4$ and $k\ge2$, the open radius is $2^{k-2}$. For any integer edit budget $R$ choose $k$ at least both the integer entropy threshold and $`2+\lceil\log_2(R+1)\rceil`$, provided $k\le n$. In particular, arbitrary polynomially many edits preserve $4n-O(\log n)$ hardness on this center. [Li, Corollary 7.14](https://eccc.weizmann.ac.il/report/2023/023/download/)

The cslib-frontier constant-flat theorem also gives these existence and Hamming-distance bounds with $9k$ in place of $10k$ in its binary cost model. The account above attributes the polynomial-time flat construction to the paper. The companion upstream audit describes the separately checked Lean refuter and the scope of its resource estimates. [Upstream constant-flat theorem](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L170-L192)

**Finding individual disagreements.** First run the circuit algorithm to obtain its flat, then use its affine basis to enumerate points. For an explicit dimension-$`d`$ disperser, process the returned $`(d+r)`$-flat one $`d`$-flat at a time. Each group contains a disagreement and costs at most $2^d$ polynomial-time point evaluations. This gives deterministic delay $\mathrm{poly}(n,2^d)$ between successive distinct reported counterexamples, including the first after computing the flat. Using $`(d+1)`$-slices gives the same delay bound and at least $d+2$ outputs per slice. For Li's center a fixed fraction of every slice of dimension at least its entropy threshold is reportable. This algorithm provides witnesses against the explicit center. The distance conclusion for arbitrary edited tables follows by counting even when their edit locations are unknown.

**Disjoint constant flats.** More generally, if a circuit is constant on $L$ disjoint $`k`$-flats and the center has at least $M$ points of each color on every $`k`$-flat, the circuit has at least $LM$ errors. The constant may differ among the flats. For example, fix $t$ coordinates in all possible ways. If $g\lt 4(n-t)-10k$, each of the $2^t$ restricted circuits supplies a flat, so $L\ge2^t$. A direct adaptive improvement fixes a primary feeding a bottom gate at each step. After removing dead and degenerate gates, fixing either input value makes this gate unary or constant and saves one gate in each child. A zero-gate node can split on any available primary. After $t$ splits the gate count in each leaf is at most $\max(0,g-t)$. Thus the same $L\ge2^t$ follows if $`4(n-t)-10k\gt 0`$ and $g\lt 4n-3t-10k$. The leaves are disjoint coordinate flats even when the choice of primary varies between branches. The companion error-amplification note uses additional gate deletions to improve this last estimate.

**Formal scope.** The accompanying Lean file verifies the $2^r$ edit bound using the repository's actual affine embeddings and global Hamming distance. It verifies the count-based bound for individual flats and the sum over disjoint flats. The $3n+1-4(d+r)$ circuit consequence uses the repository's proved circuit theorem. The $4n-10k$ composition takes the constant-flat circuit statement as an explicit theorem argument. The affine-spanning refinement and the algorithmic running times above are paper arguments. Li's construction and the cited circuit algorithm are external results.

<a id="record-erroramplification"></a>

### 7.3  How many errors must a circuit below the four-n bound make?

Fix Xin Li's explicit one-bit affine extractor with constant statistical error
$\varepsilon\lt 1/2$, and write $\beta=1/2-\varepsilon$. For a suitable constant
$`c_\varepsilon`$, this one function $`F_n`$ has at least $\beta 2^k$ of each
color on every affine $`k`$-flat whenever $`k\ge c_\varepsilon\log_2 n`$. In the
following result the sole circuit-theoretic input from the November 2026
preprint is its polynomial-time construction of a constant $`k`$-flat for a
circuit of size less than $4m-10k$ on $m$ inputs. The proof of its Theorem
4.1 constructs this flat before it evaluates the target function. The new
counting argument uses that statement at leaves of a branching tree.
[Li, Corollary 7.14](https://eccc.weizmann.ac.il/report/2023/023/download/#page=38) ·
[Mishra and Santhanam, revision 1, proof of Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/#page=26)


<a id="record-erroramplification--disjoint-constant-flats"></a>

#### Disjoint constant flats

Let $L(0)=L(1)=L(2)=1$, and set $L(B)=L(B-2)+L(B-3)$ for integers $B\ge3$.
If a full binary basis circuit $C$ on $n$ inputs has $g$ gates, then the
following two inequalities suffice to find $L(B)$ disjoint affine $`k`$-flats
on each of which $C$ is constant:

```math
g+B\lt 4n-10k,\qquad n\ge k+1+\lceil B/2\rceil.
```

The bits on different flats can differ. Any function whose color densities
on each such flat are at least $\beta$ therefore differs from $C$ on at least
$`L(B)\,\lceil\beta 2^k\rceil`$ addresses.

For existence, the identical induction with the cslib-frontier base theorem
replaces $10k$ by $9k$ throughout, in the binary cost convention that gives
free polarity and constants. The coefficient of $n$ and the logarithmic
exponent in the final asymptotic comparison are the same.
[Upstream constant-flat theorem](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L170-L192)

**Proof.** For $B\lt 3$, find one flat by the cited circuit theorem. For larger
$B$, remove constant, unary and unused gates and propagate wire negations
into successor truth tables. A zero-gate circuit, or a circuit whose only
gate is the output, is constant on some affine flat of dimension at least
$n-1$. A literal can be fixed, a parity can be fixed, and an AND-type gate
on two literals can have a canalizing input fixed. Partition this flat into
$2^{n-1-k}$ disjoint $`k`$-flats after restricting to dimension $n-1$ if needed.
This suffices since a binary recursion that spends at least two units at
every internal node has at most $2^{\lfloor B/2\rfloor}$ leaves.

Otherwise pick a bottom gate on two distinct primary inputs with an outgoing
edge. It is XOR-type or AND-type. For an XOR-type gate, split on its affine
output. In each hyperplane substitute one input by the other or its
complement. Both the gate and a successor are removed because the successor
now has a constant input. Other uses of the eliminated input need only a
literal substitution, available at zero cost in this basis. For an AND-type
gate, split on either of its two inputs. At the absorbing value the gate
becomes constant, so the gate and one successor are removed. At the other
value the gate becomes unary, so at least one gate is removed. These are
two disjoint affine hyperplanes, and every further affine restriction in
one of their coordinate systems is affine in the original variables.

The first child thus has at most $g-2$ gates and receives budget $B-2$.
The other has at most $g-1$ gates and receives $B-3$. In either case the new
gate count plus the new budget is at most $g+B-4\lt 4(n-1)-10k$. The dimension
condition persists since each budget fell by at least two. Induction gives
$L(B-2)+L(B-3)$ disjoint constant flats. A circuit with more than one gate
that simplifies to a literal or to a single gate uses the earlier terminal
case. This closes the induction.

Each path has at most $\lfloor B/2\rfloor$ splits. Descending depth first
and using the preprint's polynomial-time flat construction incurs
polynomial overhead in $n$ per emitted flat for the circuits considered here.
Enumerate its $2^k$ points and test $`F_n`$ to list the errors. At
$`k=\lceil c_\varepsilon\log_2 n\rceil`$ this gives polynomial delay, including
the wait for the first error. The total running time necessarily depends on
the number of outputs.


<a id="record-erroramplification--quantitative-consequence"></a>

#### Quantitative consequence

Let $\rho=1.324717957\ldots$ be the positive real root greater than one of
$\rho^3=\rho+1$. Since $\rho^{-2}+\rho^{-3}=1$, induction gives
$L(B)\ge\rho^{B-2}$. Its logarithmic rate is $`\log_2\rho=0.405685\ldots`$.
For any fixed $0\lt \delta\lt 2$, put $`k=\lceil c_\varepsilon\log_2 n\rceil`$ and
$B=\lfloor\delta n\rfloor-10k-1$. For sufficiently large $n$, these
parameters satisfy the two hypotheses for every $g\le (4-\delta)n$. Thus

```math
\mathrm{dist}_{\rm Ham}(C,F_n)
\ \ge\ 2^{\,(\log_2\rho)\delta n-O_\varepsilon(\log n)}.
```

This is an **absolute number** of incorrect truth-table entries. It gives a
single explicit center whose indicated Hamming ball avoids all circuits of
the stated size. For example, every circuit of at most $3n$ gates differs
from this center on at least $2^{0.40568n-O(\log n)}$ entries.
The result strengthens the error guarantee available from a single terminal
flat while keeping the zero-error leading constant in the cited preprint.
It does not give a reduction from SAT to ordinary MCSP. The branching theorem
above is a paper argument.

<a id="record-signedpromises"></a>

### 7.4  Which overlapping promises preserve an affine flat?

A forest of signed pair promises admits an exact, constructive linear-time calculation of the largest affine flat inside it. A center shared by three compatible bottom AND gates also gives a locally profitable gate elimination. These results specify when sharing helps and how to measure it. Whether a profitable configuration must occur frequently enough in every small circuit computing an affine disperser remains open.


<a id="record-signedpromises--the-target-and-the-formalization-gap"></a>

#### The target and the formalization gap

Mishra and Santhanam's revision 1 states $g\ge4n-10d$ for full-binary-basis circuits computing a dimension-$`d`$ affine disperser. Combining it with Li's explicit dimension-$`O(\log n)`$ disperser gives $4n-O(\log n)$. The result is a preprint. It concerns explicit circuit lower bounds, a separate problem from the NP-hardness of ordinary scalar MCSP. [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

The repository's <code>AffineEmb</code> and <code>AffineDisperser</code> definitions directly support the argument. Its <code>SemiCircuit</code> gives an affine form for each wire, independence of the XOR equations in the whole wire space, and a core circuit. Its <code>ValidOn</code> requires correctness only on the prescribed variety. The paper instead keeps a list of independent parameter coordinates, an invertible coefficient matrix on declared auxiliary variables, an injective affine map back to original inputs, and correctness on the current promise. A formal port must maintain these data or derive them as further invariants. For example, a valid <code>SemiCircuit 1 2 0 0</code> can use two copies of the same input as its two wires. It has <code>netV = 2</code> and the wire pair never takes the value $(0,1)$. The accompanying Lean module checks this example using the original definitions. This is a difference in representation, with no contradiction in the repository theorem. [Pinned definitions in WeightedQuadElim](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/main/McspLean/WeightedQuadElim.lean)


<a id="record-signedpromises--exact-signed-forest-geometry"></a>

#### Exact signed-forest geometry

Vertices are binary parameters. An edge $uv$ with forbidden signs $(a,b)$ rules out $`x_u=a,\ x_v=b`$ simultaneously. Each edge is a width-two clause. Frankl, Gryaznov and Talebanfard proved a general theorem identifying the maximum affine-flat dimension of a 2-CNF solution set with its projection, VC and pairwise-universality dimensions. The forest calculation below gives a direct implementation with an affine witness and identifies the gate polarities involved. [Frankl, Gryaznov and Talebanfard, Theorem 19](https://doi.org/10.4230/LIPIcs.ITCS.2022.72)

**One edge.** A flat avoids a forbidden pair exactly when at least one of the following holds throughout the flat.

- Its first bit always avoids $a$.
- Its second bit always avoids $b$.
- Its two bits satisfy $`x_u\oplus x_v=1\oplus a\oplus b`$.

For the nontrivial direction, if both coordinates attain their forbidden values, the projected flat contains the two corners $(a,1-b),(1-a,b)$. If it also contained $(1-a,1-b)$, the XOR of those three corners would be the forbidden corner. Affine flats over the binary field are closed under this ternary operation. So the flat is on the stated parity line. This also explains why the third resolution $`x_u=x_v+1`$ is already necessary in the paper's Case 2.

**Forest algorithm.** Label each vertex fixed zero, fixed one, or free. Both ends of a fixed–fixed edge must avoid jointly taking the forbidden pair. At a fixed–free edge the fixed end must avoid its forbidden value. A free–free edge imposes the parity above. In a forest these parity constraints are always consistent. Each component of the graph induced by free vertices contributes one independent parameter, with all its coordinates copies or complements of that parameter. Different components can be chosen independently.

Conversely, start with any feasible affine flat and mark its genuinely variable coordinates free. The one-edge result shows that each connected component of free vertices depends on at most one independent bit. The fixed–fixed and fixed–free rules hold. The optimum dimension is therefore the maximum over feasible vertex labels of

```math
\#\{\text{free vertices}\}-\#\{\text{free–free edges}\}.
```

Root each tree and let $`D_v(s)`$ be the optimum score below $v$ when its state is $`s\in\{0,1,*\}`$. For each child $w$, maximize over its compatible states $s'$:

```math
D_v(s)=\mathbf1_{s=*}+\sum_w\max_{s'}\bigl(D_w(s')-\mathbf1_{s=s'=*}\bigr).
```

The independent contributions from the root optima add. Keeping the maximizing state gives a witness. Give each free component a fresh input bit and propagate phases according to its edge parities. There are three states and bounded work per edge, so both optimization and reconstruction take linear time in the forest. If cycles are permitted the free-edge phases must also have zero XOR around each cycle.

**Stars and unrestricted graphs.** If the $p+q\ge1$ edges of a star forbid center zero on $p$ edges and center one on $q$ edges, the exact maximum dimension on its center and leaves is $\max(p,q,1)$. Fixing the center in either direction leaves $q$ or $p$ leaves free. With variable center, each leaf must be constant or a literal of the center, so the dimension is at most one. A two-leaf star of opposing polarities preserves only one dimension on its three vertices. Sharing an unsigned center preserves two. For an arbitrary unsigned graph with every edge forbidding $(1,1)$, the answer is its independence number $\alpha(G)$. An independent set is free on the flat fixing all other bits to zero. Every $`k`$-flat has $k$ coordinates on which its projection is surjective by the pivot-column criterion, and these coordinates must be independent. This shows why a general exact dimension calculation already contains the maximum-independent-set problem.


<a id="record-signedpromises--gate-savings-and-their-hypotheses"></a>

#### Gate savings and their hypotheses

Suppose $r$ distinct nonoutput bottom AND-type gates in the ordinary acyclic core have the same unpaired parameter as a compatible absorbing literal. All of their inputs are parameters, and each of these gates has a child. Fix the shared parameter at its absorbing value. The $r$ gates become constants. Every distinct child becomes unary or constant, so can be rerouted and removed. The sets of bottom gates and children are disjoint, and fan-in two implies at least $\lceil r/2\rceil$ distinct children. The guaranteed gate saving is

```math
r+\lceil r/2\rceil.
```

One free dimension was spent. For $r\ge3$ the saving is at least five. The existing potential also loses the six units on the fixed unpaired parameter. A reroute to a parameter literal can only target a parameter that was already read. With the other pair counts unchanged, this operation therefore gains at least $r+\lceil r/2\rceil-4$ units of surplus above the paper's ten-unit target. Two bottom gates with distinct children give four gate removals, only tying that target.

More generally, if fixing $\tau$ previously read, unpaired coordinates directly to constants kills $b$ such bottom gates, and $h$ is the count of their distinct children, then this block's surplus is at least $b+h-4\tau$. An abstract affine flat in a signed forest need not be obtainable using just those $\tau$ constant substitutions. Charging a general affine restriction at this same gate cost would require an additional circuit rewrite. The local surplus also requires a frequency theorem before it could increase the unconditional coefficient four.


<a id="record-signedpromises--the-rarity-assertion"></a>

#### The rarity assertion

Let $u$ count unpaired parameters with zero children in the paper's model. Count a parameter only while it survives. In the actual prescribed reductions, a previously unpaired zero-degree parameter cannot be chosen for an exchange, because the exchanged parameter appears in an equation. Case 4 pairs only inputs of the chosen gate. Cases 1–3 restrict a paired coordinate, and the additional unpaired fix in Case 5 concerns a gate input. Gate and equation deletions reroute only to constants or to an already-occurring literal. Moving an affine gate into the system also preserves the absence of an unread coordinate. Thus a previously unpaired unused coordinate survives unused. The new unused unpaired coordinate in Cases 1a, 2, 5a and 5b was paired before that whole case. These events therefore increase $u$ by at least one apiece. [Mishra and Santhanam, §§2.6–4.3](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

At every state $u\le m-2q\le a=m-q$. On a circuit computing the claimed disperser the alternative termination with a monochromatic $`d`$-flat is impossible while $`a\gt d`$, so the run reaches $a\le d$. Consequently the number of these rare events **combined** is at most $d$. The designated output is excluded from the paper's definition of a child. At a nonterminal state with an ordinary gate output, a set of $d$ unread unpaired coordinates would already give a constant $`d`$-flat by fixing every other parameter to zero. A parameter used directly as the designated output must be handled by the paper's separate terminal test.

If a proposed new potential loses at most a constant $B$ beyond its nominal guarantee on each such event, the added loss is at most $Bd$. A frequency bound alone does not bound a high-fan-out reroute's effect on a potential that counts many neighboring configurations. Such a potential needs its own deficit bound. The tight pair-creation and two-child-release estimates still apply.


<a id="record-signedpromises--verification-boundary"></a>

#### Verification boundary

<code>PairPromiseGeometry.lean</code> imports the project's real definitions. It proves the single-edge trichotomy, variable-center signed-star classification and dimension bound, construction of a flat on independent coordinates, and a semantic contradiction to affine dispersion on ignored coordinates. It also checks the duplicate-wire example and the elementary gate arithmetic for three or more children-bearing bottom gates. Lean's standard axiom audit passed. The dynamic program, the full sequence of paper reductions, and the syntactic local star gate rewrite are justified above on paper. They are outside this Lean module.

Run <code>python verify_signed_forests.py</code> for an independent finite check. For every signed forest on one through five labeled vertices the program enumerates all binary affine flats, compares the optimum dimension, and verifies injectivity and satisfaction for every row in the reconstructed witness. It passed all 41,157 instances. Among the 39,801 five-vertex instances, the counts at maximum dimensions one through five are $(1920,21600,15520,760,1)$, respectively.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Quadratic varieties, finite witnesses and explicit extraction, page 5](06-quadratic-varieties/page-5.md) · [Contents](../README.md) · [Verification ledger](../verification.md) · [Related Lean work: the joshlf/pnp project, page 1 →](08-joshlf-pnp/page-1.md)

<!-- navigation:end -->
