<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 2 · [What the later proofs settle →](../09-current-results.md)

# Part 8. What joshlf/pnp contributes

<!-- navigation:end -->

<a id="pnp-taggedrange--running-the-code"></a>

#### Running the code

Keep **tagged_range.py**, **b2_range.py** and **pad_mcsp.py** together. Example commands in that directory are

```text
python tagged_range.py
python tagged_range.py generate 00100
python tagged_range.py forward "10 0 1010"
python tagged_range.py reverse 001010
```

The last three commands print **001010**, **001010**, and **10 0 1010**, respectively. The command-line MCSP format writes arity and budget as binary numerals separated by spaces from the literal truth table. The generator uses only binary strings.

The offline test exhausts all 2,047 seeds and all 4,095 candidate outputs through length 11, including the empty target, every invalid tag and every untagged length in that interval. It checks all 16,384 native one-gate payloads at $m=6$ against an independent circuit-range enumerator, obtaining 164 distinct tables with tag one. A separate example exercises tag two. The reductions are checked on every source table of arity at most three at multiple budgets, and an actual padded seed for the two-input AND verifies the row convention across both modules.

<a id="pnp-linearpadding"></a>

### 8.10  A linear-length reduction to the direct range family

Let `T` be an ordinary scalar truth table on `n` bits, `N=2^n`, and let `s≥0` be its MCSP budget. In the full binary basis with free signed or constant output, choose

```text
m = n + 4   for n ≥ 64
m = n + 7   for 0 ≤ n < 64
G = min(s, floor(2^m / (8m)))
```

Repeat `T` in consecutive blocks to form the length-`M=2^m` table `T′`. Then `T` has circuit size at most `s` exactly when `T′` is in the image of the direct generator for `(m,G)`. The target table has at most **128N bits at every arity**, and **16N bits for n≥64**. A reducer may choose an even smaller qualifying `m≥max(n,2)` after clipping the budget. These bounds apply to the explicit table and binary parameters supplied to the fixed uniform generator family. Serializing a full evaluator circuit has a separate, polynomial size bound. [Target circuit and output convention](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L152-L169)


<a id="pnp-linearpadding--why-clipping-the-budget-is-exact"></a>

#### Why clipping the budget is exact

Adjoining dummy inputs preserves the minimum gate count. A base circuit can use the same wires. Conversely, fix every dummy to zero and work through the padded circuit in topological order. Each wire becomes a constant or a signed surviving wire, or the result of one gate with signs absorbed into its four-entry truth table. Constant and one-variable operations reduce to a constant or a signed alias. This produces at most the original number of gates, including the cases of zero gates and signed or constant output. With the real input bits in the low-order positions of the row address, adjoining the high dummy bits gives exactly the repeated string. [Gate semantics](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L153-L176) · [Output evaluation and size](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L215-L230)

It suffices to show that **every** base table has a circuit of size at most `floor(2^m/(8m))`. Consequently all inputs whose original budget exceeds the cap are YES, and clipping preserves YES at the cap. The other budgets pass through unchanged. The direct range characterization then proves the stated equivalence.


<a id="pnp-linearpadding--explicit-synthesis-for-every-n64"></a>

#### Explicit synthesis for every n≥64

The construction is a block form of classical Lupanov synthesis. We give the constants because the reduction uses a numerical threshold. All logarithms here are binary. Let `k=⌈log(n²)⌉`, `D=2^k`, `H=N/D`, `t=n−⌈log(n⁴)⌉` and `g=⌈D/t⌉`. Use the low `k` bits for `D` minterms and the high `n−k` bits for `H` minterms. Here `k≤n`. An indicator of a partial assignment can be extended by one literal in one full-basis gate. Thus the two binary trees of minterms together use at most `2D+2H` gates. Negated and constant inputs to Boolean combinations can be carried as aliases and absorbed into gate operations. [Lupanov's original circuit synthesis paper](https://radiophysics.unn.ru/issues/1958/1/120)

Partition the low minterms into `g` groups of at most `t` terms. Construct all subset unions within each group in at most `2^t` gates by extending a smaller union by one term. For one high assignment, the input table specifies one of those unions in each group. At most `g−1` OR gates join them. AND the result with the high assignment's indicator, then OR over the `H` high assignments. The computed function is exactly `T`. The gate count is at most

```text
2D + 2H + g·2^t + H(g−1) + H + (H−1)
≤ N/t + 4H + 2D + g·2^t.
```

For `n≥64`, we have `n²≤D<2n²`, `2^t≤N/n⁴` and `t≥3n/5`. For the last inequality, `4 log₂ n + 1 ≤ 2n/5` at 64, and the right-hand side increases faster thereafter. Hence `g≤4n`. Each of `4H`, `2D` and `g·2^t` is at most `N/(16n)`. For the middle term use `64n³≤2^n`, which holds at 64 and persists since `(1+1/n)³<2`. Thus the circuit size satisfies

```text
C(T) ≤ (5/3 + 3/16)N/n = 89N/(48n) ≤ 2N/(n+4).
```

The last inequality already holds for `n≥51`. Since circuit size is integral, this proves the desired bound `floor(2^(n+4)/(8(n+4)))`.


<a id="pnp-linearpadding--four-extra-inputs-are-necessary-for-this-repeated-table-transformation"></a>

#### Four extra inputs are necessary for this repeated-table transformation

For every `n≥64`, any reduction that **always** represents the original table by copies on additional inputs and sends every input to a legal direct-generator instance needs at least four extra inputs on some YES instance of that arity. This applies even when the reducer chooses the target budget and the number of copies separately for each table. It uses the exact minimum-size preservation above.

Let `G=floor(N/(n+3))` and `B=n+G`. Count the functions computable with at most `G` gates by trimming any representing circuit to the gates on which its output depends. For a trimmed circuit of `j≥1` gates, start at its output gate, number gates on first visit, and traverse the two input slots of each gate depth first in left-to-right order. Give each gate its four-bit operator label. Each of the `2j` slots has a flag for discovering a fresh gate. Exactly `j−1` slots discover the other gates, leaving only `j+1` indices identifying a primary input or an already numbered gate. Each index has at most `n+j≤B` choices. These data and one output-polarity bit reconstruct a labeled directed circuit. The traversal may encode gate sharing by references to previously numbered nodes. Allowing extra invalid descriptions gives the upper bound `2·16^j·2^(2j)·B^(j+1)=2B(64B)^j`. The zero-gate case contributes at most `2n+2` functions, including the two constants.

Summing over `j=0,…,G` gives at most `2(B+1)(G+1)(64B)^G` functions. For `n≥64`, both `n` and `G` are at most `N/64`, so `B≤N/32`. The base-two logarithm of the count is at most

```text
1 + 2n + (n+1)G ≤ 1 + 2n + (n+1)N/(n+3) < N.
```

The final strict inequality follows from `(1+2n)(n+3)<2N`, for example using `64n³≤N` from the synthesis proof. Hence at least one table `T` needs more than `G` gates. Give it the sufficiently large source budget `s=3(N−1)`, which suffices by a multiplexer tree. This is a YES instance. At any padded arity `n≤m≤n+3`, the target's admissible budget is at most `floor(2^(n+3)/(8(n+3)))=G`, since `2^m/m` increases for `m≥2`. Every repetition of this particular table still needs more than `G` gates, so such an output would be NO. Together with the upper bound, the least worst-case number of extra inputs in this class of transformations is exactly four at every arity `n≥64`. A reduction that substitutes another table on easy YES inputs has different hypotheses.


<a id="pnp-linearpadding--all-smaller-arities"></a>

#### All smaller arities

For `n=0,1`, every function is a free constant or signed input. The following constructions cover `2≤n<64`.

| Input arity | Construction and integer bound U |
|---|---|
| 2 through 14 | Set `H=N/4`. Each selected two-bit cofactor costs at most one gate. There are at most `min(H,16)` different such functions. A binary tree of three-gate multiplexers selects by the high bits, giving `U=3(H−1)+min(H,16)`. |
| 15 through 32 | Set `D=8` and `H=N/D`. Precompute all `2^D` low functions using at most `3(D−1)` gates apiece. A high-bit selector adds `3(H−1)`, giving `U=3(H−1)+3(D−1)2^D`. |
| 33 through 63 | The same construction with `D=16` gives the same formula for `U`. |

Each multiplexer uses `(¬b∧v₀)∨(b∧v₁)`, including cofactors that are literals or constants. In the three ranges the maximum of `(n+7)U/N` is respectively `258321/16384` at 14, `62814106251/4294967296` at 32, and `121056757983925370670/9223372036854775808` at 63. All are below 16. The accompanying `check_linear_padding.py` verifies every small-arity inequality using integers. This gives `C(T)≤floor(2^(n+7)/(8(n+7)))` throughout the prefix. The large-arity result follows from the symbolic argument.

The reducer compares the encoded budget to the cap and writes at most 128 copies of the table. An arbitrarily long binary budget takes linear time in its encoding length to read. The padded budget fits in `O(log N)` bits. If the language treats malformed encodings as NO instances, one fixed legal NO output is the two-input AND table `0001` with `G=0`. The reduction identifies an indexed range-membership problem equivalent to MCSP. Finding a missing output is a different search task.

<a id="pnp-quadaffinebridge"></a>

### 8.11  A quadratic extractor gives a robust $4n$ circuit bound

Let $`h,f:\mathbb F_2^n\to\{0,1\}`$, and let $0\le d\le n$. Suppose `QuadExtractor K s b h`, that $f$ differs from $h$ on fewer than $b$ truth-table rows, and that

```math
n-d\le 2K,\qquad s\le 2^d.
```

Then $f$ takes both values on every affine $`d`$-flat. Every ordinary full-binary-basis circuit with $g$ gates computing $f$ therefore satisfies

```math
\boxed{\quad 4n\le g+9d.\quad}
```

For $1\le s\le 2^n$, one may take $`d=\max\{n-2K,\lceil\log_2s\rceil\}`$. In particular, the repository's choice $K=3n$ and any actual extractor threshold $s=\Theta(n^3)$ give $`g\ge 4n-27\log_2 n-O(1)`$ throughout the open ball of radius $b$. There is no rounding assumption on $s$ or power-of-two assumption on $n$. [Repository's quadratic extractor and Hamming definitions](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L553-L586) · [Upstream circuit lower bound](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L150-L169)


<a id="pnp-quadaffinebridge--an-exact-equation-count-for-a-flat"></a>

#### An exact equation count for a flat

Fix an injective affine parametrization $`\phi:\mathbb F_2^d\to\mathbb F_2^n`$. Put $a=\phi(0)$ and $L(y)=\phi(y)+a$. The repository's ternary-XOR identity, evaluated at $(y,z,0)$, gives $L(y+z)=L(y)+L(z)$. Injectivity makes the $d$ vectors $`L(e_i)`$ independent. Extend these to an ambient basis. If $c=n-d$, let $`\lambda_1,\ldots,\lambda_c`$ be the coordinate functionals for the added basis vectors. The $c$ checks $`u_j(x)=\lambda_j(x)+\lambda_j(a)`$ vanish jointly exactly on $a+\mathrm{im}L$. Their `AffForm` masks in the original coordinates are $`(\lambda_j(e_i))_{i\lt n}`$ and their biases are $`\lambda_j(a)`$. The image has exactly $2^d$ points. [Local affine embedding](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/AffineMaps.lean#L437-L447) · [Affine forms and evaluation](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/ParamSpaceElim.lean#L66-L80)

Pair consecutive checks $u,v$ and use one quadratic $u+v+uv$ per pair. This is their Boolean OR, which vanishes precisely when both checks vanish. Encode an unpaired final check as an affine polynomial with zero quadratic part. The resulting list has $\lceil c/2\rceil$ equations and exactly the flat as its common zero set. The repository represents these operations as `QuadPoly.ofOp2Aff Op2.orOp` and `QuadPoly.ofAff`. [Quadratic representation](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean#L387-L409) · [Evaluation and common-zero-set semantics](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean#L484-L519)

The equation count is optimal for representing this particular flat exactly on the original variables. If $`P_1,\ldots,P_t`$ define it, then its indicator on Boolean inputs is $`\prod_{j=1}^t(1+P_j)`$ and has multilinear degree at most $2t$. In affine coordinates taking the flat to $`x_1=\cdots=x_c=0`$, its indicator is $`\prod_{i=1}^c(1+x_i)`$. This has degree exactly $c$, including degree zero for the whole cube. An affine substitution cannot increase degree, and applying its inverse gives equality for invertible substitutions. Thus $c\le2t$. This establishes the precise equation budget for the flat representation. Other arguments for affine dispersal at a smaller budget would require a different implication.


<a id="pnp-quadaffinebridge--from-row-changes-to-gates"></a>

#### From row changes to gates

The hypothesis gives at least $b$ points of each color on that common zero set. Changing $r\lt b$ rows globally leaves at least $b-r$ points of each original color in the flat. Pulling back any two points of opposite colors through $\phi$ gives the exact local `AffineDisperser d f` predicate. Equivalently, one can first apply the repository's proved `quadDisperser_of_hammingDist_lt` and then use the quadratic description of the flat. [Hamming lemma](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L568-L586) · [Local affine disperser predicate](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/ParamSpaceElim.lean#L505-L514)

In cslib-frontier, `four_mul_le_cost_add` gives $4n\le\mathrm{binaryCost}(C)+9d$ for every circuit computing a dimension-$`d`$ affine disperser. To apply it to the MCSP repository's circuit model, copy the $g$ gate truth tables and their earlier wire references in order. Each copied gate contributes at most one unit of binary cost. A constant or signed output can be realized for zero binary cost. Evaluation is preserved gate by gate. This gives the displayed inequality for $g$. [Upstream disperser predicate](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Foundations/Combinatorics/AffineDisperser/Basic.lean#L55-L65) · [Upstream gate costs](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/SemiCircuit/OfCircuit.lean#L76-L101) · [Local circuit model](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L152-L169)

The companion `QuadAffineBridge.lean` checks the pairing construction, its exact length, its zero-set semantics, its exact $2^d$ cardinality for a supplied defining list and the resulting Hamming-robust nonconstancy on that chart. It passes Lean 4.36.0 with warnings as errors against the pinned MCSP checkout. Producing the defining list for every chart by basis extension, proving the equation-count lower bound, and transferring the circuit between libraries are mathematical proofs in this note. The two pinned developments separately contain the Hamming lemma and the four-$`n`$ lower bound.

For an explicit hard center this implication still requires a uniform point evaluator satisfying the stated variety-extractor bounds. If an existence theorem delivers a larger threshold such as `extractorThreshold n s j`, its delivered threshold is the argument of the logarithm. [Repository existential radius and threshold](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L16158-L16166)

<a id="pnp-livedisperserbarrier"></a>

### 8.12  Padding the local potential witnesses inside a disperser

Merely requiring the ambient function to disperse at logarithmic dimension, and the current state to satisfy `a>d`, still leaves the leading coefficient of the upstream degree-weight argument at most four. The following is a paper proof extending the upstream Lean result under the precise hypotheses below. [Upstream soundness definition](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L112-L175)

**Hypotheses.** Fix rational `ce,c,w_init` and functions `w,bp` of the gate/equation bidegrees in `stratifiedPotential`. Require the original initialization inequality and its separate inequalities for **every** syntactically eligible listed move on **every** valid live state of a logarithmic-dimensional affine disperser. The state model allows unused gates and inputs, and validity has the meaning in the source. The proof needs these inequalities for the particular families constructed below, which have dimensions `D=O(log N)`. Under these hypotheses, `c−w_init≤4`. [State validity](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperserCore/State.lean#L156-L177)

**Padding lemma.** Let `H(y)` be a dimension-`d₀` disperser on `m` bits. On `r+m` bits, set `F(x,y)=H(y)`. The projection of any affine flat of dimension `d₀+r` onto the `y` coordinates has dimension at least `d₀`, since its kernel has dimension at most `r`. Hence `F` disperses at dimension `D=d₀+r`. Choose `m` large and `d₀=O(log m)` with `m>d₀+4`. Such `H` exist by counting, or by Li's construction. [Existence by counting](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Foundations/Combinatorics/AffineDisperser/Basic.lean#L83-L111) · [Li's explicit construction](https://arxiv.org/abs/2303.06802)

Take either upstream witness state on `r=2` or `r=4` inputs. Adjoin a circuit for `H` on disjoint wires, choosing the latter's wire as the output. Use the identity parameter map on the new inputs and the old parameter map on the witness. This blockwise map preserves affinity and injectivity. The constraints and allowable assignments are products, and the output on every consistent assignment computes `F`. The new component has `m` parameters, zero equations and zero pairs. Its addition increases each state dimension by `m`, so every displayed state is live. A witnessed move uses only old nodes, and no new wire reads an old parameter, gate or equation. Thus every counted bidegree, gate deletion and pair change in the witness is preserved. The new component adds the same constant to the potential on both sides of each transition. The global premises excluding degenerate pairs and shared children persist because every pair belongs to the old component. The output condition on the paired endpoint holds because the output wire belongs to the new component. Fresh identifiers may be renamed without changing any count. [Two-input move](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L351-L391) · [Four-input moves and their counts](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L471-L551)

Write `W=w(2,0)`, `B=bp(1,0,1,0)` and `E=bp(0,1,1,0)`. The padded two-input pair-creation transition yields `c+B≤2W+2`. The padded four-input transitions give `ce+E≤B+1` and `W≤E+1+ce`. Hence `W≤B+2` and `c≤W+4`. These are exactly the local inequalities needed for the leading coefficient.

**Initialization needs its own argument.** Arbitrarily padding the two-input initialization inequality could introduce slack from the added component. Instead take a circuit for `H` alone and replace every use of input `yᵢ` by the gate `uᵢ=yᵢ∧yᵢ`. Add a second distinct gate `vᵢ=yᵢ∧yᵢ` for every `i`. Topological wires may repeat and both AND labels have binary cost one. Each input now has exactly two distinct gate children and no equation children. The resulting initial circuit computes `H` with `a=m>d₀`, and the two sides of the initialization inequality are `#gates+mW` and `#gates+m·w_init`. Thus `W≤w_init`. Combining with the transitions gives `c−w_init≤4`. [Gate cost and conversion](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/SemiCircuit/OfCircuit.lean#L76-L101)

The padded circuits deliberately contain redundant components. In a run that enforces the paper's D2 cleanup, a dead non-output gate can be deleted first, and repeated cleanup removes the disconnected gadget. Requiring an initial minimum circuit, enforcing prescribed reachability, or asking for **one well-chosen move** among several available ones also changes the hypotheses. In particular, the four-input upstream proof inserts a pair directly into a valid state before its two transitions. A strategy-specific theorem would need to show that such states occur on its selected runs or find different witnesses. [Exact four-input state construction](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L485-L505) · [D2 cleanup in Mishra and Santhanam, revision 1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

<a id="pnp-upstreamfourn"></a>

### 8.13  The upstream Lean proof of the four-gate coefficient

The generic mathematical target of Phase 0 already has a public Lean proof. At commit `f0da4a6cdef9451d741655c6c17af4192c4f439c`, `cslib-community/cslib-frontier` proves that every scalar full-basis circuit computing a dimension-`d` affine disperser on `n` bits has binary gate cost at least `4n − 9d`. This improves the proposed `4n − 10d` conclusion by `d`. In `joshlf/pnp`, the scaling example concerns one constructed circuit, and the general use of its four-gate invariant requires a per-step hypothesis. The cslib-frontier theorem supplies an independent full proof. [Upstream lower bound, lines 150–169](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L150-L169) · [joshlf/pnp scope, lines 44–66](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L44-L66) · [Mishra and Santhanam, revision 1, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="pnp-upstreamfourn--the-statement-and-its-proof"></a>

#### The statement and its proof

`Cslib.Circuits.Boolean.AffineDisperser4n.four_mul_le_cost_add` takes a function `f`, evidence that `f` varies on every injective affine image of `d` bits, a circuit `C : Circuit (fullSignature 2 Bool) n 1`, and evidence that `C` computes `f`. Its conclusion is `4 * n ≤ C.program.cost binaryB2Cost + 9 * d`. The saturated natural-number subtraction formulation follows immediately. The structural converse says that any circuit with `binaryCost + 9d < 4n` is constant on an injective affine image of dimension `d`. [Disperser definition, lines 55–65](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Foundations/Combinatorics/AffineDisperser/Basic.lean#L55-L65) · [Lower bound and monochromatic flat, lines 150–192](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L150-L192)

The difficult local step is proved. `State.Valid.exists_step` takes a valid state, the disperser property and `d < S.a`, and produces a valid next step. A well-founded induction then proves `9 * S.a ≤ S.W + 9 * d`. The constructor for an arbitrary input circuit proves initial validity, `a = n`, and `W ≤ binaryCost + 5n`. Here `W = s + 3q + 5I`, where `s` counts gates and equations, `q` counts signed pairs and `I` counts used unpaired parameters. In the opposite-bias paired subcase, deleting a consumer as well as the gate and the other constraint gives the extra deletion used for the improved coefficient of `d`. [Per-step induction, lines 286–335](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Step.lean#L286-L335) · [Weights and improvement, lines 23–39](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L23-L39) · [Induction and initialization, lines 78–147](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L78-L147)


<a id="pnp-upstreamfourn--translation-to-the-mcsp-repository"></a>

#### Translation to the MCSP repository

`binaryB2Cost` examines the four entries of the **operator's truth table**. A constant, projection or negated projection costs zero. Each of the eight AND-type operations, XOR and XNOR costs one. An AND whose two wires coincide still has operator cost one. The upstream library folds free operations into literals and proves that the resulting semicircuit size equals the program's binary cost. [Cost definition, lines 76–101](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/SemiCircuit/OfCircuit.lean#L76-L101) · [Conversion size, lines 403–411](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/SemiCircuit/OfCircuit.lean#L403-L411)

The MCSP project represents a circuit by `g` topologically ordered four-entry gates and an output that may be a constant or a signed wire. To transfer the inequality, append each gate in order with the same truth table and earlier wire references. Handle the final sign or constant with a zero-cost unary or constant operation. Induction on the gate index preserves its value, and the resulting program has binary cost at most `g`. The project's `AffineEmb` uses the ternary XOR identity, equivalent over the binary field to an affine map. Thus the arithmetic consequence in the project's model is `AffineDisperser d f → Circuit.SizeGe f (4*n - 9*d)`. The source review establishes the mathematical translation. An importable, checked adapter between the two Lean libraries is a remaining integration deliverable. [Local circuit and output, lines 152–169](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L152-L169) · [Local size predicate, lines 215–230](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L215-L230) · [Local embeddings](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/AffineMaps.lean#L437-L447) · [Local dispersers](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/ParamSpaceElim.lean#L505-L514)


<a id="pnp-upstreamfourn--the-degree-sensitive-potential-barrier"></a>

#### The degree-sensitive potential barrier

The upstream `stratifiedPotential` gives each gate weight one, each equation rational weight `ce`, each unpaired parameter arbitrary rational weight `w(dg,de)`, and each pair arbitrary rational weight `bp(dg₁,de₁,dg₂,de₂)`. Here `dg` and `de` count distinct gate and equation children. Its soundness predicate requires an initial bound for every valid equation-free, pair-free initial-shaped state and inequalities for **every** listed applicable move on valid states. These include moving an affine gate, fixing a pair endpoint in the equation system followed by unit deletion, pair creation, and the paired AND step. The soundness predicate quantifies over all computed functions. [Potential and soundness, lines 112–175](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L112-L175)

Under these hypotheses, the proved leading coefficient satisfies `c − w_init ≤ 4`. Equality forces `ce=1`, `w_init≥5`, and `c≥9`, among sharper endpoint constraints. The uniform choices `ce=1`, weight five on used parameters, pair weight three, `c=9` and `w_init=5` attain the bound. A parameter reweighting based solely on gate/equation degree under that universal step rule therefore cannot improve the coefficient or its nine-unit dimension loss at coefficient four. A reachability condition, a choice among moves, a multi-step inequality or information about the downstream circuit would change the hypothesis requiring proof. [Attaining the weights, lines 193–210](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L193-L210) · [Barrier and equality consequences, lines 598–624](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L598-L624)

The two concrete states used in the proof of the leading-coefficient bound clarify its quantifiers. Simplifying `fanout2State` gives `(x₀ ∧ x₁) ∧ (¬x₀ ∧ x₁) = 0`. In `farkasCycleState`, output one requires `x₂=x₃=1` and `x₁=0`. These force the shared XOR value to equal `x₀`, giving the single minterm `x₀ ∧ ¬x₁ ∧ x₂ ∧ x₃`. It is constant on the three-dimensional flat `x₀=0`. Neither whole example is a live initial-state disperser at `d<a` for its own arity. Whether the transition patterns can occur inside larger live circuits depends on how those circuits are used. [Two-bit witness, lines 351–365](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L351-L365) · [Four-bit witness, lines 471–489](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L471-L489)


<a id="pnp-upstreamfourn--uniform-families-and-the-executable-refuter"></a>

#### Uniform families and the executable refuter

Two separate unconditional theorems give languages in multitape Turing-machine `P` with lower bounds at every sufficiently large input length `N`. The first is `4N − 54N/(⌊log₂N⌋+1) − 9`. The stronger asymptotic result uses `Li.primeDisperserLanguage` and gives `4N − 19332N^(4/5)`. Xin Li's published optimal-entropy affine extractor supplies dimension `O(log N)` on paper. Formalizing that full parameter in this library is the target of open issue #4323. With such an instantiation, the generic theorem immediately gives `4N − O(log N)`. All of these are circuit lower bounds for families. They give no reduction from SAT to explicit total MCSP. [Uniform corollaries, lines 675–742](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Corollary.lean#L675-L742) · [Li's extractor paper](https://arxiv.org/abs/2303.06802) · [Open formalization issue #4323](https://github.com/cslib-community/cslib-frontier/issues/4323)

For an undersized supplied circuit and any dimension-`d` affine disperser, the executable `refute` returns an input on which they disagree. The initial loop measure is exactly `5n+7·binaryCost` and the number of successful loop steps is at most `5n+7·C.size`. The final search can inspect up to `2^d` assignments in its candidate family. PR #8971 proved the loop-step and state-size bounds. Charging operations inside each step, building candidates, and evaluating the supplied function are additional requirements for a machine running-time theorem. [Refuter correctness, lines 717–744](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/RefuterProofs.lean#L717-L744) · [Terminal search, lines 407–423](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/Refuter.lean#L407-L423) · [Loop accounting, lines 101–141](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n/RefuterSizes.lean#L101-L141) · [Merged PR #8971](https://github.com/cslib-community/cslib-frontier/pull/8971)

This audit examined the pinned source, the proof of the local step, the cost definition, and upstream client tests. The 58-file source snapshot contained no `sorry`, `admit`, `native_decide` or explicit axiom declaration. The local check was a source audit. The full external Lean environment and transitive dependency build were not replayed here. [Upstream client tests, including a 301-gate consequence at 100 inputs](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontierTests/AffineDisperser4n.lean#L69-L122)

<a id="pnp-algebraicmodels"></a>

### 8.14  What the new algebraic modules prove

The seven modules reviewed here were added between `92be5649b3cf629dcd44003e55c549f080f81c7e` and `5716b2a4c7b2c8344b2681bb6a739707248cbe29` in `joshlf/pnp`. They give a reusable finite UNSAT certificate format, a polynomial gate upper bound for parity of the permanent, and lower bounds in specified arithmetic and proof models. No theorem in these modules supplies a reduction to ordinary scalar Boolean MCSP or a family dispersing all large binary quadratic zero sets. This audit reads the pinned source. It did not independently build the modules. [Commit comparison](https://github.com/joshlf/pnp/compare/92be5649b3cf629dcd44003e55c549f080f81c7e...5716b2a4c7b2c8344b2681bb6a739707248cbe29)


<a id="pnp-algebraicmodels--ideal-proof-system"></a>

#### Ideal Proof System

An IPS certificate is an algebraic DAG with constant, variable, addition and multiplication nodes over a commutative ring. Its size in this module is the number of listed nodes plus one. For a system $F(x)=0$, the certificate $C(x,y,z)$ must satisfy the formal polynomial identities $C(x,0,0)=0$ and $C(x,F(x),x^2-x)=1$. The identities range over all commutative target algebras. Over a nontrivial ring such a certificate excludes every Boolean solution. [Gate model](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemCore.lean#L77-L99) · [Formal identity, certificate and soundness](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemCore.lean#L1592-L1628)

The class named `ExplicitUnsatCNFFamily` contains a CNF at each index, polynomial bounds on size and variable count, and a proof of unsatisfiability at every index. Its structure has no running-time requirement for constructing the indexed CNFs. Its canonical IPS polynomial belongs unconditionally to the defined algebraic VNP. To conclude a separation, the theorem **assumes** that every polynomial size bound is violated at some index by every IPS proof there. This unrestricted hypothesis yields VNP outside polynomial arithmetic circuit size and hence VP distinct from VNP. The alternative hypothesis restricts proofs to polynomial formal degree and yields VP distinct from VNP. The separately defined `PITOracle` includes exactness of its identity test with no time bound. [Family definition](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemAndValiant.lean#L2071-L2077) · [Canonical VNP membership](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemAndValiant.lean#L2486-L2490) · [Both conditional implications and the oracle specification](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemAndValiant.lean#L2598-L2652)

**Finite quadratic tests.** The accompanying standard-library Python writer builds one counterexample DIMACS CNF per color for a printed table $h$ on $n$ bits ($N=2^n$ rows). Its first $KD$ variables choose $K$ square-free quadratic ANFs, $D=1+n+\binom n2$, with zero equations available for padding. For all rows together, a Boolean subset transform evaluates each equation using $O(nN)$ XORs. At each row an AND of the negated evaluations yields $`z_x`$, its variety membership bit. Binary counters and comparators assert $`\sum_xz_x\ge s`$ and $`\sum_{x:h(x)=i}z_x\lt b`$. The gate equivalences give every coefficient assignment a unique extension before the two assertions. Total variables and clauses are $O(KD+N(K+1)(n+1))$. The coefficient order within each equation is constant, linear variables in increasing index, then pairs $i\lt j$ in lexicographic order. Two UNSAT results certify the finite count-extractor property. A checked IPS certificate over $`\mathbb F_2`$ is an optional proof format; `ips_cnf_sound` provides its soundness once the translation to that library's CNF representation is justified. Efficient identity checking and concise certificates at all lengths remain separate requirements. [DIMACS writer](../../sources/rounds-4-7.md#src-round7-quadratic-quad-counterexample-cnf-py) · [IPS CNF soundness](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemCore.lean#L1654-L1658) · [Target count-extractor predicate](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L568-L571)

From the writer's directory, run

    python -B quad_counterexample_cnf.py --n 2 --K 1 --s 3 --b 1 --table 0110 --out-prefix xor
    python -B quad_counterexample_cnf.py --self-test

The leftmost bit is $h(0)$ and address coordinate zero is the low bit. `--table-file PATH` reads a binary string with whitespace ignored. A satisfying assignment for `xor.color0.cnf` gives a qualifying variety with fewer than $b$ zeros; `xor.color1.cnf` gives one with fewer than $b$ ones. Both files in this example are UNSAT. Replacing `--s 3` by `--s 2` makes both SAT. The self-test checks 20,460 coefficient/color combinations against direct original-row counts, signed Tseitin gate uniqueness, 12 complete DPLL decisions on emitted DIMACS, and the previously verified four-input seven-row witness for `0x017f`.


<a id="pnp-algebraicmodels--monotone-algebraic-circuits"></a>

#### Monotone algebraic circuits

The lower bounds assume a well-formed DAG with only addition, multiplication and nonnegative integer constants, computing the exact polynomial on **all integer inputs**. For the $m\times m$ permanent at $m\ge2$, the theorem gives $`2^{\lfloor(m+2)/3\rfloor}\le 2m\,\mathrm{size}(C)`$. For rooted arborescences on $m+1$ vertices it gives $`2^{\lfloor m/3\rfloor}\le 2m^2\,\mathrm{size}(C)`$. The arborescence polynomial also has a general arithmetic circuit of size at most $8(m+1)^4$ using cancellation. The reusable rectangle theorem requires that the target be the homogeneous degree-$`d`$ monomial support of the monotone circuit and that every contained balanced Minkowski-sum rectangle obey the supplied cardinality bound. Its premise depends on that monotone support semantics. [Monotone gates](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MonotoneAlgebraicCore.lean#L311-L337) · [Permanent lower bound](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/JerrumSnirMonotoneSeparations.lean#L1092-L1100) · [Arborescence lower bound](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/JerrumSnirMonotoneSeparations.lean#L3257-L3266) · [General upper bound](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/JerrumSnirMonotoneSeparations.lean#L2640-L2644) · [Rectangle hypotheses](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MonotoneAlgebraicCore.lean#L1770-L1780)

**An ordinary Boolean upper bound does transfer.** The division-free determinant circuit works over every commutative ring with at most $3m^4+3m^3+1$ gates. Over $`\mathbb F_2`$, determinant equals permanent because all permutation signs are one. Addition and subtraction become XOR, multiplication becomes AND, and negation is a wire. Constants can be propagated into the truth tables or the final output. This gives the same upper bound on ordinary $`B_2`$ size of the scalar table “parity of the number of perfect matchings.” It is a direct mathematical corollary of the upstream theorem; a cross-repository Lean compiler has not been added. Furthermore, setting an entire matrix row to zero makes this bit zero on an affine flat of dimension $m^2-m$. For arborescence parity, fixing all $m+1$ outgoing variables of one nonroot vertex to zero similarly gives a flat of dimension $m(m+1)-(m+1)$. These explicit restrictions rule out the proposed bits at polynomial support thresholds for large $m$. [Determinant circuit over any commutative ring](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/JerrumSnirMonotoneSeparations.lean#L1977-L1987) · [Arborescence monomials and support](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/JerrumSnirMonotoneSeparations.lean#L2094-L2160) · [Ordinary Boolean gate and output model](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L153-L168)


<a id="pnp-algebraicmodels--sheraliadams"></a>

#### Sherali–Adams

Static SA uses conical sums of literal-junta multiples of clause inequalities, with nonnegative coefficients, in integer multilinear polynomials on Boolean assignments. The proof derives a negative constant. The source defines the degree and the representation size separately. On the pigeonhole CNF with $m+1$ pigeons, $m$ holes and $m(m+1)$ Boolean variables, the minimum SA degree is **exactly $`m`$**, and a refutation at that degree has denominator one. The lower proof gives rational partial-injection moments for each $d\le m-1$ when $m\ge1$. The lower bound of $2^{m-1}$ leaves and nodes refers to a distinct tree model branching on individual variables with degree-one LP infeasibility leaves. The same pigeonhole CNF has rational IPS proofs of size at most $49(m+2)^3$, illustrating the effect of the proof model. [Static proof, degree and size](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsCore.lean#L1361-L1404) · [Partial-injection pseudoexpectation](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsPHPLowerBound.lean#L955-L961) · [Exact degree](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsPHPLowerBound.lean#L1398-L1402) · [Tree model](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsPHPLowerBound.lean#L1592-L1608) · [Tree bound](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsPHPLowerBound.lean#L2513-L2518) · [Short rational IPS refutations](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemSimulations.lean#L1730-L1735)

The local-distribution interface can help audit a bounded-degree SA argument. It requires one **consistent** family of local moments, nonnegative weights and the specified coverage of junta-plus-clause blocks. Mere satisfiability of each small subsystem does not supply compatible marginals. A qualifying pseudoexpectation excludes low-degree SA proofs, while the encoded pigeonhole CNF itself has no satisfying assignments: a Boolean circuit for its satisfaction indicator can output constant zero. This directly separates the SA lower bound from any Boolean circuit lower bound on that indicator. [Local distributions to pseudoexpectations](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsCore.lean#L2589-L2598) · [Pseudoexpectations obstruct bounded-degree SA](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SheraliAdamsCore.lean#L2291-L2320)

<a id="pnp-proofbarriers"></a>

### 8.15  What the new proof-complexity modules give MCSP

At commit `5716b2a4c7b2c8344b2681bb6a739707248cbe29`, the four new Müller–Pich and Chvátal–Gomory modules supply disagreement witnesses for restricted circuit classes and lower bounds on the depth of particular refutations. A direct test of the distinction uses the revision's own Tseitin family. Its Chvátal–Gomory rank grows without bound, while every member's satisfaction function is identically false and has zero gates in the free-constants MCSP model. This is a source-level audit of the pinned revision. [Tseitin theorem](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ChvatalGomoryRankBounds.lean#L2245-L2255)


<a id="pnp-proofbarriers--which-circuit-lower-bounds-are-established"></a>

#### Which circuit lower bounds are established?

For parity on $n\ge1$ inputs, the DNF and CNF finders return a disagreement whenever the formula has fewer than $2^{n-1}$ terms or clauses. The theorems also cover a consistent term or nontautological clause omitting a variable. The general AC⁰ finder scans all $2^n$ rows. Its correctness holds for every fixed depth and polynomial gate bound at sufficiently large arity. For CLIQUE, the monotone finder searches graphs formed by a clique and graphs formed by a coloring. It refutes monotone size at most $2^{t-1}$ at clique size $t^2+1$ when $t\ge2$ and $256t^8\le n$. An unrestricted fan-in-two circuit computes parity on $n\ge1$ inputs using $n-1$ XOR gates. [DNF](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichProvableLBCore.lean#L387-L411) · [CNF](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichProvableLBCore.lean#L519-L534) · [AC⁰](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichProvableLBCore.lean#L1050-L1071) · [Monotone CLIQUE](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichProvableLBCore.lean#L1689-L1716)

The internal parity derivation takes a disagreement certificate as an antecedent, written `PV1DWPHPProof false [cert] [] …`. The polynomial-time randomized extractor takes a **closed** proof `π : PV1DWPHPProof false [] [] …` as an argument. Given that proof and enough random bits, its failure bound is $2^{-t}$. The separate semantic AC⁰ lower bound in the same statement is discharged in Lean. The phase-transition theorem also takes the relevant depth-three threshold PRF or demi-security assumption as an argument to its natural-proofs implications. [Certificate antecedent](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichProvableLBCore.lean#L2143-L2163) · [Closed-proof extraction](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichBoundedArithPhaseTransition.lean#L76-L115) · [Security premises](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/MullerPichBoundedArithPhaseTransition.lean#L456-L472)


<a id="pnp-proofbarriers--what-does-chvatalgomory-rank-measure"></a>

#### What does Chvátal–Gomory rank measure?

For complete-graph odd-charge Tseitin, the source proves unsatisfiability alongside a rank lower bound of $(\lfloor n/2\rfloor-2)\lfloor n/2\rfloor$ for every $n\ge6$. Its synthesis identifies rank at most $r$ with existence of a Cutting Planes proof of division depth at most $r$. A complementary theorem takes Boolean infeasibility as a hypothesis and derives a refutation in at most the number of variables. Its proof obtains a violated inequality separately for every Boolean assignment. The stated depth bound gives no upper bound on the number of proof lines. [Tseitin lower bound](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ChvatalGomoryRankBounds.lean#L2245-L2255) · [Rank and division depth](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ChvatalGomoryRankBounds.lean#L3089-L3104) · [Infeasibility hypothesis and vertex cuts](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ChvatalGomoryRankCore.lean#L1581-L1614)

For an ordinary MCSP instance $(T,s)$, one can encode the existence of an $`s`$-gate circuit for $T$ as a Boolean CNF by introducing its gate descriptions and its wire values on each row. Once a NO instance is proved, the rank upper bound applies to this encoding. A rank lower bound on the encoding would instead say how hard its NO answer is to prove in Cutting Planes. The four modules leave open the central step for Levin's question, a polynomial-time map taking arbitrary SAT instances to total scalar tables and cutoffs with soundness against every full-basis circuit.

<a id="pnp-currentrevision"></a>

### 8.16  What transfers from joshlf/pnp

The reviewed main commit is 5716b2a4c7b2c8344b2681bb6a739707248cbe29, the revision returned by GitHub on 29 November 2026 UTC. It contains four commits after the earlier snapshot 92be5649. All five of the earlier directly reviewed MCSP files have identical Git contents. Local SHA-256 checks agree with the upstream stamp on all 489 listed inputs. Upstream reports exit code zero for its Lean 4.34.0 build, axiom audit and regression checks. Our review of that project is a source-and-manifest audit. We separately recompiled the local decoder proofs under Lean 4.36.0. [Compared revisions](https://github.com/joshlf/pnp/compare/92be5649b3cf629dcd44003e55c549f080f81c7e...5716b2a4c7b2c8344b2681bb6a739707248cbe29) · [Upstream verification](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/docs/verification.json)

- The full-basis weighted MOD 3 lower bound is 2n−3. The proof of 3n−5 uses the unate basis. The XOR/XNOR-prefix theorem requires rank at least n−d+1 at a cut when the output disperses on every dimension-d affine flat and its exit wires meet the stated coverage conditions. Both are directly usable circuit lemmas. [Weighted MOD 3](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ExplicitDisperserLinearBounds.lean#L1032-L1035) · [Prefix rank](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ExplicitDisperserLinearBounds.lean#L2726-L2754)
- The near-maximum-size range theorem identifies exactly which truth tables escape its circuit-list generator. It does not construct a polynomial-time escape algorithm. The range generator for graph keys in the companion note has different outputs and a different decoder. [Upstream equivalence](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/AvoidAndIntuitionisticBounds.lean#L865-L879) · [Graph-key generator](../03-partial-tables-and-writers/page-1.md#writers-partial-vertex-cover-tables)
- The module PichSanthanamUnprovCore includes a bounded-arithmetic checker for agreement between a circuit and every addressed bit of a given table. Its precise adequacy theorem quantifies over addresses z below bitLen(mask). The enclosing witness bound constrains the numerical circuit code. Applying it at a specified ordinary gate cutoff would require a bridge between the encoding and that cutoff. The extraction and unprovability statements make their hypotheses explicit. [Verifier semantics](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/PichSanthanamUnprovCore.lean#L215-L229) · [Refutation-resistance hypotheses](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/PichSanthanamMetaComplexity.lean#L409-L432)
- The proposed explicitP3nFunc is constant on the half-dimensional flat of consecutive complementary pairs. A stronger obstruction groups coordinates in triples with exactly one one and sets the leftover bits to zero. The Hamming weight is then fixed and no run of three ones is possible. The resulting quadratic variety has 3^floor(n/3) points. Both of the repository's degree-two affine-disperser examples are also constant on one of their own quadratic level sets of size at least 2^(n−1). These are concrete regression cases for WeightedQuadElim. [Candidate definition](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/NearMaxCircuitAndLinearBounds.lean#L3353-L3363) · [Our certificate and finite checks](page-1.md#pnp-complementarypairs)
- The four-gate scaling chain counts gates present in a syntactically specified circuit whose output is constantly false. The associated minimum for its truth table is zero. A separate repository has a genuine 4n−9d full-basis lower bound for affine dispersers, useful if the project's interest is the affine gate-elimination theorem. A quadratic-variety construction remains a different mathematical requirement. [Scaling example](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ExplicitDisperserLinearBounds.lean#L3365-L3375) · [Independent affine lower bound](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L150-L169)
- The four new commits give an IPS soundness theorem suitable for finite candidate-specific tests and a division-free determinant circuit. Over the binary field the circuit computes the parity of the permanent in at most 3m⁴+3m³+1 ordinary Boolean gates. Fixing a matrix row to zero makes that candidate monochromatic on a flat of dimension m²−m. Proof-rank lower bounds quantify the complexity of a refutation. The revised SAT search module derives its runtime on positive inputs from a supplied SAT solver-and-clock certificate. [Algebraic models audit](#pnp-algebraicmodels) · [Proof and rank audit](#pnp-proofbarriers) · [First-order proof length](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/StatmanOrevkovNonelementarySpeedup.lean#L1868-L1887) · [SAT runtime hypothesis](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SATUniversalSearch.lean#L9924-L9938)

The earlier detailed audit also pinpoints the reduction direction and running-time definitions. In particular PolyPrimrecReduces bounds output length and allows a primitive-recursive transformation; its definition alone cannot certify polynomial-time computation. The linked repository supplies useful components for work on Levin's question. A deterministic polynomial-time mapping from SAT to one fully labelled scalar table and a gate cutoff remains open. [Underlying reduction definition](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SATCertificate.lean#L4374-L4377) · [Earlier source audit](page-1.md#pnp-repositoryaudit)

For an independent Git-object check, run `python check_pinned.py PATH_TO_CLONE` on a clone that contains both reviewed commits. The complementary-pairs checker accepts `--pnp-source PATH_TO_CHECKOUT` to compare the twelve verbatim mathematical definitions used by the standalone Lean proof, after normalizing line endings.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 2 · [What the later proofs settle →](../09-current-results.md)

<!-- navigation:end -->
