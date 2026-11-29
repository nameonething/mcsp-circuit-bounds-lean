# How much information about circuit size would resolve the original cutoff?

Consider the original polynomial–Hadamard graph writer and the single budget $`N/2+\lfloor\sqrt N\rfloor`$. Suppose a polynomial-time rule $`s(H)`$ is correct on every labeling, including when the only NO margin is one gate. A deterministic SAT algorithm would follow from a scalar circuit-size algorithm that can distinguish **exact equality** $`C(T)=t`$ from $`t\lt C(T)\le t+D`$ on the writer's tables. Its behavior can be arbitrary at all other query thresholds. Here $`D=O((\log N)^2)`$ is explicit. Knowing just $`C(T)\bmod(D+1)`$ also suffices. These conclusions hold on pairs of original graph tables whose Boolean Hamming distance is within $`O(1/N)`$ of the minimum relative distance of the whole Reed–Solomon–Hadamard code at their graph orders.

The existence of the label-dependent cutoff itself remains open. The argument isolates a weaker additional circuit-size oracle that would contradict $`\mathrm P\ne\mathrm{NP}`$ together with such a cutoff. The promise width below is sharp given just the numerical bound on paired minima.

## A local comparison with a sharp promise width

Write $`C(T)`$ for the minimum number of binary Boolean gates. The supplied monograph constructs, from any two independently chosen formulas, two connected simple cubic graphs and their double subdivisions of common order $`N`$. Each subdivided graph fits the square-root cover budget exactly when its formula is satisfiable. For designated synchronized labelings, the two original writer outputs satisfy $`|C(T_1)-C(T_2)|\le D`$, with explicit $`D`$ polynomial in $`\log N`$. The constructions below give two more labelings with this property.

Fix nonnegative integers $`a,b`$ with $`b\ge1`$ and $`a+b\ge D`$. Suppose a polynomial-time procedure on an individual original table and an integer $`t`$ returns YES whenever $`C(T)\le t\le C(T)+a`$, and NO whenever $`C(T)-b\le t\lt C(T)`$. The parameters and $`D`$ can be obtained from $`N`$. This is an ordinary MCSP cutoff comparison with a two-sided promise on the distance between the proposed threshold and the actual minimum.

**Comparison theorem.** Given the exact label-dependent cutoff, this promise algorithm yields $`\mathrm P=\mathrm{NP}`$. A bounded-error polynomial-time promise algorithm yields $`\mathrm{RP}=\mathrm{NP}`$.

**Proof.** Compare the two children of one step in SAT self-reduction. It suffices to keep the satisfiable child on mixed pairs. If both are satisfiable, either choice works. If both are unsatisfiable, eventual verification rejects.

Let the computed cutoffs be $`s_1,s_2`$. If the larger exceeds or equals the smaller plus $`D`$, the larger must belong to the satisfiable child of a mixed pair. Indeed the opposite orientation forces $`C_{\rm NO}\ge s_{\rm NO}+1\ge s_{\rm YES}+D+1\gt C_{\rm YES}+D`$.

Otherwise the two true minima on a mixed pair both lie in the integer interval
```math
I=[\min(s_1,s_2)+1-D,\ \max(s_1,s_2)+D].
```
The interval follows from $`C_{\rm NO}\ge s_{\rm NO}+1`$, $`C_{\rm YES}\le s_{\rm YES}`$ and the bound on their difference. It contains $`O(D+1)`$ integers. Remove negative candidates. Ask each scalar procedure at all the integer thresholds in $`I`$. Keep a candidate minimum $`c\in I`$ if all answers within its promised bands agree with $`c`$. The true value survives, regardless of answers outside its bands.

Two distinct surviving sizes for the same table differ by at least $`a+b+1`$. For sizes $`u\lt v`$ with $`v-u\le a+b`$, some queried integer $`t`$ satisfies both $`u\le t\le u+a`$ and $`v-b\le t\lt v`$. Such a $`t`$ lies between the two candidates, hence in $`I`$.

Now retain candidate pairs within distance $`D`$ that give mixed answers at $`s_1,s_2`$. Two opposite orientations cannot both survive. To change the first table from YES to NO increases its putative minimum by at least $`a+b+1`$. Changing the second table from NO to YES decreases its putative minimum by that much. The signed difference would therefore change by at least $`2(a+b+1)\gt 2D`$, exceeding the full width of its allowed interval. On a mixed pair the true orientation exists, so the comparison succeeds. On other pairs any deterministic fallback is allowed. Repeating for each variable and verifying the proposed assignment proves the deterministic assertion. In the randomized case, amplify the answer at each queried threshold sufficiently for a union bound on true on-promise queries throughout the adaptive run. Final assignment verification prohibits false positives. ∎

The asymmetric choice $`a=0,\ b=D`$ gives exact equality against the next $`D`$ integers. A symmetric choice has radius $`\lceil D/2\rceil`$. Also, the predicate $`C(T)\equiv t\pmod{D+1}`$ answers the asymmetric promise. If the residues are available directly, the algorithm filters $`I`$ by those residues. It needs only the low $`\lceil\log_2(D+1)\rceil`$ bits if the modulus is rounded up to a power of two. The explicit schoolbook bound makes this $`2\log_2\log_2 N+O(1)`$ bits of an individual table's size.

An optimality example explains the threshold. When $`a+b\lt D`$, put $`g=a+b+1\le D`$, choose equal nonnegative cutoffs $`s\ge g`$, and consider two possible minima $`s+1-g,s+1`$. There is a common response function satisfying the promise for either scalar size, because their mandatory opposite answers occur on disjoint threshold sets. Assigning these two sizes to opposite tables in either order realizes opposite mixed statuses and obeys the same bound $`D`$. The same example with $`g=M`$ gives identical per-table residues modulo any $`M\le D`$. This is a numerical sharpness statement. The example makes no assertion that an arbitrary chosen pair of such numbers occurs as the minima of graph tables.

## Two original tables differing by a bilinear form

The switch used in the monograph can be written $`(p_0,q_0),(p_1,q_1)\leftrightarrow(p_0,q_1),(p_1,q_0)`$ on four distinct cubic vertices. When every graph edge is replaced by a three-edge path, keep the same subdivision vertex attached to each of its four old endpoints. Only the two middle edges change. In the double subdivision, assign labels $`5,21`$ to the $`p`$-side subdivision vertices and $`85,341`$ to the $`q`$-side. Place the four corresponding old endpoints at $`0,1,2,3`$. The changed neighbor is the second of the two neighbors at every affected vertex. The positions of the four changed coefficients are therefore $`3u+1=16,64,256,1024`$. Encoding each neighbor by its label plus one gives respective XOR changes $`86\mathbin{\mathrm{xor}}342=256`$ and $`6\mathbin{\mathrm{xor}}22=16`$.

Thus for any two input formulas, after sufficiently large common padding, their original writer tables can differ by
```math
\langle z,\ [256](x^{16}+x^{64})+[16](x^{256}+x^{1024})\rangle .
```
Here $`[j]`$ means the field element with ordinary polynomial-basis bits equal to the binary digits of $`j`$. This is a bilinear Boolean function of the original field and mask bits. Its field map has binary rank at least $`r-6`$. Substituting $`y=x^{16}`$, which permutes the field, leaves a nonzero linearized polynomial of degree 64 and thus a kernel of at most 64 elements. Computing all coordinates by a binary matrix, then taking the dot product, costs $`O(r^2)`$ ordinary gates. No extra address input is used.

## A fixed trace kernel on a mixed pair

There is another labeling and common padding for which the pair agrees for every mask at exactly one quarter of the field addresses, a fixed subspace of codimension two. Its Boolean distance is exactly $`3/8`$. At the chosen orders even the whole ambient polynomial code permits relative distance only $`O(1/N)`$ smaller. The formulas can be independently chosen, and the cover budget and original writer are preserved.

Choose a sufficiently large field width $`r`$ divisible by four; take $`Q=2^r`$ polynomially large in the common core order $`n`$ and its trial excess $`t`$. More precisely choose the first multiple of four with $`Q`$ at least a sufficiently large constant times $`(n+|t|+1)^2`$. Let $`N`$ be the least integer congruent to $`4n\pmod{24}`$ at least $`Q/12+32`$. Then
```math
Q/12+32 \ \le N \lt Q/12+56,\qquad 6N\le Q\lt 12N
```
for all sufficiently large inputs. Thus $`Q`$ is exactly the original writer's field order. Let $`q=\lfloor\sqrt N\rfloor`$, $`b=q-t`$ and $`a=(N-4(n+12b))/24`$. The nonnegative integers $`b,a`$ are the counts of the monograph's positive and neutral padding blocks. They give precisely order $`N`$ and move the tested excess from $`t`$ to $`q`$. The chosen constant gives more than enough neutral blocks for $`r/4`$ switches. Small inputs can be handled separately.

Retain the original genuine switch. Choose another $`r/4-1`$ mutually separated interior neutral blocks on the common padding run, away from it. A neutral block is $`K_{3,3}`$ with a missing edge between its ports. It has an automorphism interchanging its two ports. In the second graph exchange the two outside neighbors of its ports. This is a two-edge switch giving an isomorphic graph by the port-exchanging block automorphism fixing everything outside that block. Spacing chosen blocks at least three block positions apart keeps the four old endpoints of distinct switches disjoint. The resulting pair still encodes the original two formulas. Match the subdivision half-edges at their old endpoints as above. The only changes are the middle edges at these $`r/4`$ independent sites.

Put $`s=19`$. For $`0\le j\lt r/2`$, let
```math
u_j=s+(4^j-1)/3 .
```
At switch $`h`$, give the two subdivision vertices on one side labels $`u_{2h},u_{2h}+2`$, and those on the other $`u_{2h+1},u_{2h+1}+2`$. These are all distinct. The first two pairs interleave, giving $`19,21`$ and $`20,22`$; subsequent pairs are separated by gaps at least four in the $`u_j`$'s. The largest label is below $`Q/12+32`$. Choose four distinct unused labels below $`u_{2h}`$ for the four unchanged outer neighbors at switch $`h`$, reserving all the designated subdivision labels. Before this assignment there are at most $`4h`$ earlier outer neighbors and $`4h`$ designated subdivision labels below $`u_{2h}`$. The inequality $`u_{2h}\ge8h+8`$ leaves enough choices. Fill all remaining labels in any synchronized order.

Each changed neighbor is again the second entry in its sorted list. The vertex pair $`u_j,u_j+2`$ has neighbor codes differing by XOR value 2, since $`u_j+1`$ is congruent to 0 or 1 modulo 4. The two affected exponents for this pair are $`3s+4^j,\ 3s+4^j+6`$. Consequently the field polynomial change is exactly
```math
D_r(X)=[2]X^{57}(1+X^6)
  \sum_{j=0}^{r/2-1}X^{4^j}
  =[2]X^{57}(1+X^6)\mathrm{Tr}_{\mathbb F_Q/\mathbb F_4}(X).
```
This correction depends only on $`r`$. The trace is a nonzero binary-linear map onto $`\mathbb F_4`$. To check surjectivity, the displayed polynomial has degree $`Q/4\lt Q`$ and is nonzero, its values are fixed by the fourth power, and it is $`\mathbb F_4`$-linear. Its kernel has $`Q/4`$ elements. Every nonzero root of $`1+X^6`$ lies in $`\mathbb F_4^\times`$, as the field has odd multiplicative order and $`X^3=1`$. Every element of $`\mathbb F_4`$ already has trace zero, since $`r/2`$ is even. Thus there are precisely $`Q/4`$ zero field addresses, including zero.

At every other field address the nonzero difference vector changes exactly half of all $`Q`$ masks. This proves the claimed Boolean distance. For comparison, an arbitrary nonzero graph-polynomial difference of degree at most $`3N-1`$ can vanish at at most $`3N-1`$ field positions. The ambient code therefore has relative distance at least $`(1-(3N-1)/Q)/2`$ (and attains this bound over arbitrary coefficients by taking a product of distinct linear factors). Here $`0\le (3N-1)-Q/4\lt 167`$. Thus the actual independent-SAT embedding misses the ambient guarantee by fewer than $`84/Q`$ in relative Boolean distance.

The trace map needs two ordinary parity computations after choosing a basis of $`\mathbb F_4`$. Their bits reconstruct its field-coordinate vector by fixed wiring and XORs. Compute the fixed monomials, the remaining field products, and the dot product with the mask. Schoolbook polynomial multiplication and fixed-modulus reduction give a constructible $`D=128r^2`$ allowance including the final XOR for $`r\ge16`$. Symmetry of XOR gives the same bound in both directions. The local comparison theorem therefore applies to precisely these unchanged writer outputs.

## Finite verification

Run `python -B check_original.py` with standard Python. The checker starts from $`K_{3,3}`$ and its two-edge switch to a triangular prism, with independence numbers three and two. It verifies the exact boundary signatures of both padding blocks, builds the cubic graphs, double subdivides every edge, assigns the actual vertex labels, sorts every neighbor list and recomputes every polynomial coefficient on both sides. The two graphs have 1,374 cubic vertices before subdivision, 5,496 after it, and cover excesses 74 and 75 at budget excess 74.

At field width 16 the four-term bilinear difference has rank 14. The trace labeling adds three neutral switches, gives the predicted 16 changed coefficients, and vanishes on exactly 16,384 of the 65,536 field addresses. The checker compares the sparse polynomial and the trace formula at every field input and counts 1,610,612,736 Boolean disagreements among 4,294,967,296 entries by the mask half-space identity. A separate integer check compares 691,834 possible pairs of opposite mixed orientations against the local-promise and residue conclusions.

The SAT-to-single-switch construction and exact square-root padding are used from the supplied *Levin–MCSP Master Monograph*, Chapter 5, “Fixed perturbation.” The new labelings, the trace completion through neutral switches, and the local-promise comparison use that construction on the original scalar writer.
