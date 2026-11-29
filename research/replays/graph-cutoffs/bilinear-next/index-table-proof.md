# Ordinary size of the endpoint-index table

Four endpoint indices $i,j,k,l$ specify two two-coordinate measurement factors. Distinguished labels on each side have codes 0 and 1. Put

```math
P_L=[i\lt 2]+[j\lt 2],\quad D_L=[i=1]+[j=1],
```

and define $`P_R,D_R`$ similarly on $k,l$. The three-one rank-two block on indices $0,1$ gives the scalar table $`T=P_LP_R+D_LD_R`$ over $`\mathbb F_2`$. Let the left width be $`r_L\ge2`$, the right width $`r_R\ge2`$, and $`b=2r_L+2r_R`$.

**Proposition.** The unrestricted full-basis size of this polynomial-length table is either $b+2$ or $b+3$. The unknown additive choice is the same at every pair of widths. In particular, increasing any field by one bit increases the count exactly by one per field extended.

For each endpoint write $`l_i`$ for its low bit and $`v_i`$ for the predicate that all its high bits are zero. Its contribution to the two corresponding parities is $`(v_i,v_i l_i)`$. With exactly two bits per field, the validity inputs are single literals. Four ANDs produce the gated low bits, four XORs form the side parities, and two ANDs followed by XOR return $T$. This is eleven gates on eight inputs.

Splitting any one essential input of a nontrivial table into a conjunction of two fresh literals costs exactly one gate. Substitution gives the upper bound. Fix one of the new literals to its transmitting value in a minimum circuit. It is essential and has a reader, which becomes unary or constant and disappears. This gives the reverse inequality. Repeatedly splitting the four high validity literals yields

```math
C(T_{r_L,r_R})=C(T_{2,2})+b-8.
```

It remains to exclude nine gates for the eight-input table.

## A replayable elementary lower bound

Delete an inessential variable from the table for free. For an essential variable pair, examine its four cofactors with the other variables free. If there are exactly two distinct cofactors, their equivalence classes define a binary function $g$ of the pair, and the entire output factors through $g$. Both inputs of $g$ are essential. Fix one operand at a value where $g$ transmits the other. The resulting table $f'$ has $C(f)=C(f')+1$. Conversely, if no such pair exists, every circuit has some primary read by at least two gates. Otherwise the first gate would have both its primaries as exclusive operands and give such a pair. Fixing a reused primary to either value removes both readers. In that case a valid floor on $n$ essential inputs is

```math
\max\left(n,\ 2+\min_i\max_{c=0,1}\mathrm{floor}(f|_{i=c})\right).
```

The $n$ term holds because a circuit of $n-1$ gates is read-once and has a pair of exclusive primaries. Literals and constants have floor zero. This recursion uses no search for an optimal circuit.

On the eight-input table the recursion gives floor nine. On every restriction fixing a low bit to either value it gives floor eight. In a nine-gate circuit each low input must therefore have exactly one reader. Its reader must transmit at both values of that low input, hence be XOR or XNOR. A blocking value would force its reader constant and also remove a consumer, or give a constant cofactor. The four affine readers are distinct. If two of the inputs shared their sole XOR reader, flipping these two low bits together would preserve the output; each of the six simultaneous flips changes some row, as checked directly. Hence a nine-gate circuit has four distinct designated affine gates.

## At least three nonlinear gates depend on low bits

For any choice of the four high bits, take the vector of all six coefficients of low quadratic monomials in the binary multilinear polynomial. As the high bits vary, these vectors have affine dimension four. In fact the coefficients within a side are zero and the four cross coefficients are $`v_i v_j`$ with one index on each side. The zero tensor and the four elementary cross tensors all occur.

If a circuit has at most two nonlinear gates with low-dependent output, these vectors have affine dimension at most three. The high-only signals may be arbitrary functions in this argument. After absorbing additive affine terms of binary gates into subsequent linear combinations, the two products have the forms

```math
g_1=(L_1+a)(L_2+b),\qquad
g_2=(L_3+c+\epsilon g_1)(L_4+d+\delta g_1).
```

Here $`L_i`$ are fixed homogeneous linear forms of the low inputs, $a,b,c,d$ are arbitrary functions of the high inputs, and $\epsilon,\delta$ are fixed bits. The output is affine in the lows and in $`g_1,g_2`$, with an arbitrary high-only additive term. This representation also covers a physical nonlinear gate with a high-only value: its entire value can simply be included among the arbitrary high signals.

Expand $`g_2`$ in the Boolean ring, using $`g_1^2=g_1`$. In addition to a fixed quadratic vector, the possible quadratic vectors lie in the span of the quadratic parts of

```math
L_1 L_2,\qquad L_1(\epsilon L_4+\delta L_3),\qquad L_2(\epsilon L_4+\delta L_3).
```

Indeed the high-scalar multiple of $`g_1`$ contributes only the first direction. Multiplying $`g_1`$ by $`L=\epsilon L_4+\delta L_3`$ gives the high-dependent terms $`bL_1L`$ and $`aL_2L`$; the low polynomial $`L_1L_2L`$ is fixed. This proves the dimension bound without any degree assumption on the two intermediate products.

## Excluding the earliest low reader

At least three nonlinear gates in the circuit consequently have low-dependent output. In a nine-gate circuit at most two other gates can be spent before the first of the four designated affine readers on signals involving only high inputs. The other operand of this earliest reader cannot be another low primary. It is therefore a nonconstant high function $w$ of ordinary size at most two. A constant operand would make the reader redundant. Normalize $w(0)=0$ using a signed input. By interchanging endpoints on a side and the two sides, the low bit may be taken to be the first.

Replace this low input in the table by $u+w(\text{high bits})$. The designated XOR/XNOR becomes the free literal $u$ up to sign. Even if other gates retain $w$, the sheared table then has a circuit with at most eight gates. The independent lower recursion instead gives nine on 208 of the possible shears and ten on the other 54.

The list contains all 262 normalized nonconstant four-input functions of size at most two. The replay enumerates earlier-signal pairs and the four exceptional-corner gates and XOR, up to complement. Duplicated signals and constants may be deleted from a minimum circuit. It performs all 256 row substitutions for each shear and reapplies the same elementary recursion. Thus the eight-input core costs ten or eleven gates, proving the claim.
