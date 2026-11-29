<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 3 · [Alternative questions about hardness and exact synthesis, page 1 →](../05-alternative-questions/page-1.md)

# Part 4. Graph encodings, equality of minima and SAT self-reduction

<!-- navigation:end -->

<a id="selection-canonicalorbit"></a>

### 4.9  Arbitrary SAT answers within one canonical target orbit

For every ordered pair of 3-CNFs $`A_0,A_1`$, there is a deterministic polynomial-time construction of two ternary formulas $`D_0,D_1`$ with these properties.

1. Both have exactly $M=2^w$ distinct variable labels and $2M$ clauses. Every label from $1$ to $M$ occurs. The normalization in `one_seed_bit.canonical_formula` fixes both formulas, including their clause order.
2. $`D_i`$ is satisfiable exactly when $`A_i`$ is satisfiable. The physical encodings of $`D_0,D_1`$ differ in exactly one literal sign.
3. The native tagged targets share a circuit-size tag. If $`T_i`$ is the ordinary truth-table body indexed by the native unsigned row address $r$, then $`T_1[r]=T_0[r\mathbin{\mathrm{xor}}4]`$ for every $r$. Their minimum unrestricted Boolean binary-gate circuit sizes agree at every cutoff.

In particular, one can prescribe any pair of source instances, including two of opposite SAT status, and retain the designated canonical target shape. A correct polynomial-time cutoff for this writer, even one that reads the entire formula, would decide 3-SAT in P. On a mixed pair the satisfiable source must receive the larger cutoff, giving the selector used in the SAT self-reduction. The converse follows by using a universal size upper bound on YES and zero on NO, since the two guard/mode inputs are always essential. The statement concerns this specific target writer. The complexity of MCSP under general many-one reductions remains open. [Cutoff comparison and SAT self-reduction](#selection-orbitcutoffs)


<a id="selection-canonicalorbit--the-native-data-layout"></a>

#### The native data layout

The canonicalizer densely relabels variables, repeats the last literal of a short clause, and chooses the smallest power of two at least $\max(2,\text{number of names},\text{number of clauses}-\text{number of names})$. With our full ternary clauses, all $M$ names already present, and $2M$ clauses, every step leaves the serialization intact. [Canonicalizer and native target entry point](../../sources/rounds-4-7.md#src-round5-native-one-seed-bit-py)

Write $L=w+1$. Each signed literal occupies $L$ bits, least significant bit first, with the $`w`$-bit integer $|\ell|-1$ followed by its sign bit. The clause stream has $D=6ML$ bits. The field width $h$ is the smallest integer at least two with $2^h\ge 2\lceil D/h\rceil$. Consecutive $`h`$-bit words, starting at the first literal's low bit, are coefficients of $F(X)$ over $`\mathbb F_{2^h}`$ in ascending degree. The final word is zero-padded. For $`L\gt 4`$, the test succeeds at $h=w+4=L+3$ because $2^h=16M$ and $\lceil 6ML/(L+3)\rceil\le6M$. It fails at $h-1$ because $2^{h-1}=8M$ and $`6ML/(L+2)\gt 4M`$. The test is monotone in the candidate width. [Native field layout, target body and CNF serializer](../../sources/rounds-4-7.md#src-round5-native-fixed-mask-py)

Let $\tau F(X)=F(X+1)$. In the field's bit basis, addition is XOR. For a coefficient vector of power-of-two length, the transformed word at position $j$ is the XOR of the words at positions $k$ whose set bits contain those of $j$. Indeed,

```math
(X+1)^k=\prod_{r:\,k_r=1}(1+X^{2^r}).
```

The same identity applies to vectors padded with zero words. We use $\tau^2=1$.


<a id="selection-canonicalorbit--packing-dense-variable-names-into-clauses-true-under-one-assignment"></a>

#### Packing dense variable names into clauses true under one assignment

Choose an odd $p\ge3$ and put

```math
B=2^p,\qquad L=3B,\qquad w=L-1,\qquad h=3(B+1),\qquad P=2M.
```

Since $Bh=(B+1)L$ and $B\equiv2\pmod3$, a block of $B$ field coefficients occupies exactly $B+1$ literals, or $(B+1)/3$ whole clauses. Every block starts at a clause boundary. Reserve the even **one-based** variable labels for a SAT computation. All odd labels, including variable $1$, can be assigned true. Call a block guarded if its third literal in every clause is positive and has an odd one-based label. This is a homogeneous bit constraint. It sets the sign and the low bit of the **zero-based** ID of each third literal to zero. The set of guarded blocks is therefore closed under coefficientwise XOR.

**Naming lemma.** A block $q$ and its within-block translation $`\tau_B q`$ can both be guarded while $q$ contains a prescribed sequence of

```math
c=\frac{2B-1}{3}
```

arbitrary positive literals in designated slots.

Number physical literals from $0$ to $B$. The two protected physical positions of third literal $i\equiv2\bmod 3$ are $iL$ and $iL+L-1$. Their bit lanes modulo $h$ are all distinct. Indeed $\gcd(L,h)=3$ and the progression $iL\bmod h$ has period $h/3=B+1$. Within each of the two progressions, the $B+1$ possible indices give distinct lanes. The low-bit progression is $0\bmod3$ and the sign-bit progression is $2\bmod3$.

Start with zero words and write arbitrary positive names into first and second literal slots of each clause, except slot $B-1$. The final coefficient begins at $(B-1)h=BL-3$ and meets only literals $B-1,B$. It contains none of the designated $2(B+1)/3-1=c$ slots and initially vanishes. Compute $`\tau_B q`$ for this provisional block. For every protected lane $\lambda$ belonging to coefficient $j$, place its provisional transformed bit $`(\tau_Bq)_{j,\lambda}`$ in the last coefficient's lane $\lambda$. Since $B-1$ has all index bits set, changing that last bit toggles the transformed bit at every index in the same lane, including $j$. Only one guard uses this lane. If $j=B-1$, the provisional value was zero, so the original guard on the last coefficient stays zero. For $j\lt B-1$, the original guard is untouched. This proves the lemma.

Take $Q$ of coefficient length $P$. Leave its first $P/8$ coefficients zero. In the remaining $`B`$-blocks write the positive names $1,\ldots,M$ in order with the lemma. Their available capacity is

```math
\frac{7P}{8B}c
=\frac{7M(2B-1)}{12B}
\ge\frac{35}{32}M\qquad(B\ge8).
```

All divisions defining block counts are integral. Any unused slots or blocks can start at zero. Each block of $\tau Q$ is the XOR of the within-block translations of certain blocks of $Q$. Indeed, in the binary index $k=Bk'+k''$ the supermask condition factors into the conditions on $k'$ and $k''$. Thus all blocks of $Q$, $\tau Q$, and $Q+\tau Q$ are guarded.

Set

```math
I(X)=Q(X)+X^P\bigl(Q(X)+(\tau Q)(X)\bigr).
```

Since $P$ is a power of two, $\tau X^P=X^P+1$, and direct expansion gives $\tau I=I$. The low $P$ coefficients equal $Q$ and retain every prescribed name. In particular the first $P/8$ coefficients still vanish. The next $P$ coefficients equal $Q+\tau Q$. Across both halves every clause is guarded. This entire envelope fits the native data allowance because $2Ph=4M(L+3)\le6ML$. Its length is a whole number of clause blocks.


<a id="selection-canonicalorbit--placing-the-two-sat-instances-in-the-empty-prefix"></a>

#### Placing the two SAT instances in the empty prefix

Use label $2$ as a forced-false variable and $4$ as a selector. Give the variables of $`A_0,A_1`$ disjoint fresh even labels. Form a common ternary core $`C_1,\ldots,C_s`$ starting with $(-2,-2,-2)$. Prepend literal $-4$ to each clause of $`A_0`$ and $+4$ to each clause of $`A_1`$. A guarded clause of length at most three is filled by repeating its last literal. A four-literal clause $(a,b,c,d)$ is replaced, using a fresh even label $u$, by $(a,b,u)$ and $(-u,c,d)$. This pair has a satisfying extension over $u$ exactly when the original four-literal clause is true. An empty source clause becomes its selector guard alone. An empty source formula contributes no clauses. The two pins are $(4,2,2)$ and $(-4,2,2)$. Since $2$ is false, the first pin activates $`A_0`$ and the second activates $`A_1`$. All labels constrained by the core and pins are even.

For any designated ternary clause $C$, split its $3L$ packed bits into three $`h`$-bit words $`a_0,a_1,a_2`$, zero-padded at the top. Define

```math
W_C(X)=a_0+a_1X+a_2X^2+(a_1+a_2)X^4.
```

Translation fixes $`W_C`$, because $X,X^2,X^4$ each acquire the same constant $1$. As a single $`B`$-block, the first physical clause is exactly $C$. The correction word at coefficient $4$ occupies $`[4L+12,5L+15)`$, inside physical literals $`4,5`$ as $`L\ge24`$. The preceding literal $`3`$, first in that padding clause, remains positive $`1`$. All other unoccupied clauses are $`(1,1,1)`$. Consequently, assigning variable $`1`$ true satisfies every extra clause. Positive and negative pin blocks differ only by the constant coefficient bit $`2^w`$.

Let $`d=\lceil\log_2(s+1)\rceil`$, $Y=X^B$, and $S=4^d$. For $1\le i\le s$, form

```math
J_i(Y)=\prod_{r:\,i_r=1}\left(Y^{4^r}+Y^{2\cdot4^r}\right).
```

Translation sends $Y$ to $Y+1$ and fixes every factor. The monomial exponents of $`J_i`$ have base-four digits $1$ or $2$ exactly in positions where $`i_r=1`$, and zero elsewhere. Their block supports are nonempty, mutually disjoint, and strictly between $0$ and $S$. Thus $`W_{C_i}(X)J_i(X^B)`$ prints copies of $`C_i`$ at the start of just those blocks. Other bits in those blocks are the harmless corrections above.

Increase $p$ through $3,5,7,\ldots$ until all even labels fit in $`[1,M]`$ and $B(S+1)\le P/8$. Place the pin in block zero and a switch $2^wX^{BS}$ in block $S$. This switch prints $(-1,1,1)$ followed by ordinary zero padding. For pin $`i\in\{0,1\}`$, the final coefficient polynomial is

```math
F_i=I+W_{\mathrm{pin}_i}
  +\sum_{j=1}^{s}W_{C_j}(X)J_j(X^B)
  +2^wX^{BS}.
```

Every addition to the low prefix lands in originally zero, mutually disjoint blocks. In the formula stream, each core clause occurs and the chosen pin occurs. Every other clause is satisfied by setting all odd labels true. The guarded envelope leaves the even-label assignment unrestricted under this extension. Conversely, restriction of any satisfying assignment to the core enforces the pin and the active source. At the end append $(1,1,1)$ to exactly $2M$ clauses. This appends zero data, including any incomplete final coefficient. All $M$ names in the unmodified naming blocks survive. These facts prove both canonicality and SAT equivalence.

The exponent $BS$ is a power of two. Translating the switch adds the constant $2^w$, precisely the difference of the two pins. Every other summand is invariant, so $`\tau F_0=F_1`$ and $`F_0+F_1=2^w`$. The two formulas differ only in the first pin sign.


<a id="selection-canonicalorbit--row-addresses-size-and-uniformity"></a>

#### Row addresses, size and uniformity

On native rows $z=0,\mathrm{mode}=0$, the target computes $`\langle F_i(a),b\rangle`$ over $`\mathbb F_2`$, with the two field vectors in the native bit basis. Row bit zero is $z$, bit one is the mode, and bit two is the low bit of $a$. Replacing $a$ by $a+1$ toggles row bit two. All other row modes are independent of $a$. The same identity holds on every copy of the period at the selected outer arity. One can absorb this input complementation into each directly incident binary gate's four-entry truth table, and into the output sign if the output is the primary itself. The transformed circuit has the same number of gates; reversing the input flip gives equality of minima. In this family the two bodies also differ on exactly one eighth of rows, since the change on encoding rows is the one mask bit $\langle 2^w,b\rangle$. [Native output conventions](../../sources/rounds-4-7.md#src-round5-native-fixed-mask-py) · [Ordinary circuit encoding and input flip](../../sources/rounds-4-7.md#src-round5-native-one-seed-bit-py)

If $n$ is the combined binary input length, there are $O(n+1)$ core clauses and $O(n+1)$ fresh labels. Thus $S=4^d\le4(s+1)^2$. For all sufficiently large $n$, the two size tests hold whenever $`w\ge c\log_2(n+2)`$ for a suitable absolute $c$, using $B=(w+1)/3$ and $P/8=2^w/4$. The next supported value of $w+1$ is at most four times the required value, with the initial allowed width $23$. Consequently the selected $w$ is $O(\log(n+2))$ and $M$ is polynomially bounded. The coefficient array, its XOR subset transform, and its decoding into exactly $2M$ clauses are all deterministic polynomial time. The algorithm chooses the shape from the pair's syntactic length data without deciding either SAT instance.

The native target itself can also be printed in polynomial time. At width $w$, the $6M$ variable lookups cost $O(M^2)$ binary gates in total, and the field products in Horner evaluation cost $O(Mh^2)$ gates. The associated field has polynomial cardinality in $M$. For the recursive minimum arity in `one_seed_bit.shape`, each earlier width $v$ has $O(2^{2v}+2^v(v+1)^2)$ gate slots and field width $O(v+1)$. A sufficiently large linear function of $v+1$ bounds its admissible arity, satisfies the capacity test, and exceeds the same bound at width $v-1$ by at least one. By induction the final arity is $O(w+1)$, so even the explicit table has polynomial length. The first arity of the construction already makes full native row enumeration impractical.


<a id="selection-canonicalorbit--replay"></a>

#### Replay

Run `python -B check_canonical_orbit.py` for the standard-library component check. It checks 120 naming/guard and clause-block fixtures over $B=8,32,128$, three small invariant envelopes, and both SAT decisions and translations for 18 source pairs. The independent reference translation enumerates binary submasks.

Run `python -B check_canonical_orbit.py --full` for the exhaustive coefficient check at the first actual width. It uses NumPy and two dense arrays of 128 MiB each, plus temporary batches. The verified mixed fixture is $`A_0=(x_1)`$, $`A_1`$ a single empty clause, with $w=23$, $h=27$, $M=8{,}388{,}608$. The test read back every named positive literal, checked the guards throughout both envelope halves, and compared the full translated left coefficient vector against an independently pin-patched right vector. All $33{,}554{,}432$ stored coefficients agreed; the remaining $11{,}184{,}811$ high coefficients of the native serialization are zero by the $`4{,}194{,}304`$-clause tail. The row identity follows from the verified polynomial identity and the native row order. [Reference construction](../../sources/rounds-4-7.md#src-round6-canonical-canonical-orbit-py) · [Executable checks](../../sources/rounds-4-7.md#src-round6-canonical-check-canonical-orbit-py)

<a id="selection-orbitcutoffs"></a>

### 4.10  When a formula-dependent cutoff would decide 3-SAT

Model. Use the scalar full binary basis B2, with signed wires or free final
negation, as in the project. Write C(T) for the minimum number of binary
gates computing a total Boolean table. F(phi) below is the full truth-table
BODY emitted by fixed_mask.reduce_cnf before appending the budget tag. Its
formula parser accepts ordered lists of at-most-three-literal clauses,
including repetitions and tautologies. It preserves their order, renumbers
the occurring variable names densely, and pads short clauses with repeated
literals. The theorem concerns removing the seed constraint in this particular
writer and using an arbitrary polynomial-time scalar cutoff. Its prior
masked hardness theorem is compatible with the result.

Theorem. There is a deterministic polynomial-time construction that takes any
two 3-CNF formulas A,B to formulas U,V of the same shape with

        SAT(U) = SAT(A),                 SAT(V) = SAT(B),
        F(V)[i] = F(U)[i XOR 4]         at every truth-table address i.

Consequently, a polynomial-time integer function b with
SAT(phi) iff C(F(phi)) <= b(phi) on every legal formula exists iff P=NP.
This applies to a cutoff computed from the full formula, even if the two
cutoffs for a pair are different.

1. The common logical constraints
---------------------------------
Reserve x1 as a true padding variable, x2 as false, and x3 as a selector.
Build one conjunction G consisting of the negative unit on x2, the constraints
x3 => A, and the constraints (not x3) => B. Densely rename the original
variables into disjoint sets above x3. For a 3-literal clause in a guarded
formula, replace (g or a or b or c) by

        (g or a or u) AND ((not u) or b or c)

with a separate fresh u. Existential quantification over u gives the original
guarded clause. Repeat the last literal in clauses shorter than three. A
source containing an empty clause can be replaced by the single empty clause;
guarding it gives the unit g. The empty conjunction contributes no constraints.
Let v=2^w be the least power of two at least four, the largest allocated
variable ID, and the initial clause count. Name every still-unused ID from
4 to v by its tautology (x_j or not x_j or x1). After this the list has
K <= 2v-3 clauses. IDs 1 and 3 also occur in the pins and padding below.
When a pin clause (x3 or x2 or x2) is added, setting x2=false forces x3=true.
The negative-sign pin selects x3=false. The remaining zero-word clauses
require x1=true, a choice compatible with all guarded constraints.

2. Field symbols coincide with clauses at these shapes
-----------------------------------------------------
Use c=4v^3 complete clauses, hence L=3c(w+1) literal bits. The writer uses
the least h>=2 such that 2^h >= 2 ceil(L/h). With h=3(w+1) there is equality,
since 2^h=8v^3=2c. Every smaller h fails, since its left side decreases
and its right side is at least 2c. One ordered triple of signed literal
indices thus specifies one field coefficient, in the writer's bit order.
The all-zero coefficient is (x1,x1,x1). The field symbol r=2^w toggles
only the sign bit of the first literal in a clause, and r on a zero
background encodes (not x1,x1,x1), a tautology. The field element 1 denotes
the lowest polynomial-basis bit, so translation by 1 flips one address bit.

3. Disjoint copies of common clauses
------------------------------------
Put d=floor(log2 K)+1, so at least K of the subsets of {0,...,d-1} are
nonempty. To each of the K clause occurrences assign a different nonempty
subset S. Define

        B_S(X) = product over j in S of (X^(4^j) + X^(2*4^j)).

Each factor is invariant under X -> X+1 in characteristic two. Both of its
exponents are powers of two, so both monomials acquire exactly the constant
one, which cancels. The monomial exponents of the product are precisely the
integers with base-four digits in {1,2} at positions in S and zeros at all
other positions. The exponent sets for different S are disjoint. All their
exponents are positive and less than 4^d. Since K<=2v-3, d<=w+1 and
4^d<=4v^2<c-1. If a_S is the symbol encoding the assigned clause, set

        P_U(X) = pin_positive + sum_S a_S B_S(X) + r X^(4^d),
        P_V(X) = pin_negative + sum_S a_S B_S(X) + r X^(4^d).

These are polynomials of degree < c. Read their c coefficients in order
as the c actual clauses of U and V. After the pin, all terms are copies of
common clauses, the tautology at exponent 4^d and zero-word padding. Every
common clause occurs and every variable name occurs. This proves the two SAT
equivalences, including the dense renumbering step in the native writer.
The shared number of clauses is cubic in v, and v is linear in the source
description length, even for sparse variable IDs. Serializing both formulas
and performing all the indicated coefficient arithmetic takes polynomial time.

The pin symbols differ by r. Since 4^d is a power of two,

        P_U(X+1) = P_U(X) + r = P_V(X).

The data row at field addresses a,b is the binary inner product of the
field-basis coefficients of P(a) and b. All remaining address bits of the
guarded target choose between zero, the data value, and constant one, or
repeat the block. Consequently F(V)[i]=F(U)[i XOR 4] for every i. Both
have the same arity and tag as well. Each circuit transfers to the other
table at the same size: absorb negation of the selected primary into each
binary reader's operation table, toggling the final sign when that primary
is the output. Apply the same substitution backwards. Thus each cutoff gives
the same MCSP answer to both tables. The same reasoning preserves every
Hamming approximation radius and any circuit-size score invariant under
this signed input bijection.

4. A threshold evaluator gives a SAT algorithm
----------------------------------------------
Assume b outputs correct cutoffs. On any pair of candidate formulas A,B
compute the packed formulas U,V, compute b(U),b(V), and choose the original
candidate attached to the larger integer (break ties arbitrarily). A mixed
pair gives the satisfiable candidate a cutoff >= the common minimum and
the unsatisfiable candidate a cutoff strictly below it. Thus the selector
returns a satisfiable candidate whenever either candidate is satisfiable.
It does not compute the common minimum and never queries MCSP.

For a single formula, branch on the next variable being 0 or 1. Simplify the
two child formulas, run the selector, and retain the corresponding *original
restricted child* and assignment bit. Discard the large packing formulas
before the next step. Repeat at most once per original variable, then check
the accumulated assignment against the original formula. SAT remains true
along some chosen path exactly when the original is satisfiable. Child sizes
are polynomially bounded by the original input, so the algorithm is in P.

Conversely, if P=NP, first decide the formula. On YES use a universal upper
bound such as 3*2^m for an m-input truth table, by recursive multiplexers and
free constants. On NO use zero. Every F(phi) depends essentially on both z
and the mode bit: at data mask b=0 the data row outputs zero, while the test
row outputs one exactly when z=0. Zero gates compute at most a single input
literal or a constant. The NO cutoff therefore rejects. The formula writer
has polynomial-size output as established in its original construction.

Variants. An advice-using polynomial-size cutoff circuit at each input length
similarly yields 3-SAT in P/poly. The selector circuit can carry advice for
all polynomially bounded intermediate lengths. Conversely 3-SAT in P/poly
provides cutoffs by the YES/NO rule above. If a randomized budget estimator
is correct on each formula with probability at least 2/3, the median of
independent budgets amplifies the classification probability: all incorrect
budgets lie on the opposite side of the single true minimum. Use O(log n)
repetitions and a union bound over comparisons on the n self-reduction steps.
The final assignment verification gives an RP algorithm for 3-SAT. In the
other direction, an RP SAT algorithm yields a randomized budget estimator.
The argument is uniform over adaptive child choices using fresh randomness.

Scope. The actual ordered, unpadded fixed_mask writer is part of the theorem,
not an unspecified compiler. Input order, repeated clauses and tautologies
are allowed. An input pass that sorts/deduplicates clauses, or the separate
one_seed_bit.canonical_formula pass requiring exactly M variables and 2M
clauses, changes the polynomial whose coefficients were analyzed. The
construction here by itself does not settle either variant. The companion
canonical construction proves the same selector conclusion for the one-bit
writer using a different dense padding argument. General MCSP remains open.

Reproduction. python check_orbit_pair.py --native ../../round5/native checks arbitrary
labels, field shapes, and translations on 32 constructed pairs. The smallest
native mixed pair has 4 variables and 256 clauses, uses 9-bit field elements,
58,464 program gates, 24 address bits, and a period of 1,048,576 rows.
Horner evaluation was cached once per field element, then all addresses in
that period were checked. It repeats 16 times. The Lean component proves
the general circuit transfer and cutoff comparison. The packing of clauses
and the polynomial-time SAT algorithm are proved mathematically above.

Context. Selman's work on P-selective sets gives the general framework.
https://doi.org/10.1016/0304-3975(82)90039-1
The project’s fixed-clock native writer and the previous masked hardness result
are included or described in SAT-MCSP-proofs-and-checks.zip.

<a id="selection-headerandrobustness"></a>

### 4.11  Public headers and robust NO cases

Let a polynomial-time pairing of source formulas preserve their two respective
SAT answers and produce body tables T0,T1 related by complementing one
primary x_e. Both formula encodings in this archive have this property.


<a id="selection-headerandrobustness--1-a-common-public-header-costs-one-gate-to-align"></a>

#### 1. A common public header costs one gate to align.

Allow any header table H of the same shape, possibly chosen from common
dimensions and arbitrarily complicated. The ordinary output is

          D_i(t,x) = if t then T_i(x) else H(x).

The substitutions x_e <- x_e XOR t, with t and the remaining coordinates
unchanged, exchange D0 and D1 and are involutive. Compute the substituted
primary with one XOR gate before the original circuit. This gives
|C(D0)-C(D1)|<=1 for unrestricted B2. It is irrelevant whether H depends
on x_e or possesses any symmetry. For a data slice selected by a Boolean
function b(y) of new address bits, cost C(b)+1 similarly suffices. Other
public slices must be identical on the two sides when b(y)=0.

If a proposed gap reduction with these headers sent every YES to a table of
size <=s(phi) and every NO to one of size >s(phi)+1, its polynomial cutoff
function would give a polynomial SAT algorithm. For a mixed pair, a YES
cutoff <= the NO cutoff would give C(D_NO)<=C(D_YES)+1<=s(NO)+1, a
contradiction. Hence larger-cutoff selection and ordinary SAT self-reduction
apply. For an integral cost loss d, replace 1 by d in this argument. This
allows a different common header on different input shapes. The one-gate
bound is sharp for general pairs: use T0(x)=H(x)=x, T1(x)=not x. The two
outputs are x (zero gates) and x XOR t (one gate).


<a id="selection-headerandrobustness--2-a-few-table-discrepancies-also-suffice-for-robust-no-cases"></a>

#### 2. A few table discrepancies also suffice for robust NO cases.

Suppose a polynomial-time paired encoder outputs arbitrary total tables
U,V on a common address space. Suppose there is a signed input permutation
tau with dist(U o tau,V)<=r, and the NO guarantee is that every size-<=s(NO)
circuit disagrees on strictly more than r rows. On YES assume an exact
circuit at size <=s(YES). Applying tau or its inverse to the YES circuit
gives a circuit of that same size with <=r disagreements on NO. The NO
guarantee then forces s(YES)>s(NO), as before. If the YES error can be e,
strict NO distance >r+e suffices by the triangle inequality. The comparison
algorithm need never find the permutation or evaluate a circuit.

In particular one can change any r_i values of each of the two canonical
target bodies before emitting them. The changed bodies are within r_0+r_1
rows after the original input complement. A promise requiring more than
this many NO disagreements cannot obtain hardness from such modifications
under P!=NP. All distances here are counts of truth-table rows.

<a id="paired-algebra"></a>

### 4.12  Algebraic identities for the paired cutoff constructions

`CutoffAlgebra.lean` checks both field-evaluation identities used to pair the native and canonical encodings. It imports only `Std` and quantifies over a commutative ring of characteristic two. The algebraic laws come from Lean's bundled `Lean.Grind.CommRing` and `Lean.Grind.IsCharP R 2` structures.

| Theorem in `CutoffAlgebra` | Statement checked by Lean |
|---|---|
| `native_pair` | Changing the pin by $r$ agrees pointwise with translating the field argument by one, for switch monomial $rX^{4^d}$. Constant clause weights are provided by `Term.constant`. |
| `canonical_pair` | The same equality holds with a naming envelope, corrected three-word pin, any power-of-two block stride, weighted support products, and a power-of-two switch exponent. Canonical clause weights are provided by `Term.corrected`. |
| `powTwo_add`, `factor_invariant`, `weightedSum_invariant` | Repeated squaring gives Frobenius additivity. Every $X^{4^j}+X^{2\cdot4^j}$, every selected product, and their sum with translation-invariant weights is invariant under $X\mapsto X+1$. |
| `supportProduct_expansion`, `exponents_nodup`, `expanded_supports_disjoint` | The product evaluates to its base-four monomial expansion. Every exponent occurs once within a mask and distinct equal-width masks have disjoint exponent sets. `choice_exists`, `exponent_positive` and `exponent_lt` give a monomial for every mask and the range $0\lt e\lt 4^d$ for nonempty masks. |
| `localBlock_invariant_iff` | The polynomial $a+bX+cX^2+eX^4$ is invariant exactly when $e=b+c$. |
| `Coefficients.eval_translate`, `Coefficients.completed_invariant` | On a tree of $2^h$ coefficients, transform both halves and add the high half entrywise to the low half. The resulting polynomial evaluates to $Q(X+1)$. Appending the high block $Q+Q(X+1)$ to the original low block yields an invariant polynomial. |

The source checks algebraic evaluation and formal integer monomial support. The paired CNF construction, literal bit layout, parsing and cost analysis are in the accompanying mathematical arguments. The coefficient-tree recurrence models the low/high transform underlying the implementation.

With the pinned Lean 4.36.0 installed, issue the following command from this directory.

```text
lean +leanprover/lean4:v4.36.0 CutoffAlgebra.lean
```

The supplied audit records a replay with the repository's pinned `lake env lean`. All 19 audited statements depend only on Lean's standard `propext`, `Quot.sound`, and, for some proofs, `Classical.choice`. An exit status of zero checks all definitions and theorems in the file. [Lean source](../../sources/rounds-4-7.md#src-round6-algebra-cutoffalgebra-lean) [Audit](../../sources/rounds-4-7.md#src-round6-algebra-cutoffalgebra-audit-txt)

<a id="selection-dependencies"></a>

### 4.13  Replaying the signed-orbit cutoff selector

Run `lake build` here with the pinned Lean 4.36.0 toolchain to check both top-level modules. The package includes all eleven imported source modules and the Apache-2.0 license. Its Lake manifest has no package dependencies. The clean Windows build of `OrbitSelector` completed all 26 jobs. Its six exported statements each report only `propext` and `Quot.sound` under `#print axioms`. Source hashes and the observed compiler commit are recorded in `OrbitSelector.audit.txt`.

Nine `McspLean` modules come from public commit `0d4bc4081e7a5dc2100ec667f329027783d4c728`. The two additional local modules are `PartialCompletionBounds.lean` and `LiteralRepair.lean`, copied unchanged from the previous verified replay package. The only direct import of the new module is `McspLean.LiteralRepair`. [Pinned public sources](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean)

The Lean result applies whenever the two constructed scalar bodies are reversible signed projections of one another and their source membership decisions are correctly represented at the proposed cutoffs. It proves the strict order on mixed pairs and correctness of choosing the larger cutoff, with ties going left. The concrete CNF packing, field identity, polynomial running time and SAT self-reduction are established in the accompanying mathematical argument.

`HeaderSelector.lean` adds the selector theorem for bidirectional cost transfer with additive loss $d$ when NO excludes all circuits up to the proposed cutoff plus $d$. It also constructs a one-gate XOR substitution on two distinct existing primaries and proves bidirectional loss one after appending an arbitrary common header. The public-header and substitution theorems use the standard `Classical.choice` axiom through the included parity-inlining construction. Its four other axiom reports list only `propext` and `Quot.sound`. The clean build and source hashes are recorded in `HeaderSelector.audit.txt`.

<a id="selection-sparsematchings"></a>

### 4.14  Ordinary scalar minimization on sparse labelled graphs

Let $C(H)$ count gates over all two-input Boolean operations, with arbitrary fanout and a signed or constant scalar output. The inputs to MCSP are explicit truth tables. A square bipartite adjacency matrix on $2^q$ vertices per side is the truth table of a scalar function on $2q$ bits. Vertex labels are the input bit strings.

Two deterministic reductions preserve large gate budgets.

* **Exact.** Ordinary MCSP reduces to ordinary scalar minimization on labelled graphs consisting of equally sized, disjoint complete bipartite components. For any fixed $`\rho\gt 0`$, the target may have at most $M^{1/2+\rho}$ ones in its $`M`$-bit table. All graphs at each output length are isomorphic, and the circuit size changes by an exactly known additive term.
* **Additive gap.** For an $`N=2^n`$-bit input and an effectively fixed constant $K$, distinguishing $C(H)\le s$ from $`C(H)\gt s+K(n+1)`$ reduces to one ordinary scalar MCSP query on the graph of a permutation. The table has at most $16N^2$ entries, one positive entry per row and column, and positive entries are separated by Hamming distance $\Omega(n)$ for every payload $H$. The resulting perfect matchings vary only by swaps on a fixed collection of disjoint $2\times2$ blocks.

The exact result embeds the circuit complexity of an arbitrary labelled payload. The gap result embeds it to within $O(\log N)$. In particular the lower bounds apply to every candidate circuit, including ones unrelated to the exhibited encoder. These reductions do not establish an NP-hard source problem for unrestricted MCSP.


<a id="selection-sparsematchings--exact-reduction-to-uniform-biclique-components"></a>

#### Exact reduction to uniform biclique components

Take a nonconstant $`H:\{0,1\}^n\to\{0,1\}`$, and $k\ge0$. The left vertex is $(x,t,a)$ and the right vertex is $(z,u,b)$, where $x,z$ have length $n$, $a,b$ have length $k$, and $t,u$ are bits. Declare adjacency when

```math
a=b\quad\text{and}\quad t\oplus H(x)=u\oplus\mathrm{Parity}(z).
```

Each vertex receives a $`(k+1)`$-bit label from its side of these equalities. For every label, exactly $2^n$ vertices on each side have that label. Thus the graph is a disjoint union of $2^{k+1}$ copies of $`K_{2^n,2^n}`$. Its unrestricted scalar size is exactly

```math
C(G_H)=C(H)+n+2+2k .
```

To see this, adjoining one fresh bit to the output by XOR costs exactly one gate for a nonconstant base. At the zero cofactor the old function is recovered. Every circuit must read the essential new bit at a gate, because the output is neither constant nor a literal of the new bit. Fixing that input makes at least one gate unary or constant, which can be bypassed at every consumer. An optional output negation has zero cost. This charges the $n+2$ fresh bits $t,u,z$. Adjoining a fresh equality by $`f\land[a_i=b_i]`$ costs exactly two more gates. Fix $`b_i=0`$, giving $`f\land\neg a_i`$, then fix $`a_i=0`$, giving $f$. Both cofactors are nonconstant and the fixed input is essential at each step. The two-gate construction computes XNOR and AND. These charges compose for all $k$. The proof works even when some of $`H`$'s displayed inputs are dummy.

Take $k=cn$ for any positive fixed integer $c$. The square table has $M=4N^{2(c+1)}$ entries and $2^{(c+2)n+1}$ ones. Choosing $1/(2(c+1))\le\rho$ gives the promised bound. A square bipartite graph with all vertices nonisolated needs at least $\sqrt M$ edges. The target has exactly known biclique cover number $2^{k+1}$, Boolean rank $2^{k+1}$, and ordinary rank $2^{k+1}$ over every field. Taking $k=0$ even fixes all three quantities to two. Computing the gate minimum on these labelled tables at cutoff $s+n+2+2k$ decides the original instance at cutoff $s$. For a constant source, recognized by scanning its table, emit any fixed YES instance in the target family. Malformed source encodings can be sent to a fixed NO instance.

This is also a lower bound at polynomial gate budgets for the worst and typical labellings in the image. For a uniform $H$ and all large $n$, standard counting gives $C(H)=\Omega(2^n/n)$ except with probability $2^{-\Omega(2^n)}$. For example, circuits with at most $g=\lfloor2^n/(32n)\rfloor$ gates can be padded and encoded using at most $g(4+2n)+n+2$ bits for large $n$. All the resulting graphs have the same unlabelled components and degrees, and have size $\Omega(M^{1/(2(c+1))}/\log M)$ with that probability. Existence and typical hardness here use counting. The many-one reduction itself is deterministic and works on every source table.


<a id="selection-sparsematchings--a-linearly-computable-bijection-with-a-distance-separated-graph"></a>

#### A linearly computable bijection with a distance-separated graph

We need a binary linear permutation $A$ on even $m=2r$ bits such that the graph code $`\{(s,As)\}`$ has distance at least $\epsilon r$ and a circuit with $O(r)$ full-basis gates computes all its output bits. The construction is deterministic in $2^{O(r)}$ time, sufficient for the explicit-table reduction.

Spielman's Theorem 19 constructs binary linear codes of rate $1/4$, positive relative distance, and linear-size encoding circuits, on a geometric family of message lengths. Use the first available message length $r'\ge r$, then set its unused inputs to zero. For all sufficiently large $r$, $r'\le2r$. This gives a linear encoder $`E:\{0,1\}^r\to\{0,1\}^{\ell}`$ with $4r\le\ell\le8r$, an $`O(r)`$-gate circuit, and a fixed $`\delta\gt 0`$ such that each nonzero encoded vector has weight at least $\delta\ell$. Fixed finite gate types and bounded arities in the encoder construction translate into a constant number of full-basis gates. [Spielman, 1996, Theorem 19 and the encoding recursion](https://www.cs.yale.edu/homes/spielman/Research/ITsuperc.pdf)

Select $r$ distinct output coordinates of $E$ uniformly, writing $T$ for this square puncturing. Let $0\lt \epsilon\lt 1/2$, and let $`h_2`$ be binary entropy. For a fixed nonzero $w$, the event $|Tw|\le\lfloor\epsilon r\rfloor$ requires some $r-\lfloor\epsilon r\rfloor$ sampled coordinates to all be zero. Exposing positions in random order without replacement bounds its probability by

```math
2^{r h_2(\epsilon)}(1-\delta)^{(1-\epsilon)r}.
```

There are at most $`2^{r h_2(\epsilon)}`$ nonzero vectors of weight at most $\epsilon r$. Choose $`\epsilon\gt 0`$ so small that $`2h_2(\epsilon)+(1-\epsilon)\log_2(1-\delta)\lt 0`$. The union bound gives a puncturing satisfying

```math
|w|+|Tw| \ge \epsilon r \qquad(w\ne0).
```

Find one by trying all $\binom{\ell}{r}\le2^{8r}$ subsets and checking the $2^r-1$ nonzero vectors. Selecting output wires costs zero gates, so $T$ still costs $O(r)$. The finitely many smaller arities admit a direct treatment or a change in the fixed constants.

On two $`r`$-bit halves put

```math
U=L\oplus TR,\qquad V=R\oplus TU,\qquad A(L,R)=(U,V).
```

This is a bijection with inverse $`R=V\oplus TU,\ L=U\oplus TR`$, using at most two copies of the circuit for $T$ plus $2r$ XOR gates in either direction. Let $a$ be the actual gate count of the exhibited forward circuit. If $R\ne0$, then $|L|+|U|\ge|TR|$, hence $|L|+|R|+|U|+|V|\ge\epsilon r$. Otherwise $`U=L\ne0,\ V=TU`$, and the same lower bound follows. Linearity gives this distance between any two distinct graph words.


<a id="selection-sparsematchings--embedding-an-arbitrary-table-by-disjoint-switches-of-a-perfect-matching"></a>

#### Embedding an arbitrary table by disjoint switches of a perfect matching

Choose $m$ to be the smallest even integer at least $n+1$, so $m\le n+2$. Fix a standard unit output vector $e$ of length $m$. Set $v=A^{-1}e$ and choose any coordinate $i$ with $`v_i=1`$. For $`s\in\{0,1\}^m`$, remove coordinate $i$ from $`s\oplus s_i v`$, and take the first $n$ remaining bits as $L(s)$. Compute $L(s)$ with at most $m-1$ XOR gates. It is invariant under $s\mapsto s\oplus v$ and admits a section given by fixed zero bits and unchanged primary inputs.

Define

```math
\pi_H(s)=As\oplus e\,H(L(s)),\qquad F_H(s,t)=[\,t=\pi_H(s)\,].
```

On each pair $`\{s,s\oplus v\}`$, both outputs are either unchanged or interchanged because their original values under $A$ differ by $e$. Different pairs use disjoint output pairs. Hence $`\pi_H`$ is a permutation. Each difference of two graph words has had at most the single binary output coordinate $e$ changed, so the new minimum distance is at least $\epsilon r-1$. The table has exactly $2^m$ ones in $2^{2m}\le16N^2$ positions. More precisely, two source truth tables differing on $b$ rows yield target matrices differing in exactly $2^{m-n+1}b$ entries, because every source row has exactly $2^{m-n}$ preimages under $L$, and each changed row moves a single one.

The unconditional, instance-by-instance scalar complexity bounds are

```math
C(H)-a\ \le\ C(F_H)\ \le\ C(H)+a+3m-1 .
```

For the upper bound, compute $As$, $L(s)$, $H(L(s))$, and one XOR to change the chosen bit. Compare the two $`m`$-bit words with $m$ XNOR and $m-1$ AND gates. For the lower bound, given $x$ place it in the fixed section $s(x)$ of $L$, putting zero at coordinate $i$ and in any one spare data coordinate. A circuit for $`F_H`$ at the inputs $(s(x),A s(x)\oplus e)$ produces exactly $H(x)$. Preparing $A s(x)$ uses at most $a$ gates. Its last output sign, the fixed inputs and the selected wires are free in the specified basis. This extraction applies to every circuit for $`F_H`$.

Use the target cutoff $s+a+3m-1$. YES follows from the upper bound. If the source requires more than $s+2a+3m-1$ gates, its target exceeds the cutoff by the lower bound. The writer knows $a$ from the constructed circuit and $a=O(n+1)$ with uniform constants. Thus one fixed $K$ suffices in the claimed additive-gap promise. At a fixed multiplicative gap $1+\eta$, the reduction applies as soon as $\eta s\ge 2a+3m-1$, in particular for growing polynomial cutoffs in $N$. The proof leaves an additive interval for exact source instances on matchings. The biclique reduction above has no such interval.

All matching supports have the same row and column degrees, full matrix rank, and the same maximum biclique cover number. The Hamming separation additionally holds on the actual binary address strings. Counting sources as above supplies examples in this family needing $\Omega(\sqrt M/\log M)$ scalar gates, where $M=2^{2m}$, despite these common support properties. Making an arbitrary SAT or Set Cover instance select the small-circuit and large-circuit sides of this high-budget promise is the unresolved reduction step.


<a id="selection-sparsematchings--finite-replay"></a>

#### Finite replay

Run `python check_sparse.py`. It verifies the graph components and source projection for all 254 nonconstant three-bit payloads with zero, one and two block-address bits. It checks every one of the 256 three-bit payloads on perfect matchings of order 16. At order 256 it exhausts the puncturings of a short simplex encoder, obtains branch distance four, and checks all pairs of graph words for 32 payloads with six or seven data bits. The smallest observed distance after a switch is three. The tests also check both the source extraction and the exact Hamming-distance multiplier. These finite checks use the short encoder in the script. The linear-size asymptotic encoder and the gate bounds follow from the arguments above.

`MatchingSwitch.lean` proves the two-round map has the displayed inverse, its graph inherits the systematic distance of the underlying encoder, and perturbing a common output coordinate loses at most one unit of distance. It also proves the general row switch involutive, establishes a two-sided inverse for the switched permutation, and verifies the source-bit extraction on any valid section. A clean Lean 4.36.0 build of the seven exported theorems completed ten jobs using only `AffineMaps.lean`, `AffinePairTest.lean` and `B2Circuit.lean` from the pinned public project. Axiom reports and the source hash are in `MatchingSwitch.audit.txt`. The puncturing construction, gate-count inequalities and polynomial-time bounds are paper arguments. [Pinned source dependencies](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean)

<a id="selection-bilinear-graphs"></a>

### 4.15  The first two unrestricted circuit sizes of a connected bilinear graph table

Let $G=(U,V,E)$ be a connected simple bipartite graph with at least one edge and $p=|U|+|V|$. The scalar table on $p$ bits is

```math
f_G(x,y)=\bigoplus_{uv\in E}x_u y_v.
```

Use gates from the full binary Boolean basis, unrestricted fanout and free output polarity. All vertices are essential inputs. Merge vertices on the same side with equal neighborhoods until each neighborhood on each side is unique. Write $`G_*`$ for the resulting graph, and $`P_i`$ for the path on $i$ vertices.

**Theorem.** The ordinary minimum is $p-1$ if $`G_*=K_2`$. It is $p$ if $`G_*`$ is $`P_4`$ or $`P_5`$. On every other connected graph the minimum is at least $p+1$. The test uses only neighborhood comparison and recognition of two paths.


<a id="selection-bilinear-graphs--folding-a-pair-of-equal-neighborhoods"></a>

#### Folding a pair of equal neighborhoods

Let $u,v$ have the same neighbors. The two contributions to the polynomial depend on them only through $u\oplus v$. Adding one XOR gate to any circuit for $G-v$ computes $`f_G`$. Conversely set $v=0$ in an optimum circuit for $`f_G`$. At least one of its gates consumes this essential input. After restriction that gate can be replaced by a constant or signed wire. Signs are absorbed into consuming gate operations or the output. The result is a circuit for $G-v$ with at least one gate removed. Each fold therefore lowers minimum size and arity by exactly one. Removing a duplicate row in an incidence matrix preserves equality and inequality of the remaining columns, as its retained copy has the same entries. This gives the same reduced matrix whichever side is processed first.


<a id="selection-bilinear-graphs--gates-at-the-essential-variable-lower-bound"></a>

#### Gates at the essential-variable lower bound

Trim an optimum circuit to the live single-output cone. Use only gates with two distinct operands and which depend on both operands. Unary operations and constants can be absorbed as above. The cone has $p+g$ nodes and $2g$ operand uses. Every node except the output has at least one outgoing use. Hence $g\ge p-1$, and equality gives a read-once formula.

A read-once formula of polynomial degree at most two has its quadratic interaction graph equal to a disjoint union of complete bipartite graphs and isolated vertices. Here the interaction graph joins two variables when their quadratic coefficient over $`\mathbb F_2`$ is one. At an XOR-type root, the graphs on the two disjoint sets of inputs simply take disjoint union. Every other essential binary root can be written as the product of two signed child values plus a constant. On disjoint variable sets, the degree of a nonconstant product is the sum of degrees. In this case both children are affine, and their nonzero linear supports form the two sides of a biclique. This proves the claim by induction. For connected $G$ it forces one biclique. Conversely, multiplying the two parity sums for a biclique takes $p-1$ gates. Its reduced graph is $`K_2`$.


<a id="selection-bilinear-graphs--a-circuit-with-one-extra-gate"></a>

#### A circuit with one extra gate

By folding, assume now that $G$ has distinct neighborhoods. Suppose $g=p$ is optimal. The arc count leaves a single node with two outgoing uses. All other nonoutput nodes have one.

A proper group of variables $D$ feeding the rest of the circuit only through one bit $h(D)$ has a useful property here. Write the computed function as

```math
h(D) A(W)+B(W),\qquad W=(U\cup V)\setminus D .
```

Connectedness supplies an interaction edge from $D$ to $W$. Both $h$ and $A$ are nonconstant. Their variables are disjoint and no monomial involving $D$ cancels against $B$. Their degrees must therefore be one each. Every variable in $D$ is essential, so it appears in the linear part of $h$. Each has the same nonempty neighborhood in $W$, and there are no edges internal to $D$. Hence a proper such group contains at most one vertex in the reduced graph.

All variables feeding the unique shared node run only through that bit. A shared internal gate requires at least two private inputs in the read-once tree feeding it. If those are all the inputs, the output is a unary function of the shared bit and the suffix can be removed. If they are a proper subset, the preceding argument rules it out. Thus the shared node is a primary input $z$.

Follow its two uses to their first reunion. The two paths cannot split again. If the reunion precedes the output, all inputs below it feed the remaining circuit through its one bit. A proper group of at least two inputs is impossible by the same argument. A group consisting of $z$ alone computes a removable unary function, and a group containing every input would make the suffix removable. Therefore the reunion is the output. Its arms are read-once functions $h(z,D)$ and $k(z,W)$ on disjoint sets of private variables $D,W$.

**XOR-type root.** There are no edges between $D$ and $W$. Set the other arm's private inputs to zero. Each arm then equals the corresponding restriction of $`f_G`$ up to a unary function of $z$, so its degree is at most two. The preceding read-once result applies to each arm. If an arm has any private vertices, its induced graph together with $z$ is connected, since private vertices have no route to the other arm except at $z$. Each such arm induces one biclique. Within an arm, the side opposite $z$ can have only one vertex, since all of those neighbors would have identical neighborhoods in the whole graph. On $`z`$'s side there can be at most one private vertex for the same reason. Thus the arms are paths of length one or two starting at $z$, allowing an empty private arm. The connected, non-biclique, reduced possibilities are exactly $`P_4,P_5`$.

**Product-type root.** Absorb signs to write the output as $h(z,D)k(z,W)+c$. If an arm contains no private variable, one value of $z$ makes the output constant. Every quadratic edge avoiding $z$ would survive this restriction, so $G$ is a star. Assume both private sets are nonempty. If there is a $`D`$-to-$`W`$ quadratic edge, its coefficient survives at both values of $z$. In each slice both factors are affine in their private variables, by disjointness and degree two. Their two coefficient vectors have the same nonzero outer product at both $`z`$-values. Over $`\mathbb F_2`$ this fixes each vector. Every private input is essential, so each vector is all ones on its own private set. Hence all $`D`$-to-$`W`$ edges are present and $z$ joins uniformly to each private side or to none of it. Joining both would form a triangle, and joining neither would isolate $z$ in the graph. Thus $G$ is a biclique.

If there is no $`D`$-to-$`W`$ edge, at each value of $z$ at least one factor is constant, since two nonconstant factors on disjoint variables produce a mixed monomial. An edge internal to $D$ would survive in both slices and force the $W$ factor to be constant one in both, contrary to essentiality of $W$. The same holds for edges internal to $W$. All edges must meet $z$, giving a star again.

Finally a path $a,b,c,d$ is computed by $b(a+c)+cd$ in four gates. A path $a,b,c,d,e$ is computed by $b(a+c)+d(c+e)$ in five. Neither path is a biclique. The folding identity gives all claimed minima.


<a id="selection-bilinear-graphs--a-restriction-on-deterministic-reductions-for-all-cutoffs"></a>

#### A restriction on deterministic reductions for all cutoffs

On $q$ input bits every homogeneous bipartite bilinear table has size $O(q^2/\log(q+1))$. For $q\ge4$, divide the first side into blocks of $`\lfloor\log_2 q\rfloor`$ variables and form all subset parities of each block in at most $`2^{\lfloor\log_2 q\rfloor}`$ XOR gates per block. Each vertex on the opposite side sums at most one precomputed parity per block, multiplies by its own bit and contributes to the output parity. This gives the bound directly, including unbalanced sides.

At size $s$ there are at most $2^{O(s\log(q+s)+\log(q+s))}$ syntactic circuits, by listing each gate's opcode and two operands and choosing an output. Enumerating up to the synthesis bound gives the *exact* optimum on every such table in $2^{O(q^2)}$ time for all input cutoffs. The table can be evaluated in the same time bound. The algorithm only needs the promise that there is some bipartition giving such a bilinear form. It may enumerate unrestricted circuits without receiving the partition.

If a polynomial-time SAT reduction emitted only these tables, their explicitly printed length gives $q=O(\log n)$ for source length $n$. SAT would have a deterministic $`2^{O((\log n)^2)}`$-time algorithm and $\mathrm{NP}$ would be contained in quasipolynomial time. The conclusion applies at polynomial YES gate budgets too. It leaves the case of arbitrary total tables open.


<a id="selection-bilinear-graphs--finite-verification"></a>

#### Finite verification

The replay constructs polynomial truth tables and invokes a separate general circuit recognizer using Boolean restrictions and unrestricted binary gates. Across all side sizes from one through three, all 253 connected labeled matrices agree, comprising 28 separate row/column permutation classes. Nine labeled matrices have minimum $p-1$, 112 have minimum $p$, and 132 exceed $p$. The proof above handles all sizes.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 3 · [Alternative questions about hardness and exact synthesis, page 1 →](../05-alternative-questions/page-1.md)

<!-- navigation:end -->
