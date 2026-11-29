# A symmetry obstruction for additive generation and ordinary MCSP

An equivariant compiler with a cutoff determined by the input arity, weight and formal rank would put NP in quasipolynomial time. The obstruction already holds for equivariance under permutations of ordinary input coordinates. The output may be addressed by any fixed number of full input addresses.

## Statement

For a finite set \(A\) of nonzero binary vectors, let \(\mu(A)\) be the minimum number of seeds in \(A\) from which repeated additions within \(A\) generate the set. Let \(\rho(A)\) be the dimension of the space with one formal basis vector per element of \(A\), quotiented by the span of the vectors \(e_a+e_b+e_c\) for distinct \(a,b,c\in A\) with \(a+b+c=0\). If the triple system splits into disjoint components with no cross triple, both \(\mu\) and \(\rho\) add over the components. A triangle contributes \((|A|,\rho,\mu)=(3,2,2)\). An isolated point contributes \((1,1,1)\).

Use the NP-complete table language from the companion note. A table must have a strict minority of odd size. Translate its minority support by the XOR of its addresses to obtain \(A\), require \(0\notin A\), and accept exactly when \(\mu(A)=\rho(A)\). When the initial minority size is odd, the addresses of the translated set XOR to zero. We use the established NP-hardness of this language as an input theorem. It follows from the graph reduction of Tancer and Tyomkyn and the companion's compression and centering arguments. [Tancer and Tyomkyn](https://doi.org/10.1017/S0963548325100187)

Fix a constant \(t\ge1\). A polynomial-time compiler writes an ordinary Boolean table \(\Phi(T)\) on \(t\) addresses \(x_1,\ldots,x_t\in\{0,1\}^d\) and a gate cutoff. For every permutation \(\pi\) of the \(d\) bit positions require

\[
\Phi(\pi T)(\pi x_1,\ldots,\pi x_t)=\Phi(T)(x_1,\ldots,x_t).
\]

On inputs whose minority bit is one, allow the cutoff to be any function of \((d,w,r)\), where \(w=|A|\) and \(r=\rho(A)\). This also permits both label counts, since the other is \(2^d-w\). If the compiler is correct on the full language, then \(\mathrm{NP}\subseteq\mathrm{QP}\), where \(\mathrm{QP}=\bigcup_c\mathrm{DTIME}(2^{(\log n)^c})\). The conclusion also holds for bounded \(t\) and up to \(O(\log d)\) additional output address bits fixed by all input permutations.

## 1. Prepare the hard instances

Fix a valid NO core \(C\) with odd size \(c\), zero XOR, no zero vector, and rank \(r_C=\rho(C)\). One can take the companion construction on a fixed unsatisfiable formula. Put \(\Delta=c-r_C\), the number of independent formal relations of the core. Take a fixed even integer \(J\ge\Delta\).

Start with the centered support \(A\) of any valid hard input, of size \(w_0\) and rank \(r_0\). Embed it in its own coordinate subspace. Adjoin \(J\) independent triangle components in separate two-coordinate subspaces. Adjoin \(M=2^b\) isolated addresses, with \(M\) the least power of two at least \(4(w_0+3J+c+20)\). They occupy a separate block and have the form \((1,u)\) for all \(u\in\mathbb F_2^b\), zero on all other blocks. The sum of two such addresses has leading bit zero and zero payload on every earlier component. Different nonzero component blocks do not form a triple together. Each new triangle has zero XOR and the isolated block has zero XOR because \(b\ge2\).

The result has odd weight \(W=w_0+3J+M\), rank \(R=r_0+2J+M\), zero XOR and no zero. Its seed excess \(\mu-\rho\) agrees with that of \(A\). Add zero coordinates as needed so the support is a strict minority, and so \(d\ge F+3\lceil\log_2(W+1)\rceil\), where \(F\) is the fixed number of head coordinates below. Print the table with minority bit one. Since \(b=O(\log(w_0+2))\), this increases the old address length by at most a constant factor and an additive constant. Its full table can be written in polynomial time. In particular \(d=O(\log(|\varphi|+2))\) on the original polynomial-size SAT images. No bound on the edge-to-vertex ratio of the graph reduction enters the proof.

## 2. Construct a NO with exactly the same \((d,W,R)\)

Set

\[
k=W-R-\Delta=w_0-r_0+J-\Delta,\qquad I=W-c-3k.
\]

Then \(0\le k\le w_0+J\) and \(I\ge M-2w_0-c\ge7\). Adjoining \(k\) disjoint triangles and \(I\) isolated points to \(C\) gives total size \(c+3k+I=W\) and rank \(r_C+2k+I=R\). The strict excess of \(C\) persists. The following realization ensures this NO has many coordinate symmetries.

Use a fixed head and three rows of \(p=\lfloor(d-F)/3\rfloor\) payload bits, with the at most two remaining coordinates fixed to zero. In the head allocate independent subspaces for the original coordinates of \(C\), for a two-bit triangle label, for a one-bit isolated-point marker and two associated tag bits, and for six exceptional coordinates. This defines \(F\). An address in the fixed core has its original nonzero head and zero elsewhere.

For tags \(z\) in a set \(U\subseteq\{0,1\}^p\) of size \(k\), insert, for each nonzero \(a=(a_1,a_2)\in\mathbb F_2^2\), the address with triangle head \(a\) and three rows \((a_1z,a_2z,0)\). These three addresses sum to zero. In any triangle among such addresses the three heads must be \(a,b,a+b\) with \(a,b\) independent. Looking at the two row bits in each column therefore forces all three tags to agree there. These are precisely \(k\) separate triangles.

Choose \(i\) in \(\{0,5,6,7\}\) with \(i\equiv I\pmod4\). It is at most \(I\). When \(i>0\), place \(i-1\) independent unit vectors and their sum in the exceptional subspace. The only nonempty dependence in this set uses all \(i\) members. The points are isolated for the triple system and their XOR is zero. To supply the remaining isolates, choose \(V\subseteq\{0,1\}^p\) of size \((I-i)/4\). For each \(z\in V\) insert the four addresses with the isolated marker set, any two associated tag bits, and rows \((0,0,z)\). Each four sums to zero. Two bulk isolates sum to an address missing the required marker and having no other family's nonzero head. Combining distinct families gives nonzero coordinates in two mutually exclusive family blocks. There are no cross triples.

Since \(2^p\ge W+1\), both prescribed tag counts fit. All components XOR to zero, so the result is its own centering. Its weight is the same strict odd minority \(W\). We now choose \(U,V\) to make this NO symmetric.

## 3. Match arbitrary tag counts using one group

In each of the three rows fix the same \(h=\lceil\log_2(p+1)\rceil\) initial positions. Let \(q=p-h\). The group \(S_q\) permutes the remaining positions in exactly the same way in all three rows. It fixes every head and leftover bit. Each such group element is literally a permutation of the \(d\) Boolean coordinates. There is no field multiplication or change of bit basis in this action.

On a single tag, each header and each Hamming weight \(j\) of the remaining \(q\) bits specify an orbit of size \(b_j=\binom qj\). Each \(b_j\) occurs in \(m=2^h\ge q\) distinct orbits. These orbits realize every total weight from zero through \(2^p\). Indeed \(b_0=1\) supplies every total through \(m\). If the earlier orbits realize \([0,L]\), adding the \(m\) orbits of size \(b_j\) gives all of \([0,L+mb_j]\) whenever \(b_j\le L+1\). For \(j\ge1\), \(b_j\le q b_{j-1}\le m b_{j-1}\le L\). Thus choose unions of orbits \(U,V\) of the required cardinalities, independently for the same group. Every coordinate permutation in this copy of \(S_q\) fixes the constructed NO setwise.

## 4. Bound the gate cutoff

At an output tuple of \(t\) addresses, retain the fixed heads, the at most two leftover bits per address, and the three \(h\)-bit row headers per address. This costs \(O_t(\log d)\) input bits. For each of the \(q\) movable column positions the tuple gives a \(3t\)-bit symbol. Its histogram completely classifies the orbit of the tuple under simultaneous column permutation. There are at most \((q+1)^{2^{3t}}\) histograms. All counts can be computed by ordinary Boolean circuits using \(\operatorname{poly}_t(d)\) gates, for example by equality tests and binary addition. The fixed bits and counts occupy \(O_t(\log d)\) bits, so even an arbitrary table on them has a circuit of \(\operatorname{poly}_t(d)\) gates.

Equivariance makes \(\Phi\) of the symmetric NO constant on these tuple orbits. Its ordinary circuit size is therefore at most \(\operatorname{poly}_t(d)\), uniformly as a size upper bound over all such NOs, independently of the compiler's choice of orbit values. Correctness of the MCSP reduction forces its cutoff to be strictly smaller than that size. The padded hard input has exactly the same \((d,W,R)\) and consequently the same cutoff. On the hard inputs we can enumerate every ordinary circuit up to that cutoff and test each against the written table. The total time is \(2^{\operatorname{poly}_t(d)}\), hence quasipolynomial in the SAT length. This proves the claim.

## A shorter proof that also matches the number of triangles

The cutoff may also depend on the total number \(\tau\) of additive triples. Write the three additive statistics as \(u(A)=(w,h,j)\), where \(h=w-\rho(A)\) and \(j=\tau-h\). Four fixed seed-tight blocks, all with XOR zero, realize the following statistics.

| Block | Construction | \(u\) |
| --- | --- | --- |
| \(E_5\) | Four independent unit vectors and their sum | \((5,0,0)\) |
| \(E_6\) | Five independent unit vectors and their sum | \((6,0,0)\) |
| \(T\) | The three nonzero vectors in two dimensions | \((3,1,0)\) |
| \(D\) | The six nonzero vectors in three dimensions other than \(111\), with four isolated parity correctors | \((10,3,1)\) |

In the six-point part of \(D\), the three units generate the three pair sums. The ordinary address span has dimension three, which lower-bounds the formal quotient rank, so \(3\le\rho\le\mu\le3\). Its four triples consist of each pair of units and its sum, together with the triple of all three pair sums. The six addresses XOR to \(111\). In a fresh three-bit block give the four correctors tags \(100,010,001,111\), with old payload zero on the first three and \(111\) on the last. No pair of distinct corrector tags sums to another tag or to zero. All four points are isolated and correct the total XOR. In \(E_5,E_6\) the full set is the only nonempty dependence. These computations prove every entry in the table.

Every difference \(u(A)-u(C)=(\alpha,\beta,\gamma)\) has an integer expansion in the four columns. Take \(z_D=\gamma\), \(z_T=\beta-3\gamma\) and \(s=\alpha-10z_D-3z_T\). Then \(z_{E_6}=s\), \(z_{E_5}=-s\). To \(A\) attach \(-z_i\) disjoint copies of each block with \(z_i<0\). To \(C\) attach \(z_i\) copies of each block with \(z_i>0\). Both sides have the same weight, formal quotient rank and number of triples. All additions preserve seed excess. If the common weight is even, adjoin one extra triangle on each side. The XOR remains zero. Coefficients and copy counts are computable in polynomial time and have size \(O((w+1)^2)\), because any pair occurs in at most one additive triple.

An arbitrary number of disjoint copies of each fixed block \(L\) is represented as \((a,(a_mz)_{m=1}^{\dim L})\) for \(a\in L\) and tags \(z\) from a set of the required size. Use independent fixed head subspaces for the different block types. For a triple, the three heads from its block must be \(a,b,a+b\); independence of \(a,b\) forces equality of all three tags, one column at a time. A single copy has zero XOR since \(L\) does. The source-side padding can take the first required number of tags. On the bad side, each tag set is a union of orbits of the same coordinate permutation group from Section 3. There are a fixed number \(m\) of tag rows depending only on the four blocks. After choosing the number \(F'\) of fixed head bits for the bad core and blocks, pad the hard-input arity so \(p=\lfloor(d-F')/m\rfloor\) satisfies \(2^p\) greater than every copy count and \(2^d>2W\) for the common weight \(W\). The at most \(m-1\) leftover coordinates are fixed to zero. Accommodating the hard input's own old coordinates still takes \(d=O(\log N)\) for original table length \(N\). Section 4 now applies with \(m t\) bits per movable output column. This proves the same quasipolynomial consequence for cutoffs depending on \((d,w,\rho,\tau)\).

The same integer argument applies to any fixed vector of polynomially bounded, polynomial-time computable additive invariants of the abstract triple system for which the difference between a hard input and the fixed bad core belongs to the integer span of finitely many fixed seed-tight zero-XOR blocks. A fixed integer matrix admits a fixed Smith normal form, giving polynomially bounded coefficients on its generated lattice. Include weight among the matched statistics and a shared odd tight block for the parity adjustment.

## How much symmetry can faithful vertex labels retain?

Index \(2^\ell\) possible graph vertices by \(x\in\mathbb F_2^\ell\), with \(\ell\ge6\). Suppose \(b(x)\in\mathbb F_2^D\) has no nonempty zero sum of up to six distinct labels. The compression in the companion note obtains \(D=O(\ell)\). Requiring index symmetries to lift to affine maps in the label space gives the following separate bounds.

* If every permutation of the \(\ell\) bit positions lifts, then \(D\ge\binom\ell2-\ell-1\).
* If every affine index permutation lifts, the exact minimum is \(D=\ell+\binom\ell2\).

For the first bound, restrict the labels to inputs of Hamming weight two, identified with the edges of \(K_\ell\). The span \(V\) of 1 and the coordinate functions on these edges is \(S_\ell\)-invariant and has dimension at most \(D+1\). For four distinct indices \(i,j,k,l\), some coordinate \(f\) has odd sum on the four cross edges joining \(\{i,j\}\) to \(\{k,l\}\), by four-wise independence. Apply the commuting permutation differences \((1+(ij))(1+(kl))\) to \(f\). Off those four edges at least one transposition fixes the edge, cancelling the result; on the four cross edges the result equals one. Thus \(V\) contains all four-cycle indicators. They span a space of dimension \(\binom\ell2-\ell\). To see this, use the fundamental triangle basis indexed by edges of the complete graph excluding a fixed root. The sum of two such triangles indexed by incident edges is a four-cycle. The graph on basis elements joined by this rule is connected, so these pairwise sums span the even-weight subspace of the basis coefficients. It has codimension one in the cycle space of dimension \(\binom\ell2-\ell+1\). All four-cycles themselves contain an even number of edges.

For the full affine group, define \(V\) on all indices. If every label coordinate were affine, every affine plane would have zero label sum. Choose a coordinate of degree \(r\ge2\). Differentiate in \(r-2\) distinct directions of a highest-degree monomial, giving a quadratic \(q\in V\) with a coefficient of \(x_ix_j\) equal to one. Take two further distinct indices \(k,l\) outside \(\{i,j\}\). The difference under the transvection \(x_i\mapsto x_i+x_k\), followed by that under \(x_j\mapsto x_j+x_l\), gives exactly \(x_kx_l\). All binary quadratic monomials with distinct indices belong to \(V\) by permutation symmetry. Translations give all linear monomials. These and the constant are linearly independent, proving \(D\ge\ell+\binom\ell2\). This argument uses standard multilinear polynomials as in Reed–Muller evaluation matrices. [Abbe, Shpilka and Wigderson](https://arxiv.org/abs/1411.4590)

For the matching construction let \(b(x)=I+xx^{\mathsf T}\), keeping the upper triangular part of the symmetric binary matrix. Under a coordinate permutation this is a literal permutation of the matrix coordinates. Under an affine change of \(x\) it is an affine transformation of the upper triangular entries, because they give a basis of the linear and quadratic squarefree monomials up to constants. The images affinely span the ambient space by independence of those monomials together with 1. The inverse reindexing therefore shows the lifted affine map is invertible. An odd zero sum with at most five terms would express the identity as the sum of at most five rank-one matrices, which its rank excludes. An even zero sum of \(e\le6\) terms gives \(\sum x_i x_i^{\mathsf T}=0\), and the diagonal gives \(\sum x_i=0\). Translating every vector by \(x_1\) preserves that matrix sum. Form the matrix \(M\) from the remaining \(e-1\) distinct nonzero columns. Its row space is self-orthogonal since \(MM^{\mathsf T}=0\), so \(\operatorname{rank} M\le\lfloor(e-1)/2\rfloor\). A space of this dimension cannot contain \(e-1\) distinct nonzero vectors for \(e=2,4,6\). This proves six-wise independence.

The associated characteristic table then has at least \(2^{\Omega((\log v)^2)}\) rows on \(v=2^\ell\) potential vertices, already under index-bit permutation equivariance. These label assumptions require one map to work across all vertices and all four-point tests. A graph-dependent labeling only needs to preserve that graph's specific edge and triangle incidences.

## A remaining question

Can the same obstruction be proved when the compiler only has to work on the exact, unpadded image of a fixed graph-to-address writer? The symmetric NOs above have the abstract triangle relation of a connected graph whenever the core comes from the graph reduction: triangles can be attached at one common vertex and isolated formal edges attached as pendant edges. Matching this abstract relation does not guarantee that the numerical address set came from the writer's prescribed assignment of vertex labels. A way to test the distinction is to try to realize many symmetric components with that exact label assignment while preserving the circuit-orbit bound. A successful construction would rule out using the numerical embedding alone to escape the obstruction. A positive compiler can instead exploit its particular embedding or break coordinate equivariance.
