# Complete signed-coordinate rigidity at sixteen vertices

At N=16, the polynomial–Hadamard writer has 871,782,912,000 distinct labeled graph tables. Every one lies in a different signed-input/output equivalence class. Each also has trivial signed-coordinate stabilizer. These statements hold in all degree-seven polynomial bases of GF(128).

Here equivalence permits arbitrary permutations and complements of the fourteen primary bits and one output complement. Such operations preserve ordinary minimum circuit size. The converse is a separate issue: this result distinguishes symmetry classes, and says nothing about whether two inequivalent tables have different gate counts. All graphs at this order are double subdivisions of K₄ and satisfy the square-root cover budget.

## A derivative invariant at every dyadic order

Suppose N=2ᵏ, so Q=8N=2ʳ. Write P(X)=ΣpᵢXⁱ, and take the trace pairing on GF(Q). For a two-dimensional binary subspace of the dual, choose an ordered basis a,b and let U be its trace annihilator. The iterated differences in a basis of U give an (r−2)-nd derivative. In the allowed exponent range 0≤i<3Q/8 the only exponents of binary weight r−2 are

    e = Q/4−1,                 f = 3Q/8−1.

The first has its two zero bits at positions r−2,r−1. For the second they are r−3,r−1. The coefficient pₑ is a mandatory first or second row entry. The coefficient p_f is the last vertex's third slot. It is nonzero exactly when label N−1 is cubic.

Let G₁(a,b)=ab²+a²b and G₂(a,b)=ab⁴+a⁴b. The top derivative on U is

    pₑ G₁(a,b)^(2^(r−2)) + p_f G₂(a,b)^(2^(r−3)).

Indeed, choosing a full ordered basis whose first r−2 vectors span U, its Moore matrix has entries uⱼ^(2ⁱ). The inverse matrix is the transpose Moore array of its trace-dual basis, by the trace pairing. The Moore determinant is nonzero, and its square equals itself by cyclically permuting the rows, so it is one. The top derivative of a monomial on r−2 Frobenius factors is the corresponding (r−2)-row minor. Complementary minors in the inverse give the displayed two-by-two expressions on the last two dual vectors a,b. Lower-weight monomials contribute zero. This is the complementary-minor computation of monograph §4.3 applied to both eligible exponents.

An invertible input change in the field variable carries these planes by the inverse trace adjoint. A translation has no effect on this highest derivative. Invertible linear output maps preserve its zero planes. Under a signed primary permutation the mask and field variables stay in their two blocks by the unique affine-mask-subspace theorem in §4.3 of the supplied monograph. Hence any such equivalence maps the two graphs' collections of zero planes onto each other.

Applying the inverse Frobenius to the derivative gives sG₁²+tG₂, where s=pₑ⁸≠0 and t=p_f⁸. For independent a,b, G₁=ab(a+b)≠0 and G₂=G₁(a²+ab+b²). If t=0, there are no zero planes. If t≠0 put λ=t/s. Write b=wa. The equation for a zero plane is equivalent to

    a = λ (1+w+w²)/(w+w²) = λ (1+1/(w+w²)).

For w outside {0,1} the denominator is nonzero. A nonzero a exists unless w is a primitive cube root of unity. Thus there are exactly (Q−2)/6 zero planes at odd r and (Q−4)/6 at even r, dividing the ordered bases by six. Consequently the degree of the largest label agrees in any pair related by the above transformations at a dyadic order. At odd r, the set of nonzero dual covectors belonging to a zero plane is precisely

    S_λ = { λ (1+1/v) : v≠0 and Tr(v)=0 }.

This follows because the image of w↦w²+w is the trace-zero hyperplane; each nonzero v has two preimages. For odd r that hyperplane excludes 1. The formula gives 2^{r−1}−1 distinct covered covectors, with one zero plane through each. In particular at r=7 there are 21 zero planes covering 63 covectors.

## Determining the field permutation at r=7

Write a dual covector a as the seven-bit physical mask with components Tr(aθⁱ), where θ generates the specified polynomial basis. A permutation of the ordinary field inputs induces a coordinate permutation on these dual masks. Every possible nonzero λ is included in the following tests, which allows all values of the two coefficients independently of the graph.

When t≠0, the set S_λ must be sent to another set S_μ by the dual coordinate permutation. Each coordinate of a point set has a seven-entry signature. Entry w counts the points of total Hamming weight w whose specified coordinate is one. A bit permutation must carry the seven signatures to the corresponding seven signatures at the target. For every basis modulus the sorted seven signatures distinguish all 127 values λ. Enumerating all bijections consistent with the individual signatures and checking the full point sets gives only the identity for each λ. Across all 18 moduli there are 2,340 candidate bijections after this necessary test, with exactly 18·127 identities accepted. Artificially swapping the first two coordinates of a target set supplies a positive nonidentity control for each modulus.

When t=0, the single leading term also forces the identity. One can apply the odd-order semilinearity argument of monograph §4.3, since the degree-two last label removes f. The finite replay tests this conclusion separately. Let uᵢ be the dual covectors of the seven coordinate bits and Vᵢⱼ=G₁(uᵢ,uⱼ) for i<j. For a bit permutation σ to work there must be a linear map S on the seven-dimensional field word with S(Vᵢⱼ)=V_{σ(i),σ(j)}; the scalars and common output Frobenius have been absorbed into S. The 21 vectors span the field in every basis tested. Pick an independent seven and enforce their displayed expressions for the remaining vectors. Out of all 7! permutations per modulus only the identity is compatible. This test permits an arbitrary invertible linear output map. The zero-plane count excludes comparison of one t=0 case with a t≠0 case.

There are 18 monic irreducible degree-seven polynomials over F₂. They are also generated directly by ruling out factors of degrees one to three. For each modulus, the program checks the complementary-minor formula on every one of the 2,667 dual planes by summing x³¹ and x⁴⁷ over its annihilator, including the zero vector. This gives 48,006 direct checks of both field words across the polynomial bases. Choosing a different root of the same modulus gives the isomorphic field with the same coordinate constants and the same enumeration.

## Excluding the remaining translations

We have reduced a signed equivalence to an identity field permutation and a possible translation x↦x+c. Comparing mask coefficients yields P₂(x)=B(P₁(x+c)) for a permutation B of field-word coordinates. On the Frobenius doubling orbit of e=31 only the word at e is supported in either polynomial. Its coefficient survives translation. Writing the binary linear map B as a linearized polynomial forces it to be multiplication by one nonzero scalar. A scalar permuting the basis fixes their nonzero sum, so is one. The remaining condition is P₂=P₁(X+c).

The unit case is the eight-branch suffix exclusion in `pascal-rigidity.md`. For c≠0,1 the new census starts with *every* sorted row of size two or three at label 15, with every one of the 1,820 candidate four-old-label sets. There is no special condition on the largest label. Descend by row. At indices j≤i, the contribution of source coefficient pᵢ to target coefficient j is pᵢc^{i−j} when the set bits of j are contained in those of i, and zero otherwise. Once a source row is set, the entire target row at the same address has been determined. Keep only sorted, legal rows with exactly the high-label incidences already imposed. Independently on each side, maintain the old-label subsets consistent with every row so far. A cubic row has no cubic neighbors; a degree-two row has exactly one cubic neighbor. These are necessary conditions, so emptying the search already excludes both actual graphs.

At all 18 moduli and every nonunit shift the search empties by the time it tries row 10. The histogram of the smallest pending row reached is

| Smallest pending row | Nonunit field/modulus cases |
| --- | ---: |
| 10 | 5 |
| 11 | 131 |
| 12 | 945 |
| 13 | 1,118 |
| 14 | 69 |

All 2,268 nonunit cases therefore have zero completions. The 18 unit cases are the same modulus-independent exclusion. The Python suffix checker drops all coefficient indices below row 10 and asserts explicitly that no candidate ever proceeds to row 9. It reproduces every native node count despite the different arithmetic and state representation. The native checker computes within the full sixteen-row representation. Neither implementation needs the stronger constant-word filter for these counts.

For c=0 interpolation identifies the labeled graph. With the field and mask permutations and the field shift fixed to the identity, a mask shift d and output complement ε stabilize a graph table only if ⟨d,P(x)⟩ is constantly ε. For d≠0 it has Boolean degree r−2 by Lemma 1 of monograph §4.3. Hence d=0 and ε=0. The double subdivision of K₄ has exactly 24 automorphisms: each permutation of the four cubic vertices extends uniquely along the subdivided edges. Labeling its sixteen vertices produces 16!/24=871,782,912,000 distinct, mutually signed-inequivalent tables.

## Replay

Run `python -B replay_first_order.py` using the Python standard library. It performs the unit, nonunit and derivative tests. `python -B replay_first_order.py --native` additionally recompiles `SearchShifts.cs` in a fresh temporary directory and checks all rows of `all-shifts.csv`. The optional pass uses a .NET Framework C# compiler on Windows, or `mcs` and Mono. The five previous files of the unit-translation replay are independent of this extension.
