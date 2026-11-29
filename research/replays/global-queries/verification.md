# Verification transcript

```text
[check_global_rows.py]
Port signatures positive [5,5,5,4], neutral [3,3,3,2]; 84 IP and 56 NOR connected cubic predicates and complete row ownerships.
  IP, b=72, t=9, N=5184, neutral marks=132, translated rows=4648, field values at 0,1,37=[2, 0, 30215].
  NOR, b=72, t=9, N=5184, neutral marks=378, translated rows=4704, field values at 0,1,37=[2, 0, 11413].
  IP, b=89, t=15, N=7944, neutral marks=426, translated rows=7408, field values at 0,1,37=[2, 4, 38197].
  NOR, b=89, t=15, N=7944, neutral marks=828, translated rows=7464, field values at 0,1,37=[2, 4, 24056].
All 120 private permutations injective; 1,080 exact scalar sketch factorizations modulo 2, 3, 5.
  S_5, p=2, q=1: 2 fibers, 120 centers, maximum tested nearest distance 3.
  S_5, p=2, q=2: 4 fibers, 120 centers, maximum tested nearest distance 3.
  S_7, p=3, q=1: 3 fibers, 25 centers, maximum tested nearest distance 2.
  F2 row span S_5, degree 1: rank 17, 31 points generate all 89 remaining evaluations.
  F2 row span S_7, degree 2: rank 458, 3186 points generate all 1854 remaining evaluations.
  Integer alternating identities on 1854 seven-point permutations, with nonzero degree-three controls.
IP_3 rectangle maxima by color [8, 4]; NOR top coefficient nonzero modulo 2, 3, 5.
All finite checks passed.

[check_feedback.py]
256 feedback states; 1024 field evaluations; 3325 exact Walsh biases.
32 adaptive parity trees; every leaf discrepancy met the maximum parity-bias bound.
296 literal sorted-row relabelings; four word changes per selected neutral block.

[check_interfaces.py]
2048 complete padded input/switch graphs; two source coefficient masks of sizes 32,16 with shift 384 and one padding mask with shift 72.
1120 exact adaptive interpolation identities over the rationals and four prime fields.

[check_relations.py]
exact scaled basis determinants: 40
primitive multiplier cancellations (total, in, out): (800, 269, 531)
linear discriminants (instances, points, variable A, integer zeros, modular-only zeros, planted hit types): (400, 49, 201, 79, 65, ['exact', 'modular'])
three independent multiples of an unresolved cubic discriminant and variable-leading cap: passed
h= 3  q= 1  beta=1/5        circuit exponent=4/5
h= 4  q= 1  beta=8/57       circuit exponent=49/57
h= 5  q= 2  beta=22/203     circuit exponent=181/203
h= 6  q= 3  beta=14/159     circuit exponent=145/159
h= 7  q= 3  beta=15/202     circuit exponent=187/202
h= 8  q= 4  beta=12/187     circuit exponent=175/187
h= 9  q= 4  beta=38/673     circuit exponent=635/673
h=10  q= 5  beta=11/218     circuit exponent=207/218
h=11  q= 6  beta=50/1097    circuit exponent=1047/1097
h=12  q= 6  beta=52/1251    circuit exponent=1199/1251
h=  20  q= 12  h*beta=0.48767559
h= 100  q= 61  h*beta=0.47519039
h=1000  q=618  h*beta=0.47243960

[check_selector_product.py]
One-block profile systems: 28629; exact equalities: 7; nonconstant baseline counts: 26446.
Physical graphs k=0: 90 vertices, 72 edges, 216 maximal ignored sets, 7776 status checks, 108 equality lines, 1728 thinnings, 13824 probe tuples, 169344 forced labels, largest tested product 27.
Physical graphs k=1: 90 vertices, 72 edges, 216 maximal ignored sets, 7776 status checks, 108 equality lines, 1728 thinnings, 4806 probe tuples, 42066 forced labels, largest tested product 6.
Overlapping neighborhoods: 60 vertices, 60 edges, 81 maximal ignored sets, 144 cross-block duplicated baseline witnesses, 1296 thinnings, 8196 tuples, 50772 forced labels, max tested product 81, weighted sensitivity 1.037037.
Matching: 5 edges, 32 minimum supports, 64 reachable addresses, 32768 complete input/decoder comparisons.

[check_cubic_paths.py]
unary path types and one-affine merger patterns: (11, 938)
terminal-derivative circuits and guard assignments: (64, 3375)
connected cubic controls: 6
full 16,384-row four-mode control tables: 432
pairs with a parity section / varying exceptional corner: 31016 8296

[check_triangle_ratio.py]
2,097,152 rational boxes; certified local ratio at least 119/125.
Weakest box (0, 1570), exact lower endpoint 62988281250/66160506163.

[check_cubic_triangles.py]
Switch: n=12, diamonds=1, isolated triangles=1, copies=2, optimum before/after=32/34.
Switch: n=16, diamonds=2, isolated triangles=1, copies=1, optimum before/after=20/22.
Switch: n=16, diamonds=2, isolated triangles=0, copies=1, optimum before/after=21/22.
Switch: n=10, diamonds=2, isolated triangles=0, copies=1, optimum before/after=13/15.
Local potential: 384 complete starting cuts on 3 cubic graphs. Signed replacements: 4612 conditional optima on 4 graphs. Switched optimum checks: 4.
h=97/7500, gamma=2179299/3145001000, c(0)=1000007/60676744; gamma=0.000692940638.

[prerequisites/check_sparse.py]
276 exact field products; 90 polynomial arrays; 8280 scalar cells
24570 pooled binary row evaluations; 390 cubic relabelings

[prerequisites/check_modular_lifts.py]
390 bounded norm equations, 1400 quadratic sums by both grouping and prefix shifting, 2000 squared-modulus identities and 129 curvature divisibility tests passed.

All 10 programs passed.
```
