# Verification transcript

```text
SAT reductions and gate counts
------------------------------
Vandermonde direct sums: 67. Cayley instances: 6. Anchored full independent transversals checked: 15.
Grouped, copied and connected instances: 6. Edges checked against the public labels: 21865.
Recursive full-basis syndrome circuit: 145 truth/size comparisons.

Rank-weighted search and exact parity sampling
----------------------------------------------
Heavy-subspace tests on 5-label multisets: 3157. Exact binomial conditional-expectation samples: 12. Graphs: 120.
Nonmaximum hidden independent-set comparisons: 1164. Targets strictly larger than the root greedy set: 2.

Independent structural neighborhood search
------------------------------------------
All three-bit maps to 2 addresses: 256 encoders, 608 fitted decoder/graphs, 24 zero slack, 584 positive slack, 572 covers strictly smaller than the hidden support, maximum observed join height 1.
All three-bit maps to 3 addresses: 6,561 encoders, 41,796 fitted decoder/graphs, 1,476 zero slack, 40,320 positive slack, 39,936 covers strictly smaller than the hidden support, maximum observed join height 2.
All three-column XOR maps into four addresses: 64 encoders, 888 fitted decoder/graphs, 288 zero slack, 600 positive slack, 528 covers strictly smaller than the hidden support, maximum observed join height 2.
Seeded six-column XOR encoders: 25 encoders, 7,749 fitted decoder/graphs, 538 zero slack, 7,211 positive slack, 7,047 covers strictly smaller than the hidden support, maximum observed join height 3.
Quaternion ordered products: 1 encoders, 320 fitted decoder/graphs, 3 zero slack, 317 positive slack, 317 covers strictly smaller than the hidden support, maximum observed join height 2.
Q8 has one address orbit, certified height bound 3, actual height 2. On a two-edge matching a zero-skip search attains the minimum cover of size 2.
Nonlinear two-orbit selector: 1 encoders, 76 fitted decoder/graphs, 8 zero slack, 68 positive slack, 68 covers strictly smaller than the hidden support, maximum observed join height 3.
Selector has orbit sizes 2,4, certified height bound 4, actual height 3.
Output-only control: k=1, pivot 0 has no ignored neighbor, the public cover has size 1 and hidden support size 2.
Z5 control: the weight-one bit is ignored although its additive subgroup contains the essential weight-two bit. The edge is positive.
Ordered S3 products: all 1,296 four-letter words pass both face-length bounds, 210 exceed the single-log bound, maximum length 3; the independent mixed-face search passes 3,633 fitted graph/decoder trials.
Three S3 blocks and a parity bit: 262,144 direct Boolean rows, 432 addresses, minimum support of size 9 on a matching; nine genuine ignored appends exceed floor(log2 432)=8.
Dihedral programs with 6, 10, 18 and 34 addresses all have one orbit, including reflection conjugacy classes of sizes 3, 5, 9 and 17.
All checks passed.

Independent subgroup and nonlinear tests
----------------------------------------
Finite-state all-slack search: 559 graphs/labelings, 2,813 eligible independent hidden subspace targets and 2,276 visited public states.
Nonlinear masked encoder: all 64 four-vertex graphs, 75 fitted decoders; toggle-subspace dimensions 1,1,2,1.
Unbounded-slack star family at 17 stars plus 9 isolated essential vertices: root greedy has 26, true J has 34, search returns 43 independent vertices in 4 states (support deficit 9).
Exact rational Fourier sampling: 15,000 labeled occurrences in 3,000 rank-5 bases, 29 sampled points, maximum character error 3137/43500 <= 1/12, all 374 subspaces checked (32 heavy).
Rank-12 heavy-bag control: all 3,600 occurrences reduce to 12 points, and the planted 5/12-heavy space contributes five independent dimensions.
All checks passed.

Finite groups and normal subgroup labels
----------------------------------------
Z12: 28 finite-state searches, 104 eligible hidden subgroups, 6 normal label choices including the identity.
Z4 x Z6: 28 finite-state searches, 347 eligible hidden subgroups, 16 normal label choices including the identity.
Q8: 28 finite-state searches, 114 eligible hidden subgroups, 6 normal label choices including the identity.
A5 x C2: 28 finite-state searches, 68 eligible hidden subgroups, 4 normal label choices including the identity.
F5^2 rational arc sampler: 36 tests, 7000 occurrences, 12 points; all 8 subgroup discrepancies meet 1/12.
All checks passed.

One-sided nonlinear prediction
------------------------------
All 6,561 length-eight ternary address maps and every zero-at-origin decoder: 15552 fitted nonempty graphs; every ignored training subset and held-out subcube
Class pooling on 159 seeded fitted instances plus the mixed negative-singleton control: all index tuples, weighted training pairs, public repaired covers
Nonlinear dimension-one control with 8 distinct singleton classes passed

Nonlinear closed-neighborhood recursion
---------------------------------------
Closed-neighborhood exact search: {'cases': 15552, 'positive deficit': 14652, 'exception branch used': 9198, 'ignored branch used': 1062, 'half-balanced': 15552}
Matching with 256 physical inputs and 130 addresses: 128 strict append steps along the indicated order

Deficiency repair and commutative monoids
-----------------------------------------
unequal Clifford groups: 4864 fitting labelled instances; positive anchor 360, nontrivial group 4864, outside test 3176, positive group-branch 3076
tail-two, period-two: 348 fitting labelled instances; positive anchor 72, nontrivial group 48, outside test 300, positive group-branch 48
cap x parity x OR: 3107 fitting labelled instances; positive anchor 307, nontrivial group 3107, outside test 3086, positive group-branch 586
Cyclic lifts: 81,600 subset evaluations with offsets, modular and transient phases
Degree-free matching repair: 32,768 graph/prediction cases exhaust all five-vertex graphs; the 128-leaf star returns its center when every vertex was predicted negative

Abstract sampling barrier
-------------------------
All 1023 nonempty families of pairs of five vertices: exact Hall minima, upper/lower max flows, entropy swap inequality
One-swap ball: N=90, m=5, d=4, K=426; theorem 33/85; explicit simultaneous error assignment 81/85

Nonbinary signed subset sums
----------------------------
F3^2: {'decoders': 186624, 'nonempty graphs': 146944, 'proper ignored subgroup': 33536}
Z4: {'decoders': 1536, 'nonempty graphs': 1176, 'proper ignored subgroup': 164}
Z5: {'decoders': 3856, 'nonempty graphs': 3112, 'proper ignored subgroup': 0}
Z2 x Z3: {'decoders': 12800, 'nonempty graphs': 10040, 'proper ignored subgroup': 1968}
Order-four obstruction and 1,504 quotient/bag/hidden-subgroup tests passed
Integer conditional expectation: 192 successive draws over F3^2, max subspace mass error 1/8
Exceptional-class guessing: 21,888 further Boolean decoder/column cases

Aperiodic signed sums and base packing
--------------------------------------
Exhaustive multiset checks: {'aperiodic': 889, 'signed': 8079, 'proper nontrivial stabilizer': 1479, 'positive loss': 265}
Disjoint assignment checks: {'instances': 1129, 'multiple primes': 301, 'two disjoint generating sets': 499}

Rank-one reduction and common-factor mixtures
---------------------------------------------
Exhaustive circuit sources: 708 satisfiable, 74 unsatisfiable; all rank-one decisions agree; every three-gate partial certificate and fixed rank-two matrix pass.
Common-factor span: 5088 distinct header/mixture/side tests.
Padded scalar witness control: 4 rank-one vector pairs, minimum combined weight 8.

Ordinary scalar completions
---------------------------
All 3000 four-input functions through three gates tested; three-gate core exclusion and four-gate witness pass; 324 translated product specifications.
Read-once decomposition from truth-table cofactors on 592 matrices: 174 disjoint-biclique supports, no discrepancies.
Hadamard supports: all distances, weights and intersections for r=2..7; all 477 deletions of fewer than half the field size at r=2,3.

Endpoint index gate floors
--------------------------
Eight compact endpoint bits: floor 9; all eight low-input cofactors have floor 8; quadratic coefficient affine dimension 4; normalized two-gate shears {9: 208, 10: 54}.
Nine gates excluded by the earliest low reader; eight-bit core size in [10,11].

All 14 verification programs passed.
```
