# Verification transcript

```text
[check_hard_no.py]
n=1: root UNSAT by DPLL, 8 variables, 18 clauses, 4 byte-for-byte clause-list restrictions.
n=2: root UNSAT by DPLL, 21 variables, 56 clauses, 16 byte-for-byte clause-list restrictions.
n=3: root UNSAT by DPLL, 36 variables, 102 clauses, 64 byte-for-byte clause-list restrictions.
n=4: root UNSAT by DPLL, 47 variables, 132 clauses, 256 byte-for-byte clause-list restrictions.
340 paired public triples: each positive SAT and each negative UNSAT by a second literal-CNF search.
5 adjacent stretch hybrids compared on all 512 complete bit-string/state atoms.
8822 admissible tuples of retained failure masks covered at most half of eight seeds.
12 normalized arity/cutoff/orbit classes of small constructed outputs were answer-disjoint; 11 malformed negatives.
The small permutations have no claimed security. These examples test the encodings and finite combinatorics.
[check_grammar.py]
m=2, primitive modulus 7, 3 different cyclic windows, 64 interval answers verified.
m=3, primitive modulus 11, 7 different cyclic windows, 512 interval answers verified.
m=4, primitive modulus 19, 15 different cyclic windows, 4096 interval answers verified.
m=5, primitive modulus 37, 31 different cyclic windows, 32768 interval answers verified.
m=6, primitive modulus 67, 63 different cyclic windows, 262144 interval answers verified.
m=7, primitive modulus 131, 127 different cyclic windows, 143760 interval answers verified.
m=8, primitive modulus 285, 255 different cyclic windows, 582306 interval answers verified.
1025650 total finite substring tests and 345 factor/length witnesses reconstructed from grammar boundaries.
[check_pascal.py]
65808 nonzero Pascal vectors checked exhaustively through four index bits; two-position classification checked through index 511.
  N=16, Q=128: all 127 nonzero field translations in three labeled graphs, smallest coefficient distance 39.
  N=24, Q=256: all 255 nonzero field translations in three labeled graphs, smallest coefficient distance 63.
1146 literal field checks and nine balanced polynomial controls attained their claimed supports.
[replay_first_order.py]
8 forced high-neighbor pairs; visited pending-row counts {15: 8, 14: 8, 13: 410, 12: 15702, 11: 84460, 10: 25976, 9: 3770}.
0 locally admissible completed pairs at N=16.
Planted admissible identity-control graph accepted through every row exactly once.
Modulus 131: 126 nonunit shifts excluded, node for node.
Modulus 137: 126 nonunit shifts excluded, node for node.
Modulus 143: 126 nonunit shifts excluded, node for node.
Modulus 145: 126 nonunit shifts excluded, node for node.
Modulus 157: 126 nonunit shifts excluded, node for node.
Modulus 167: 126 nonunit shifts excluded, node for node.
Modulus 171: 126 nonunit shifts excluded, node for node.
Modulus 185: 126 nonunit shifts excluded, node for node.
Modulus 191: 126 nonunit shifts excluded, node for node.
Modulus 193: 126 nonunit shifts excluded, node for node.
Modulus 203: 126 nonunit shifts excluded, node for node.
Modulus 211: 126 nonunit shifts excluded, node for node.
Modulus 213: 126 nonunit shifts excluded, node for node.
Modulus 229: 126 nonunit shifts excluded, node for node.
Modulus 239: 126 nonunit shifts excluded, node for node.
Modulus 241: 126 nonunit shifts excluded, node for node.
Modulus 247: 126 nonunit shifts excluded, node for node.
Modulus 253: 126 nonunit shifts excluded, node for node.
2268 nonunit tests. Lowest pending row histogram {10: 5, 11: 131, 12: 945, 13: 1118, 14: 69}.
Modulus 131: 5,040 one-term bit permutations; 127 two-term signatures; 131 compatible coordinate candidates, identities only.
Modulus 137: 5,040 one-term bit permutations; 127 two-term signatures; 130 compatible coordinate candidates, identities only.
Modulus 143: 5,040 one-term bit permutations; 127 two-term signatures; 129 compatible coordinate candidates, identities only.
Modulus 145: 5,040 one-term bit permutations; 127 two-term signatures; 130 compatible coordinate candidates, identities only.
Modulus 157: 5,040 one-term bit permutations; 127 two-term signatures; 130 compatible coordinate candidates, identities only.
Modulus 167: 5,040 one-term bit permutations; 127 two-term signatures; 128 compatible coordinate candidates, identities only.
Modulus 171: 5,040 one-term bit permutations; 127 two-term signatures; 131 compatible coordinate candidates, identities only.
Modulus 185: 5,040 one-term bit permutations; 127 two-term signatures; 130 compatible coordinate candidates, identities only.
Modulus 191: 5,040 one-term bit permutations; 127 two-term signatures; 127 compatible coordinate candidates, identities only.
Modulus 193: 5,040 one-term bit permutations; 127 two-term signatures; 131 compatible coordinate candidates, identities only.
Modulus 203: 5,040 one-term bit permutations; 127 two-term signatures; 133 compatible coordinate candidates, identities only.
Modulus 211: 5,040 one-term bit permutations; 127 two-term signatures; 133 compatible coordinate candidates, identities only.
Modulus 213: 5,040 one-term bit permutations; 127 two-term signatures; 131 compatible coordinate candidates, identities only.
Modulus 229: 5,040 one-term bit permutations; 127 two-term signatures; 128 compatible coordinate candidates, identities only.
Modulus 239: 5,040 one-term bit permutations; 127 two-term signatures; 131 compatible coordinate candidates, identities only.
Modulus 241: 5,040 one-term bit permutations; 127 two-term signatures; 129 compatible coordinate candidates, identities only.
Modulus 247: 5,040 one-term bit permutations; 127 two-term signatures; 131 compatible coordinate candidates, identities only.
Modulus 253: 5,040 one-term bit permutations; 127 two-term signatures; 127 compatible coordinate candidates, identities only.
48,006 plane-derivative pairs checked directly, 90,720 one-term coordinate candidates, 2,340 two-term candidates after signature matching. All 18 planted transpositions recovered.
All first-order checks passed.
[symmetric_recovery.py]
Homogeneous monomial rank: 56 dynamic/direct comparisons.
Complete positive singleton patterns and supports at 1–4 vertices: 116 function/refinement runs, 98 distinct forward calls counted by run.
irregular on 12 vertices: returned unique minimum cover of 5; 479 small-size and 349 large-size collisions; 1975 inconsistent prefixes removed; 159 distinct forward calls of weight at most 4.
parity on 12 vertices: returned unique minimum cover of 5; 453 small-size and 366 large-size collisions; 1894 inconsistent prefixes removed; 162 distinct forward calls of weight at most 4.
Connected degree-three tree: returned unique five-vertex cover, 1253 collisions, 238 distinct forward calls.
Globally asymmetric six-input support: unique minimum cover returned after 218 distinct calls of weight at most 4.
Zero-singleton fallback: verified cover of size at most three.
[check_asymmetric_layers.py]
All 124 asymmetric choices on weight five and unrestricted values at weight six: 1015808 complete physical assignments, 19840 replayed forward answers, 160 distinct queries per family, all of weight at most four. Each has the same verified unique minimum cover of six vertices and exactly that essential support.
[alternating_recovery.py]
All zero-anchored Boolean functions through three vertices: 138; fitting graph/encoder runs 892; search states 2711; distinct forward calls summed by instance 4406.
positive window, 3 stars: depth 1 gives 3, depth 2 gives all 9 leaves; 2 saturation calls, 150 distinct forward queries, 3 residual sets.
alternating parity, 3 stars: depth 2 gives 3, depth 3 gives all 9 leaves; 3 saturation calls, 161 distinct forward queries, 4 residual sets.
positive window, 5 stars: depth 1 gives 5, depth 2 gives all 15 leaves; 2 saturation calls, 461 distinct forward queries, 3 residual sets.
alternating parity, 5 stars: depth 4 gives 5, depth 5 gives all 15 leaves; 5 saturation calls, 662 distinct forward queries, 6 residual sets.
[check_edge_incidence.py]
Guarded CNFs: 81 formulas (65 SAT, 16 UNSAT); exact original and padded cover optima independently checked, largest padded row 359 vertices.
Actual guarded row bits [1, 0]: plus/minus (table entries, shared restriction entries, wrapper gates, cover) [(65536, 4096, 23, 107), (65536, 4096, 23, 113)].
Actual guarded row bits [0, 1]: plus/minus (table entries, shared restriction entries, wrapper gates, cover) [(65536, 4096, 23, 113), (65536, 4096, 23, 107)].
Four numbered row graphs, edge count four per cell: [(16384, 256, 25, 51), (16384, 256, 25, 57)].
Zero-width cell and local-edge fields: [(4, 1, 8, 1), (4, 1, 8, 1)].
Ordered integer interval experiments: 63504; sharpness from delta 0 through 6.
Simulated cutoff pruning: 512 status/slack cases; 2304 safe one-row deletions; 480 cases would lose every true row under the initial batch deletion.
[check_budget_classes.py]
9604 closed integer interval cases agree with explicit witness enumeration.
1024 two-grid scenarios with class-dependent minima retain the planted unique row and obey each class-pair bound.
48 Möbius-ladder edges, 15-vertex independent set, both potential 16-sets refuted, and 14 essential input witnesses.
All nine default program groups passed.
```
