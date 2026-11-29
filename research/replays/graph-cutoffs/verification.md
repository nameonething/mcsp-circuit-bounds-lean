# Verification transcript

```text
Square-root graph family
------------------------
Positive signature [5, 5, 5, 4]; exact independence on 24 switched odd prisms.
b=51 t=21 N=2616: 21 disjoint four-row seams, 2336 affine row shifts.
b=57 t=65 N=3256: 65 disjoint four-row seams, 2976 affine row shifts.
b=64 t=129 N=4104: 129 disjoint four-row seams, 3824 affine row shifts.
All 448 seam/subset cases gave their exact rung footprints and distinct tables within each seam.

Sparse polynomial evaluation
----------------------------
276 exact field products; 90 polynomial arrays; 8280 scalar cells
24570 pooled binary row evaluations; 390 cubic relabelings

Endpoint circuit minimum
------------------------
Independent three-input all-gate enumeration agrees on 218 full-support threshold tests.
The supplied 11-gate schedule matches the index specification on all 256 rows.
Eight inputs, ten gates, all first gates: UNSAT after 250,536 packed partial-table states (199,925 cache hits).
The eight-input endpoint core costs exactly 11 gates.

Static nonlinear training
-------------------------
N=99, r=1, 23 overlapping rows cover every vertex, 300 fingerprints of maximum length 2; 206 honest and 1218 dishonest subsets tested; at most 7/49 ignored vertices detected in any honest test, at most 23 extra vertices in each hash-collision allowance
N=99, r=2, 23 overlapping rows cover every vertex, 300 fingerprints of maximum length 2; 206 honest and 1218 dishonest subsets tested; at most 4/49 ignored vertices detected in any honest test, at most 23 extra vertices in each hash-collision allowance
N=1539, r=1, 378 overlapping rows cover every vertex, 4754 fingerprints of maximum length 2; 378 honest and 0 dishonest subsets tested; at most 9/769 ignored vertices detected in any honest test, at most 29 extra vertices in each hash-collision allowance
5,120 adaptive transcript extensions over all 1,024 labelled graphs on five vertices.

Adaptive representatives
------------------------
892 exhaustive fitting-function/address refinements; 152 positive-defect function/graph pairs
66 independent list checks for all compatible disjunction supports
four paired-star instances: exact recovery with defect two and up to 58 edges on a false input
99-cycle: 155 final addresses, 7652 forward calls, exact cover 50
1539-cycle: 2368 final addresses, 1916038 forward calls, exact cover 770

Sparse prime-field columns
--------------------------
All sparse lines and sparse vectors in dimension three, line/vector pairs: {5: 3660, 7: 16002}; checked every shift, kernel, quotient size and two-step signed lift.
Actual subgroup/residual search: independent set 24/32, greedy 8, 11 nodes, 4 exact residuals, one exceptional ignored label.

Dense repeated prime-field columns
----------------------------------
2194 exact arithmetic-interval tests for primes through 211; 4565 bundle partitions
64 dense basis families over four prime fields; 1152 physical sign bundles

Physical Walsh dictionary and common map
----------------------------------------
Streaming collision certificate: every ternary three-bit encoder, 6,561 maps and 7,191 compatible parity vectors.
Translated-character extractor: 761 public encoders, 6,349 eligible decoder/graph trials, 2,288 joint entropy-rank comparisons.
Tagged 4-to-1 multiplexer on eight coordinates: period codimension 6, 17 modular characters, 34 retained public candidates, field size 128, 254 distinct shifts, verified cover 3 for hidden support size 6.
Mod-3 cancellation and the legacy compound-address cover control passed.
All 560 three-frequency sets in four coordinates admit individual isolators over F8; all 64 trace-character inner products have their exact values.
Twenty-bit forward-only control: 8 public candidate frequencies out of 1,048,576, 587 shifts and 150,310 evaluator calls. The 18-dimensional period space was withheld; verified cover 10 for support 15.
Common-linear-map compiler: all 256 binary three-bit maps, 544 compatible sparse decoders, 112 public collision certificates.
Planted four-address compiler: candidate rank 6 to 2, 44 Boolean polynomials to 8; 2 witness pairs in 6 pruning queries, all 4 genuinely compatible sparse decoders retained.
All checks passed.

Normalized disjunction re-encoding
----------------------------------
1883 normalized decoder/encoder pairs; 15864 short support-intersection certificates
r=3: 4 mutually distinguished ignored sets, minimum on coset cliques, fitting on the cycle
r=4: 16 mutually distinguished ignored sets, minimum on coset cliques, fitting on the cycle
r=5: 64 mutually distinguished ignored sets, minimum on coset cliques, fitting on the cycle
r=6: 512 mutually distinguished ignored sets, minimum on coset cliques, fitting on the cycle
d=2: 224-vertex cubic subdivision, 4 minimum-size read-once witnesses, 2 middle-rank linear profiles, exactly 12 total OR profiles
d=3: 448-vertex cubic subdivision, 8 minimum-size read-once witnesses, 4 middle-rank linear profiles, exactly 52 total OR profiles
d=4: 896-vertex cubic subdivision, 16 minimum-size read-once witnesses, 16 middle-rank linear profiles, exactly 308 total OR profiles
d=5: 1792-vertex cubic subdivision, 32 minimum-size read-once witnesses, 64 middle-rank linear profiles, exactly 2452 total OR profiles
  square budget: 22 neutral blocks, N=2320, exact cover N/2+48, all 32 parameters
d=6: 3584-vertex cubic subdivision, 64 minimum-size read-once witnesses, 512 middle-rank linear profiles, exactly 26388 total OR profiles
  square budget: 235 neutral blocks, N=9224, exact cover N/2+96, all 64 parameters

Subgroup-search foundation
--------------------------
F3^2: {'decoders': 186624, 'nonempty graphs': 146944, 'proper ignored subgroup': 33536}
Z4: {'decoders': 1536, 'nonempty graphs': 1176, 'proper ignored subgroup': 164}
Z5: {'decoders': 3856, 'nonempty graphs': 3112, 'proper ignored subgroup': 0}
Z2 x Z3: {'decoders': 12800, 'nonempty graphs': 10040, 'proper ignored subgroup': 1968}
Order-four obstruction and 1,504 quotient/bag/hidden-subgroup tests passed
Integer conditional expectation: 192 successive draws over F3^2, max subspace mass error 1/8
Exceptional-class guessing: 21,888 further Boolean decoder/column cases

Aperiodic sumset foundation
---------------------------
Exhaustive multiset checks: {'aperiodic': 889, 'signed': 8079, 'proper nontrivial stabilizer': 1479, 'positive loss': 265}
Disjoint assignment checks: {'instances': 1129, 'multiple primes': 301, 'two disjoint generating sets': 499}

All 11 programs passed.
```
