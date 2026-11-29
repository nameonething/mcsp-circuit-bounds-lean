# Verification transcript

```text
Public one-wire extractor and interpolation
-------------------------------------------
Downward-closed interpolation: 582 sets, 3457 nested extensions; integer determinant ±1 and independent greedy bases in F2, F3, F5.
Public symbolic identities: 2528 baseline and 5480 corrected row specializations, all Boolean decoders per evaluator; observed degree 6.
All-positive one-surplus circuits (one ignored coordinate added): {'live topologies': 386, 'positive circuit lists': 7136, 'different functions': 227, 'functions with a missing support coefficient': 33, 'missing rows with a valid witness': 65}
Strict planted K3,4: baseline [0, 1, 2, 3, 4, 5, 6], zero covers; 9 anchored lists contain the true residual, decoder-free cover 7, unique optimum size 3.
Strict-cover-surplus star: optimum 1, hidden support 3, returned verified mask 7.
Internal repeat K5,6: baseline [0, 3, 4, 7, 24, 27, 28], no cover; logged failed test 22, pivot 4, witness 18; uncorrected public list [0, 1, 8], corrected [0, 1, 8, 9].
Residual 9 has ordinary scalar row 0 and corrected row 1; decoder-free cover 31, unique optimum 5.
Internal repeat K6,7: baseline [0, 3, 24, 27, 36, 39, 60], no cover; logged failed test 22, pivot 2, witness 20; uncorrected public list [1, 9, 33], corrected [1, 9, 33, 41].
Residual 41 has ordinary scalar row 0 and corrected row 1; decoder-free cover 63, unique optimum 6.

Essential zero singletons
-------------------------
support=2, zero singletons=2, tau=1, verified cover=1
support=4, zero singletons=2, tau=3, verified cover=3
support=5, zero singletons=4, tau=3, verified cover=3
support=3, zero singletons=0, tau=3, verified cover=3
All 64 decoders passed cover checks; 17 singleton-positive supports tested.
Signed-graph wrapper checks passed.

Coefficient states
------------------
chains starting with a=0: 187
chains starting with a=1: 1908
masks: 130992
opposite-sign classes: 4390
reused internal signals: 1376
structural classes: 33956
surplus 0: 220
surplus 1: 220
surplus 2: 220
surplus 3: 220
surplus 4: 220
surplus 5: 220
Every structural class had a unique squared coefficient modulo three.

Subspace counts and exact-surplus examples
------------------------------------------
r=1, N=1, distinct supports by q: [1]
r=2, N=3, distinct supports by q: [3, 1]
r=3, N=7, distinct supports by q: [7, 7, 1]
r=4, N=15, distinct supports by q: [15, 35, 15, 1]
r=5, N=31, distinct supports by q: [31, 155, 155, 31, 1]
r=6, N=63, distinct supports by q: [63, 651, 1395, 651, 63, 1]
300098 circuit/point evaluations matched the linear encoder and hidden decoder.
r=1, all 2 zero-normalized decoders classified: [1, 1]
r=2, all 8 zero-normalized decoders classified: [1, 3, 1]
r=3, all 128 zero-normalized decoders classified: [1, 7, 7, 1]
r=4, all 32768 zero-normalized decoders classified: [1, 15, 35, 15, 1]

Unrestricted local patterns and cover recovery
----------------------------------------------
Singleton lists: {'public maps': 627, 'genuine supports': 919, 'extra listed supports': 579} ; first strict inclusion: (2, (0, 0, 1, 0), [0], [0, 2])
Sparse 80-coordinate control: 2 representatives, 82 queried points, 4 traces.
One-inclusion: 3933 leave-one-out bags, 541 with positive error; 234 exact i.i.d. integer-weight distributions; 70 sparse long-domain bags.
Boost and repair: 16 public classifiers, 15 rounds, 15 rounds with mistakes, 4 distinct classifiers; majority 1, repaired cover 7, best public single-classifier repair size 3.

Rank cases and nested corrections
---------------------------------
Three-variable algebra: 4374 units inverse-checked
Affine-plane maps on two X variables: 6561
  rank 0, aux: 1
  rank 0, phase1: 6
  rank 0, phase2: 2
  rank 1, support2: 702
  rank 1, support3: 234
  rank 2, disjoint: 3888
  rank 2, overlap: 1728
Additional cases: overlapping rank-two witnesses with a surviving X variable,
  three-coordinate rank-one difference, ignored labels, nine empty-universe cases
Nested NAE: 2 actual 1-cut circuits, 4 physical inputs
Nested NAE: 4 actual 2-cut circuits, 7 physical inputs
Nested NAE: 8 actual 3-cut circuits, 10 physical inputs
Actual circuit correction branches: {(0, 'phase1'): 12, (1, 'support2'): 22}
Largest explicit NAE-circuit DAG: 346 nodes
Additional Boolean OR-multiplexer cofactor chains: 24 at depth 2
Additional Boolean OR-multiplexer cofactor chains: 12 at depth 3
Additional Boolean chain branches: {(0, 'phase1'): 26, (1, 'support2'): 43, (1, 'support3'): 3, (2, 'disjoint'): 3, (2, 'overlap'): 9}
Boolean seed 60: overlapping Cramer correction lifted through an outer rank-one cut: [((1, 'support2'), 3), ((2, 'overlap'), 6), ((1, 'support3'), 8)]
12 independent three-cut algebraic chains with forced inner Cramer: {(1, 'support2'): 1, (1, 'support3'): 1, (2, 'disjoint'): 23, (2, 'overlap'): 11}
All exact identities passed.

Gaussian independent sets and writer coefficients
-------------------------------------------------
All 71 labelled connected cubic graphs on four or six vertices:
  284 graph/radius pairs, 2544 edge cosines, 240 clean-vertex bounds
  4496 exact finite-label assignments, 71 conditional writers
square prism: n=8, odd girth=inf, R=3, expected density=0.44720047
odd prism: n=38, odd girth=19, R=8, expected density=0.45578612
spliced odd prisms: n=80, odd girth=19, R=8, expected density=0.45323753
All cores, named allowance 1000007/60676744 = 0.016480894229
R=8: rational lower density 0.4053760397 > 4053/10000; allowance 1766528759/111911880000 = 0.015784997616
R=20: rational lower density 0.4241123298 > 53/125; allowance 20216759/1398898500 = 0.014451912701
R=100: rational lower density 0.4295437496 > 859/2000; allowance 104897459/7460792000 = 0.014059828903
limiting large-odd-girth local-max density 0.429824515682

Cubic lift preserving odd girth
-------------------------------
core=4, s=1, lifted order=32, odd girth=9, alpha=14
core=4, s=2, lifted order=56, odd girth=15, alpha=26
core=4, s=3, lifted order=80, odd girth=21, alpha=38
core=6, s=1, lifted order=48, odd girth=9, alpha=22
core=6, s=2, lifted order=84, odd girth=15, alpha=40
core=6, s=3, lifted order=120, odd girth=21, alpha=58
core=6, s=1, lifted order=48, odd girth=inf, alpha=24
core=6, s=2, lifted order=84, odd girth=inf, alpha=42
core=6, s=3, lifted order=120, odd girth=inf, alpha=60
All cubic-lift tests passed.

Reader constraints on minimum circuits
--------------------------------------
Pre-fold signatures 118 absorbing-floor histogram [(18, 3), (19, 3), (21, 15), (22, 97)]
Special inputs [0, 1, 2, 6, 7, 8, 13] endpoints per signature [(0, 34), (1, 63), (2, 21)]
Among 97 final signatures: at least 76 one-consumer with fixed transmitting polarity; 64 with a forced secondary XOR; 1 with both endpoint obligations
Two primary-pair gates excluded on at least 62 of 66 ; remaining pairs [(1, 7), (2, 8), (3, 9), (4, 10)]
Complete four-input five-gate control, fixing first-gate orbit {'minimum five-gate lists': 63552, 'tight absorbing-primary instances': 9120, 'critical primary instances': 91264, 'forced secondary XOR instances': 1520, 'tight affine parity incidences': 22112}

All 9 verification programs passed.
```
