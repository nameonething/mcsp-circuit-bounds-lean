# A sparse oracle extension separating the hitting-word premise from the fixed record premises

## Scope

Fix any base oracle A, including the empty oracle. Assume the A-relative versions
of the monograph's H1 and H3 and the short perfectly sound/complete WI proof
system for the **specific old record relation** used in §2.1. There is an
extension A ⊕ Q with the following properties.

1. The same linear-witness certified-key verifiers still meet H1, with a
   constant-factor smaller positive hardness rate, allowing the original
   clock-dependent choice of key language.
2. The same generator meets H3 with a smaller positive security exponent.
   The same prover and verifier meet the WI, soundness, completeness, and
   short-proof requirements for the fixed old relation, with a smaller
   WI circuit exponent.
3. Every language in E^(A⊕Q) has an unambiguous bit-graph recognizer of
   fixed program length and at most 2^(3n) steps on each path for all
   sufficiently large n. This fixed exponent works for all languages.
   Thus H2 fails, including the weakening to unambiguous bit graphs in §2.4.

This is a conditional oracle-extension theorem. It assumes the stated base
world exists. It is an obstruction to deriving the particular H2 premise by
an argument that relativizes in this model. It does not imply an
unrelativized independence or an obstruction to other ways of hitting the
actual record tests. For proof systems the assertion concerns every
specified old relation and its proof system, including the one actually
used. It asserts **nothing** about optima for arbitrary new P^(A⊕Q) relations
that can depend essentially on Q. The full universal oracle-relative H4
schema is a stronger premise.

The oracle machine convention charges for writing the query bits, and a
size-s oracle circuit has at most s calls of width at most s. Charging every
oracle pin to circuit size also suffices. Base and extra oracles have separate
query types or equivalent tagged encodings.

## Construction

Enumerate clocked deterministic oracle machines M_i, for i ≥ 1, with bounds
2^(c_i n)+c_i and any fixed conventional polynomial simulation factor.
Every E language relative to a given oracle is represented by some index.
At slice n≥1, for 1≤i≤n and every n-bit string x, choose an independent
uniform secret w(i,n,x) of length 2^n. There is one positive extra-oracle
string in this row,

    1^n 0 | i in exactly n bits | x | b(i,n,x) | w(i,n,x).

All other strings return zero. The bit b(i,n,x) is the output of
M_i^(A⊕Q_{<n})(x), clocked as above. Here Q_{<n} has all earlier slices and
answers zero on all other strings. This inductive definition makes sense for
every choice of the secrets. The physical query length is 2^n+3n+2.

For fixed i and n≥i, condition on Q's earlier slices. The truncated-machine
runs on all 2^n addresses make at most 2^(O_i(n)) queries. A query to a
canonical row of slice n'≥n matches its independent secret with probability
2^(-2^n') ≤ 2^(-2^n), even if we discard the requirement on the proposed
bit. By a union bound the probability the truncated runs ever hit a current
or future positive is at most 2^(O_i(n)-2^n), summable in n. Almost surely,
for every fixed i all sufficiently late slices agree with the full-oracle
computation on every x, by a first differing query argument. Take a countable
intersection over i.

Given x,b the unambiguous recognizer for M_i guesses precisely 2^n bits
and asks the displayed query. Exactly one branch works for the correct b,
and none works for its opposite. The running time, including writing the
query, is O_i(n 2^n) on a conventional multitape model, well below 2^(3n).
Finitely many exceptional slices can be handled by a fixed table per machine.
The same short programmed description works throughout all sufficiently large
lengths. If “SAT oracle” is relativized to a complete oracle for NP^(A⊕Q),
one oracle query on a nondeterministic computation of size 2^O(n) also
recovers a bit at a fixed clock exponent. This last observation is unnecessary
for the unambiguous separation.

## Why exponential nondeterministic circuit security persists

The entire list of positive Q strings of length at most s contains at most
sum_(n≤log2 s) n 2^n = O(s log(s+2)) entries. A size-s oracle circuit can
replace each Q gate by comparison with the appropriate hardwired list at
its query width. Each equality costs O(s) binary gates, and there are at most
s such gates to replace. Thus the added ordinary size is O(s^3 log(s+2)).
For a model with a mixed selector between the two oracle types, keep an
A-gate in the appropriate branch. Nondeterministic input guesses are unchanged.
Choosing H3 size exponent α/5 instead of α preserves its rejection condition
and even its former, stronger density bound, eventually. The same argument
reduces any prospective new WI distinguisher for an old relation to an old
distinguisher, with σ/5 instead of σ. The actual algorithms, proof length,
certified-key relation and perfect soundness do not change.

## Hit compression for every advised deterministic description

Let m be the key arity, R=2^m, D≥1 a fixed clock exponent, T=2^(Dm), and
u=ceil(3 log2(m+2)). The complete positive Q strings at slices n≤u have
combined encoding length O(u 4^u+poly(u)), up to harmless logarithmic
delimiting factors. This is polynomial in m. Condition on these early slices.
All long-row secrets (n>u) remain independently uniform, each with more
than m^3 bits. Their associated data bits need not be independent and
play no role in the probability bound.

Consider one deterministic description of length ≤R. Run it sequentially
on all R addresses with a fresh T-step clock for each address. Index all
potential query times on this padded schedule by numbers ≤RT. Suppose it
finds s distinct long positive Q strings. Record only the times at which
the first s *new* positives occur, in order. For any fixed hypothesized
time list, the early oracle, A, and the program, we can reproduce each
queried string through the s-th discovery. Answer 1 at first discoveries,
and at exact repeats of previously discovered strings; answer 0 at every
other long query. Discard incompatible schedules. No unrecorded bit of Q
is needed for this hypothetical simulation.

On an actual successful time list the s distinct positive strings belong
to s distinct rows (a row has one positive). For each they must contain
the prescribed independent secret. Therefore a fixed hypothesized time
list succeeds with probability at most 2^(-m^3 s), even if its bit fields
depend on other secrets in the genuine construction. Such bit dependencies
can only remove matches after the secret requirement. A union bound over
at most 2^(R+1) descriptions and (RT)^s time lists gives an upper bound

    2^(R+1 + s(D+1)m − m^3 s).

Taking s=ceil(2R/m^3) makes this at most 2^(-R/2) for all sufficiently
large m (depending on D). Borel–Cantelli and a countable intersection over
integer D show that, almost surely, every described computation in every
sufficiently large length of each fixed clock makes fewer than s distinct
long discoveries. Nonintegral positive clock exponents may be rounded up.

Now simulate a particular real decoder using A alone. Supply its original
description, the short-slice dictionary, and all actual first-discovery
times across the R addresses. The previous simulation now reproduces the
exact outputs. A first-time query string can be stored once it is written
by the simulator, then equality testing serves repeats; its potentially
large length never enters *description* cost. The total auxiliary length
is poly(m)+O_D((R/m^3)m)+O(m)=o(R), with simple fixed-width list entries
and a length prefix. Each address computation in this new decoder may
simulate all R old computations. Even a linear scan of the discovery
dictionary per query and a polynomial-overhead universal simulation
take only 2^(D' m) time for a fixed D'=O(D+1) under the designated
efficient machine conventions. The new program may recompute all
address runs through the requested one; it need not preserve their old
individual random-access time.

Choose a base-A certified key at clock D' and rate δ. Any augmented-oracle
description of length <(δ/2) 2^m at clock D on arbitrarily large m would
produce a base-A description of length <δ 2^m at the protected clock.
This proves H1 with a positive rate uniform over target clocks. The
short certifiers simply continue to use A. Intersect this probability-one
event with the E stability event above to obtain a single suitable Q.

## Interpretation

Circuit hardness of the demi-bit and bounded deterministic description
hardness of keys withstand these rarely hit long certificates. A
nondeterministic computation at a sufficiently long clock can guess an
entire certificate. The clock and the nonuniform description budget are
both essential to this separation.
