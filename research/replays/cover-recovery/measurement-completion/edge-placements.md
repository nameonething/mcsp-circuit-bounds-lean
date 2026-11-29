# Edge-dependent outsider words for the monograph's record writer

 Interface

Use the locally certified key, demi-bit and short witness-indistinguishable record verifier of the master monograph, §§2.1 and 2.17 (hypotheses H1, H3, H4). The NO graph is tau-uniform and has n vertices and independence number at most a = gamma*n/tau. Each raw row has lambda bits and N = n*lambda. The protected description length of the complete key is at least delta*N. Use exactly the source construction's fixed clocks, completeness, soundness, and image-witness hybrid. A word y is either in the range of the public demi-bit on d bits or outside it. The dictionary contains D = 2**d distinct outsiders. A nondeterministic circuit under the H3 size limit that rejects the full image accepts at most K = floor(2**(d+1-alpha*d)) raw words. All strings and arities are binary. The asymptotic parameters refer to the regime in which the published clock and size bounds hold.

For each edge e and slot j in [L] choose a word Y[e,j] independently and uniformly from the dictionary. L is polynomial in the graph input length, so giving j to the circuit adds O(log N) address bits. On a legal (e,j) the writer uses the original record function with that particular word. All header syntax, rejected proof rows and nonedge rows are treated as in the original writer. A selector may require padded slots, which can repeat a legal one. The NO proof below uses only legal slots. Explicit writing with given words is polynomial. It remains necessary to bound the cost of the word lookup to obtain YES completeness for this variant.

## Fixed-program bound

Fix a single deterministic, clocked program P on (slot, header, proof), of length less than u. Define a predictable vertex if the given image-witness hybrid and amplifier can approximately reconstruct its raw row with P, local advice of poly(log N) bits, and the local protected-clock allowance from the original proof. One can instead include every predictor in that allowance; the following bound uses only a uniform simulation and the stated advice limit. Uniform local advice length and reconstruction clock must cover every allowed slot index, header and preimage. Fix them before invoking H1, as in the clock audit in §2.1.

If W is the set of remaining vertices, store P once, a bit per vertex, the rows in W literally, one applicable approximate reconstruction and an enumerative error-set repair for each other row. This uses at most

```sh
u + |W|*lambda + N*h2(1/tau) + n*poly(log N)
```

bits and reconstructs the full key within the protected clock. The last term includes the bit flags and self-delimitation of local data. Because lambda is polynomially large in n, this proves

```sh
|W|/n >= delta - u/N - h2(1/tau) - o(1).
```

Fix any edge e contained in W and any slot j. At an image word y, success at least 0.9 on honest samples would, after switching to a preimage proof, produce a predictable endpoint by the monograph's HI hybrid, amplified-row reconstruction and advice-fixing argument. The slot index is just another local O(log N)-bit constant. Thus success is below 0.9 for every image word. Fix O(d+log(L*|E|+2)) independent honest tests per edge/slot, with their raw-bit certificates, headers and prover random tapes. By a Chernoff bound and union bound over the image words and the slots/edges, one fixing rejects all image words at threshold 0.95 on the specified edges. P is already fixed in this argument; no union bound over programs is needed for these individual test circuits. For input y, the tests recompute honest proofs with that y using the fixed consistency witnesses and prover tapes. If P computes every row of this edge/slot slice at y, it answers all these tests correctly for every fixing. This is one deterministic distinguisher for each fixed (P,e,j). The size and nonuniform hardwiring stay within H3 by the original choice d=C log N with sufficiently large C. Checking one slot does not entail evaluating all L slots inside a single distinguisher.

Its accepted dictionary indices form a set of size at most K. For P to compute the whole table, Y[e,j] must fall in this set for every tested edge and slot. The sets are fixed independently of the random placement. Events for different edge-slot keys are independent by construction, including when the edges overlap. Therefore

```sh
Pr[P computes the entire table] <= (K/D)**(L*|E[W]|).
```

If every P in the description range has |W| >= w0 and every set of w0 vertices contains at least H edges, the chance that any such P succeeds is less than or equal to 2**u * (K/D)**(L*H). This uses the number of programs of length strictly less than u and needs no joint tester circuit.

## A lower bound on H from independence alone

For any set W of w vertices, keep each vertex independently with probability p. Removing at most one vertex for each retained complete edge leaves an independent set. Its expected size is at least p*w - |E[W]|*p**tau, hence |E[W]| >= (p*w-a)/p**tau. Use p=1 for w-a; if a>0 and p=tau*a/((tau-1)*w) <= 1, optimization gives

```sh
|E[W]| >= w**tau * (tau-1)**(tau-1) / (tau**tau * a**(tau-1)).
```

Increasing the number of independent local tests raises this NO exponent without multiplying the size of P, because P is shared. A maximal matching of size at least (w-a)/tau also follows by deleting its covered vertices, but joint independence of the placements permits using every internal edge in the displayed product.

## What is still needed

For an actual YES graph, the original covered-endpoint circuit still works if it receives the correct Y[e,j]. An extra circuit evaluating the placement within the YES cutoff would suffice. For B independent named locations with D equally likely distinct choices, each raw lookup table occurs with probability D**(-B). At most 2**(b+1) programs have description length at most b. The fraction of such placements whose entire raw lookup fits is at most 2**(b+1)/D**B. This is a statement about an explicit lookup; a different YES implementation might compute the scalar result without reproducing it. It also permits exceptional compressible placements. The independent probability estimate has not supplied one uniform placement that works on every input and has the required gate cost on YES.

## Other proposed problems

1. Bound the absolute number B0 of bad tuple seeds in a polynomial-time
   ordered family. Concatenating the first B0+1 tuples then includes a
   hard slice. If each tuple has t raw d-bit words, the straightforward
   word lookup is inexpensive when (B0+1)*t*d=o(S). A small *fraction*
   of bad tuples does not establish that bound.

2. Analyze a particular long witness-indistinguishable proof verifier.
   Suppose on each fixed public-coin path it reads only O(log N) linearly
   independent adaptive affine measurements of the proof, and the transcript
   corresponds to a publicly reproducible verification path (in particular
   any verifier coins needed for noninteractive replay are part of the fixed
   statement or setup and preserve soundness). A compressed proof can list
   only answers to the independent queries; later dependent answers follow
   by Gaussian elimination. For a deterministic path, any consistent
   transcript extends to a full proof. If the prover can derive the
   compressed transcript as a common efficient postprocessing of the
   original proof, witness indistinguishability is inherited for that setup.
   Establishing these conditions for the source relation remains open;
   merely revealing private verifier coins can break soundness.

## References

Original record and clock construction in the supplied Levin–MCSP Master Monograph, §§2.1 and 2.17. HI reconstruction and the demi-bit background: https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.95
