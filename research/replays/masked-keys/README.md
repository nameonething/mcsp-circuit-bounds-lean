# Masked keys and the multiplexer cofactor catalogue

 Use the commands below from the extracted archive, with Python 3.10 or later. The Python replay uses only the standard library. Assertions are part of the checkers. Use Python's normal execution mode with assertions enabled.

```sh
python -B verify.py
```

```sh
python -B lookup/cofactor_lookup.py 23 104
```

The second command prints an optimum gate list for free addresses 0,1,2,4 and fixed-one addresses 3,5,6. The two masks must be disjoint. Use `python -B lookup/cofactor_lookup.py --verify` to check all 147 representatives expanded to 6,561 labeled cases and all 524,288 truth-table rows. `lookup/sizes-by-ternary-index.json` gives every minimum, using trit 0=fixed zero, 1=fixed one, and 2=free from address 0.

The default `verify.py` command tests optimal completion lists, deterministic and randomized cover recovery, adaptive sparse-key record simulation, the affine cells inside parity clauses, and all 381 four- and five-free anchor networks. It checks the two-reader exclusion with overlapping and disjoint controls, as well as every input row for the 15 orbit witnesses for five and six free data.

```sh
python -B verify_native.py
```

This longer run needs the .NET Framework C# compiler on Windows, or mcs and mono on Unix. It rebuilds the prerequisite bounds for six and seven free data, then regenerates the gate lists, exclusions, positive controls, 16 matching upper circuits and the four-free cofactor orbits. The released native sources were tested with .NET Framework on Windows. Each stage creates a fresh temporary working directory. multiplexer/verified-nineteen.log records the completed standalone new stage. To run that stage on its own, use

```sh
python -B multiplexer/verify_nineteen.py
```

To regenerate the 14,221,152 independent guarded simulations and the constructive double-reader control with the native compiler, use

```sh
python -B multiplexer/verify_five_readers.py
```

```sh
python -B four_free/replay_four.py
```

```sh
python -B small_free/replay_small_bounds.py fresh-small-census
```

The self-contained four-free stage regenerates the three-free census through nine gates. Its --quick option takes the nine-gate layer from the checked reference table. Both modes perform the complete four-free exclusion. The small-free stage rebuilds the direct small-arity searches and the conditional gate restoration for the last three-free candidates, and verifies all 4,864 labeled restrictions with at most three free data.

Proofs

masked_keys/masked-key-lists.md contains the formal list formula, optimal affine decoder, nonlinear extraction, permutation inversion, unique-SAT argument and cross-header record simulation theorem. It proves the one-bit deterministic forward-oracle limitation for balanced and unbalanced outputs. The balanced construction includes a bipartite grid allocator with equal label quotas. The note gives a randomized recovery bound at logarithmic surplus. At one spare bit it also gives deterministic recovery for balanced fibers on a graph with a unique optimum. The [implementation](masked_keys/masked_key_lists.py) provides optimal_completions, greedy_cover, boundary_cover, hidden_affine_cover, nearby_cover and balanced_unique_cover.

parity_clauses/parity_clause_extraction.md gives the entropy bounds and the independence condition on parity directions. Its Python checker verifies the combinatorial lemmas; the explicit affine extractor is Li's theorem.

The [seven-free proof](multiplexer/mux-seven-19-proof.md) derives both shapes for restoring missing data. The fresh native script regenerates all masks it uses, including the three-free lower bound at eight gates. The [earlier frontier](multiplexer/mux-seven-18-frontier.md) describes the zero- and one-pair exclusions used here. The [six-free proof](multiplexer/mux-six-free-proof.md) and [earlier seven-free bound](multiplexer/mux-seven-free-proof.md) establish the cofactor floors. The [independent audit](multiplexer/audit/README.md) describes experiments that remove enumeration filters and symmetries. Gate counts in this folder use binary AND and OR with free signs.

The [double-reader review](multiplexer/five-free-double-reader-review.md) and the [independent classification](multiplexer/audit/five-free-classification.md) give two treatments of the five-free endpoint. The [fifteen signed gate lists](multiplexer/audit/small-upper-gates.txt) give explicit upper-bound circuits for every five- and six-free orbit. Exactly 96 five-free choices have size 13 and the other 352 have size 14. All 112 six-free choices have size 16. The tables cover all 448 five-free and 112 six-free choices in 15 orbits under the displayed symmetries.

The seven-free result fixes exactly one data input of the eight-data, three- selector multiplexer. All three selectors remain free. There are 16 choices of fixed data address and value. All have minimum size 19. An earlier paper gave the full multiplexer size 21.

four_free/PROOF.md derives the exact four-free histogram. Its independent/ folder includes a second two-pair checker. Compile TwoPairDerivative.cs and run its executable with arguments "control" and then "final all-guards". The second test permits every guard and all 256 relevant target baselines. The ThreeRestore program accepts targeted-anchors.txt as its only argument, or other-all.txt for sensitivity controls. small_free/independent/check_clamp.py uses both checked input tables in its folder for a second restoration test.

Open questions suggested by the results

1. Can a particular uniform graph writer use its explicit circuit
   description to produce one ordinary truth table with a circuit-size
   gap? The balanced lower bound gives the graph solver forward evaluations
   only. It highlights the program structure that a proposed reduction can
   exploit. The cross-header theorem quantifies the rank cost of one such
   candidate transfer without an independent hitting word.

2. Can one explicit bit split all legal full-budget quadratic systems at
   sublinear entropy, including cases whose parity dependencies stay linear
   after conditioning? Some known large sources contain no large affine flat,
   so a proof for these instances can seek balance across many small pieces.

3. What is the exact size of the sixteen-data multiplexer? The 21-gate
   eight-data base and the half-selection recurrence give a lower bound of
   38. The binary tree uses 45. The full eight-data restriction lookup
   supplies exact terminal costs for eliminating data in a proposed
   sixteen-data circuit, including restrictions with both constant values.
