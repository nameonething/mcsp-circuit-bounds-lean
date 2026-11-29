# Five-free multiplexer cofactors at thirteen gates

A three-selector Boolean multiplexer has eight addressed data slots. In a five-free cofactor, five slots contain independent data and the other three contain fixed bits. Let $`F`$ be the mask of free slots and $`B`$ the mask of fixed-one slots, with bit $`i`$ denoting address $`i`$. We count fan-in-two AND gates with signed inputs and a signed output, free constants and unrestricted fan-out.

**Theorem.** Exactly 96 of the $`\binom85 2^3=448`$ five-free functions have size 13. They comprise the orbits of $`(F,B)=(31,0)`$ and $`(61,2)`$, of size 48 each. Each of the other 352 functions has minimum size 14. Every one of the $`\binom86 2^2=112`$ six-free functions has minimum size 16. In every minimum 13-gate circuit for a five-free function, each free datum enters one gate and that gate has a unique immediate successor which uses its output negatively.

## Previous finite results

The uniform three-, four- and five-free lower bounds are 8, 10 and 13. The seven-free verification package rebuilds these inputs and enumerates the 72 normalized four-free ten-gate circuits and the 309 normalized five-free thirteen-gate circuits whose direct data readers have unique, negative immediate successors. The three-free lower bound forces every four-free ten-gate circuit to have this property. Any datum read more than once admits a restriction deleting at least three gates, as shown below. A unique reader with more than one successor, or one successor reading it positively, also admits a restriction deleting at least three. A fixed circuit whose output becomes constant would contradict the essential remaining data.

Another check in the package, independently reproduced by the companion program relax_restoration.py, excludes every inverse insertion of one **irregular unique** reader into those 72 four-free circuits at a cost of three gates. For clarity, when this unique reader $`A`$ is fixed to zero, there are two exterior deletions. With two outgoing gates they must both be $`\neg A\land V_j`$. An absorbing successor $`K=A\land U`$ would have to feed just the other outgoing gate, whose two inputs would now be signed versions of $`A`$ and $`K`$. The four sign choices reduce the original circuit by a gate. With one outgoing gate it must be $`K=A\land U`$ followed by $`\neg K\land V`$. The companion program exhausts these parallel and serial insertions. We now check the additional case of a datum with multiple direct readers in an arbitrary optimal five-free circuit.

## The two direct readers

Assume a 13-gate circuit for a five-free function has a datum with $`r\ge2`$ distinct direct readers. Complement this datum in the notation if needed so its last reader in a topological listing is $`H=y\land U`$, with $`U`$ a signed wire. Set $`y=0`$. Every direct reader simplifies. In addition, $`H=0`$ simplifies each of its immediate successors. The restricted function still selects each of the four surviving free data, so $`H`$ cannot be the output and it has a successor. This successor lies strictly after all $`r`$ readers. The four-free lower bound gives $`13-r-1\ge10`$, hence $`r=2`$. Exactly three gates simplify. Call the earlier reader $`G`$ and the unique successor of $`H`$ by $`L`$. An input that reads $`H`$ positively makes $`L=0`$ on restriction and forces one more gate to simplify or makes the output constant. Thus $`L=\neg H\land V`$, with $`V`$ signed.

If the earlier gate were $`G=y\land P`$, then $`G=0`$ would force every one of its successors to lie among $`H,L`$. Should $`G`$ feed $`L`$ directly, the two inputs of $`L`$ would both be constant under the restriction. That would force a fourth deletion or a constant output. Consequently $`G`$ could feed only $`H`$. The two possibilities $`H=y\land G`$ and $`H=y\land\neg G`$ simplify in the original circuit to $`G`$ and $`y\land\neg P`$, respectively. Both contradict minimality. The two readers must therefore have opposite data signs, giving

```math
G=\neg y\land P,\qquad H=y\land U,\qquad L=\neg H\land V.
```

At $`y=0`$ these become $`P,0,V`$. Removing them and splicing the outgoing sockets of $`G,L`$ into their signed carriers leaves an optimal four-free ten-gate circuit. Every other gate is retained because that cofactor requires ten gates. This reduction uses no assumption on the readers of other data.

## Restoring the other cofactor

Fix a ten-gate circuit produced by this restriction and let $`O_0`$ denote its output table. Include the root among its read sockets. A cut consists of any subset of sockets reading one underlying unsigned wire, together with a bit to force on those sockets before their individual phases. Allow the empty cut.

At $`y=1`$, $`G=0`$. Its bypassed occurrences give a first cut on the physical source of $`P`$, to the bit determined by the sign of $`P`$. Simulate this cut alone to obtain output $`O_1`$ and the wire values in this simulation. The value of $`U`$ arises as a signed wire in this table, or as a constant when $`U`$ uses $`G`$ directly. It precedes $`H,L`$ and cannot change through $`L`$. When $`U=1`$, the value of $`L`$ is forced to zero. Its bypassed occurrences give a second cut on the physical source of the cofactor wire for $`V`$. Let $`O_{12}`$ be the output when both cuts are applied. If the two bypasses meet at a socket, the second cut takes precedence there. A path between bypasses through retained gates is evaluated by the retained gates themselves. When $`U=0`$, $`L`$ instead passes its modified signed input $`V`$.

In particular the $`y=1`$ output on every row is

```math
O_1\mathbin{\oplus}\bigl(U\land(O_1\mathbin{\oplus} O_{12})\bigr).
```

If this restores the independent datum at address $`i`$, the result must equal $`O_0\oplus S_i`$, where $`S_i`$ is the indicator of address $`i`$ through all 16 assignments to the four cofactor data. This condition is independent of the fixed bit or the naming polarity of $`y`$. The enumerator tries every ordered pair of cuts and both imposed bits, every signed wire after the first intervention including constants, and every missing address. Its test ranges over all 128 rows. Allowing choices that could violate ancestry only enlarges the search.

All 72 records have zero restorations. Two larger positive controls supply the complementary cofactor as a spare signed guard and realize an ordinary three-gate multiplexer. The first test requires intersecting nonempty cut sets. The second requires disjoint nonempty cut sets.

## Counting the functions

Every 13-gate five-free circuit now has only unique data readers. The failed three-gate insertion for irregular unique readers implies that every such reader has one immediate successor with negative sign. The 309-record regular catalogue is therefore exhaustive for all five-free functions of size 13. On each frozen record, evaluate the fixed slots and verify the output across all free data rows. Apply all six coordinate permutations, all eight coordinate complements and optional simultaneous input-data and output complementation. The resulting disjoint sets have the following representatives and sizes.

| Free slots | Fixed-one slots | Representative $`(F,B)`$ | Distinct labeled functions |
|---|---|---:|---:|
| 0, 1, 2, 3, 4 | none | $`(31,0)`$ | 48 |
| 0, 2, 3, 4, 5 | 1 | $`(61,2)`$ | 48 |

The catalogue supplies a witness throughout each orbit. The lower bound 13 supplies minimality.

## Upper bounds for all five- and six-free functions

The file small-upper-gates.txt contains an ordinary signed-AND gate list for one representative of every five- and six-free orbit. The scalar evaluator verifies each output on all 256 five-free or 512 six-free input rows. It separately checks that the generated orbits are disjoint and cover all 448 or all 112 labeled functions, respectively.

| Free data | Gate count | Representatives $`(F,B)`$ | Labeled functions |
|---|---:|---|---:|
| 5 | 13 | $`(31,0),(61,2)`$ | 96 |
| 5 | 14 | $`(31,32),(31,96),(61,0),(61,64),(61,66),(107,0),(107,4)`$ | 352 |
| 6 | 16 | $`(63,0),(63,64),(111,0),(111,16),(126,0),(126,1)`$ | 112 |

Four of these constructions share a single selector-only gate among several branches of a formula whose data leaves are used once. In the first three, for $`(31,96),(107,0),(111,0)`$, the gate computes the AND of the complemented middle and high selector bits. For $`(126,0)`$ it computes the AND of the low selector and complemented high selector. Minimizing the formula with the additional selector signal available yielded the displayed ordinary circuits. Their individual witness evaluations suffice for the upper bounds. The uniform six-free lower bound 16 supplies equality for all fixed-address distances and bit choices.

## Replay

In the verification package run the seven-free catalogue driver. Then pass the resulting catalogue directory as DIRECTORY to both commands.

~~~text
python -B relax_restoration.py DIRECTORY
python -B verify_double_read.py DIRECTORY
python -B verify_small_upper.py small-upper-gates.txt
~~~

The first invocation also uses the two control files prepared by the seven-free driver. The second accepts four0.txt through five2.txt or the original research filenames, generates its own controls, and requires only standard Python. Its checks cover all 72 candidate anchors and all 309 witness records.
