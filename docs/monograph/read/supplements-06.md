[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-07-section-6"></a>

#### 6. Which four-data cofactors cost ten?

There are 70 choices of four free addresses and 16 assignments to the other four, giving 1,120 cofactors. The ten-gate catalogue covers **exactly 24 of them**. Coordinate permutations, flips of address bits and simultaneous complementation of all data and the output reduce these to two representatives, each with an orbit of size 12.

| Low selector bits | One free face, high selector 0 | One free face, high selector 1 | Two free parallel edges, high selector 0 | Two free parallel edges, high selector 1 |
| --- | --- | --- | --- | --- |
| $`00_2`$ | $`0 \mapsto x_{0}`$ | $4 \mapsto 0$ | $0 \mapsto 1$ | $`4 \mapsto x_{4}`$ |
| $`01_2`$ | $`1 \mapsto x_{1}`$ | $5 \mapsto 0$ | $1 \mapsto 1$ | $`5 \mapsto x_{5}`$ |
| $`10_2`$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ |
| $`11_2`$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ |

Each entry gives an address and its value. The variable $`x_{i}`$ denotes a free datum. In the first representative all four fixed data are zero. In the second representative addresses 0 and 1 are fixed to one, while 6 and 7 are fixed to zero. Every four-free cofactor outside the two orbits needs at least 11 gates.

##### 6.1 Run the finite proof

From the multiplexer directory in the companion archive, run `python -B verify_nineteen.py`. The driver compiles the $`C`$# programs using the .NET Framework compiler on Windows or mcs and Mono. It regenerates the two-free leaves and the independent three-free bound, reconstructs all four profile tables and the earlier 1,200 records, then checks each of the 381 new records and all four restoration controls.

The three-free census checks 1,720,320 six-variable target words in 30 classes. Its seven-gate layer visits 15,440 wirings and 2,187,440 final evaluations with no matches. The complete derivation of the six-free minimum floor and the earlier seven-free lower bound is reproduced separately by `python -B verify_exact.py`.

The detailed structural proof is in `mux-seven-19-proof.md`. Its circuit enumeration permits every intermediate signal to feed multiple later gates.

<a id="supplement-07-section-7"></a>

#### 7. Which five-data cofactors cost thirteen?

**Exactly 96 of the 448 five-free cofactors have size 13.** Each of the other 352 requires at least 14 gates.

Choose five free addresses, then assign bits to the remaining three. The table gives one representative of each size-13 class under coordinate permutations, address-bit flips and simultaneous complementation of the data and output.

| Free addresses | Fixed to one | Fixed to zero | Class size |
| --- | --- | --- | --- |
| 0, 1, 2, 3, 4 | None | 5, 6, 7 | 48 |
| 0, 2, 3, 4, 5 | 1 | 6, 7 | 48 |

##### 7.1 Ruling out a datum with two readers

The four-free restoration check in Section 5 already excludes any irregular datum with a unique reader. To extend the 309-circuit catalogue to every five-free circuit of size 13, consider a datum read more than once. Choose its phase $y$ so that setting $y = 0$ forces its last reader $Z$ to zero. Every reader and a consumer of $Z$ disappear. The four-free floor of ten permits exactly two readers and one consumer $H$. A positive reading would make $H$ constant and force a fourth deletion or a constant output, so $H$ reads $\neg Z$.

If the earlier reader $X$ also uses $y$ positively, $X$ becomes zero. Its successors would have to be among $Z$ and $H$. A direct edge from $X$ to $H$ would make $H$ constant, forcing a fourth deletion. Therefore $X$ could feed only $Z$. With $X = y \land U$, either $Z = y \land X$ or $Z = y \land \neg X$ simplifies in the original circuit and saves a gate.

The only remaining signs give $X = \neg y \land U$ and $Z = y \land V$. Switching $y$ to one first clamps the uses of $X$, then conditionally clamps the uses of $H$ under the updated guard $V$. The cuts can overlap. In that case the second clamp takes priority at a shared socket. Restoring a datum must toggle all 16 rows of one missing address and no other row.

Across all 72 ten-gate four-free circuits, the native checker evaluated 323,208 ordered cut pairs and 14,221,152 guarded truth tables. It found zero missing-address hits. An independent Python implementation agrees and accepts controls with overlapping and disjoint cuts. The 309 regular circuits are therefore exhaustive at size 13. Their two classes each contain 48 distinct functions.

The companion archive includes the proof in `five-free-classification.md` and the two implementations in `verify_double_read.py` and `MuxDoubleReader.cs`.

<a id="supplement-07-section-8"></a>

#### 8. The complete five- and six-free spectrum

Fifteen ordinary circuits attain the lower bounds for every symmetry class with five or six free data. For five free data, the preceding classification gives the two classes with minimum 13 and a floor of 14 everywhere else. For six free data, the uniform floor is 16.

| Free data | Exact minimum | Cofactors | Symmetry classes |
| --- | --- | --- | --- |
| Five | 13 gates | 96 | 2 |
| Five | 14 gates | 352 | 7 |
| Six | 16 gates | 112 | 6 |

##### 8.1 Sharing one selector gate

Let $a, b$ and $c$ be the low, middle and high selector bits. Computing $\neg b \land \neg c$ once and reusing its output gives 14-gate circuits for two five-free representatives. One fixes addresses 5 and 6 to one and address 7 to zero. The other fixes addresses 2, 4 and 7 to zero. Their free-address and fixed-one masks are **(31, 96)** and **(107, 0)**, with 48 and 16 functions in their respective classes.

The same shared conjunction yields a $`16`$-gate circuit when addresses 4 and 7 are both zero. When addresses 0 and 7 are both zero, a circuit of the same size reuses $a \land \neg c$. These are the equal-valued distance-two and antipodal cases. The sixteen-gate minimum holds for every choice of the two fixed addresses and both fixed bits.

##### 8.2 A sixteen-gate formula with unequal fixed values

Fix address 4 at one and address 7 at zero. When $c = 1$, four gates select the required value for the high addresses.

```math
(\neg a \land (\neg b \lor x_{6})) \lor (\neg b \land x_{5})
```

A nine-gate four-data multiplexer supplies the low addresses. Choosing between the two branch results on $c$ takes three more gates.

The archive contains the fifteen signed gate lists in `small-upper-gates.txt`. Running `verify_small_upper.py` checks all 5,376 input rows and verifies that the fifteen address orbits cover all 448 five-free and 112 six-free functions. An independent evaluator also checks the gate lists and a separate orbit computation reproduces the counts.

<a id="supplement-08"></a>

### 10.8  Exact gate counts for all 6,561 restrictions of the eight-data multiplexer

[Standalone Markdown edition](../../../research/reports/Exact-gate-counts-for-all-6561-multiplexer-restrictions.md)



#### Contents

- [1. The complete spectrum](#supplement-08-section-1)
- [2. Reading an optimal gate list](#supplement-08-section-2)
- [3. How the small cases reach their lower bounds](#supplement-08-section-3)
- [4. Four through eight free data](#supplement-08-section-4)
- [A.1. The eight-data multiplexer with one datum fixed](#supplement-08-section-a-1)
- [A.2. Finding a pair that loses five gates](#supplement-08-section-a-2)
- [A.3. Only two kinds of restoration remain](#supplement-08-section-a-3)
- [A.4. The circuits that can remain](#supplement-08-section-a-4)
- [A.5. Full truth tables rule out restoration](#supplement-08-section-a-5)
- [A.6. Which four-data cofactors cost ten?](#supplement-08-section-a-6)
- [A.7. Which five-data cofactors cost thirteen?](#supplement-08-section-a-7)
- [A.8. The complete five- and six-free spectrum](#supplement-08-section-a-8)

<a id="supplement-08-section-1"></a>

#### 1. The complete spectrum

Each of the eight data inputs may stay free, be fixed to zero, or be fixed to one. The three selector inputs remain available. The table gives the exact minimum for every such restriction in circuits with binary AND and OR gates, free negation, free constants, and unrestricted sharing.

##### 1.1 Minimum gates and number of labeled restrictions

| Free data | Choices | Gate count (number of restrictions) |
| --- | --- | --- |
| 0 | 256 | 0 (8), 1 (24), 2 (64), 3 (30), 4 (104), 5 (8), 6 (18) |
| 1 | 1,024 | 3 (208), 4 (96), 5 (384), 6 (208), 7 (112), 8 (16) |
| 2 | 1,792 | 5 (168), 6 (432), 7 (704), 8 (288), 9 (200) |
| 3 | 1,792 | 8 (544), 9 (688), 10 (432), 11 (128) |
| 4 | 1,120 | 10 (24), 11 (664), 12 (416), 13 (16) |
| 5 | 448 | 13 (96), 14 (352) |
| 6 | 112 | 16 (112) |
| 7 | 16 | 19 (16) |
| 8 | 1 | 21 (1) |

For example, fixing four inputs leaves 1,120 labeled cases. The two extremes occur on 24 cases at ten gates and 16 cases at thirteen. Fixing one datum always leaves exactly nineteen gates, regardless of which address or value is fixed.

##### 1.2 Checking a particular restriction

The companion archive contains 147 representative gate lists and a lookup that returns an optimal circuit for any two address masks. After expanding the symmetries, its independent evaluator checked all 6,561 circuits on all 524,288 relevant input rows. The lower-bound replays are included separately.

<a id="supplement-08-section-2"></a>

#### 2. Reading an optimal gate list

Let $F$ mark the free addresses and $B$ the addresses fixed to one. Address zero is the low bit of each mask. All remaining addresses are fixed to zero. A gate list uses signed wires feeding binary AND gates. A complemented wire is free, so a signed AND also implements OR by De Morgan’s law.

##### 2.1 The hardest four-free case

Choose $F=23$ and $B=104$. Addresses 0, 1, 2 and 4 are free. Addresses 3, 5 and 6 contain one, and address 7 contains zero. The following circuit has thirteen gates. The lower bound in Section 4 proves that it is minimum. Here $`s_{0}`$ is the low selector bit and $`x_{i}`$ is the datum at address $i$.

```math
\begin{aligned}
g_{1} &= \neg s_1 \land \neg s_2 \cr
g_{2} &= \neg s_1 \land \neg x_4 \cr
g_{3} &= s_2 \land \neg g_{2} \cr
g_{4} &= s_1 \land x_2 \cr
g_{5} &= \neg g_{3} \land \neg g_{4} \cr
g_{6} &= x_0 \land g_{1} \cr
g_{7} &= g_{5} \land \neg g_{6} \cr
g_{8} &= \neg s_0 \land g_{7} \cr
g_{9} &= \neg x_1 \land g_{1} \cr
g_{10} &= s_1 \land s_2 \cr
g_{11} &= \neg g_{9} \land \neg g_{10} \cr
g_{12} &= s_0 \land \neg g_{11} \cr
g_{13} &= \neg g_{8} \land \neg g_{12} \cr
\mathrm{output} &= g_{13}
\end{aligned}
```

Permuting or complementing selector coordinates moves this pattern to a new address. Complementing the output and every free datum swaps its fixed zeros and ones. These operations preserve circuit size and give exactly the 16 hardest four-free choices.

##### 2.2 Reproducing the lookup

From the extracted archive, use the following command for the example above. The output gives the gate count and the ordinary signed-wire record.

```text
python -B lookup/cofactor_lookup.py 23 104
```

Use `--verify` in place of the masks to check all labeled cases. The companion JSON also indexes every minimum by the base-three word of the eight slot states, with address zero as the low trit.

<a id="supplement-08-section-3"></a>

#### 3. How the small cases reach their lower bounds

A candidate circuit proves an upper bound when it returns the selected value at every input. A matching lower bound must exclude every smaller circuit, including circuits that reuse intermediate gates. The archive combines direct enumeration on few essential inputs with reductions obtained by fixing a datum.

##### 3.1 Zero and one free datum

With all data fixed, the target is an arbitrary function of three selector bits. Eight functions need zero gates, the two constants and six signed selector literals. The census counts only essential variables, renames and complements inputs when enumerating candidates, and tests all corresponding targets. With one free datum the function has at most four essential inputs. The same direct search supplies the lower bounds across all resulting truth tables.

##### 3.2 Two free data

The three selectors and the two data inputs give five essential inputs. A direct signed-gate census through eight gates settles the lower bound on each orbit, using size nine as the floor for any target it misses. Ordinary nine-gate constructions attain that floor for the five remaining orbits. The 38 address-symmetry classes together give 1,792 labeled restrictions.

##### 3.3 The last three-free cases

A six-input gate census, lower bounds from fixing a datum and explicit constructions settle all but three possible ten-gate orbits. Their representatives have masks (7,120), (22,104), and (22,105). For each, fixing the free datum at address 1 to zero or one gives respective two-free minima of nine and eight.

If a ten-gate circuit read this datum at two or more gates, fixing it at the absorbing value of its last reader would delete at least three gates. Both restricted functions need at least eight. A lone reader must have an absorbing setting of one, a single successor, and exactly two gates must disappear. Its eight-gate cofactor would therefore admit a conditional change at a subset of the uses of one wire.

The independent five-input census examined 486,356,960 final evaluations at eight gates. The 2,590 eligible lists admit no conditional change that toggles precisely the required four rows. Eleven-gate witnesses attain the resulting lower bound. Across all three-free inputs the exact sizes are eight through eleven, with the multiplicities in Section 1.

<a id="supplement-08-section-4"></a>

#### 4. Four through eight free data

##### 4.1 Four free data

An ordinary circuit for each of 28 symmetry representatives gives the upper bounds. Any four-free circuit with eleven gates or fewer has tight restrictions when a datum is fixed. For seven candidate orbits at size eleven, the search enumerates single readers with zero, one or two pairs of gates sharing a successor. If a reader is irregular or the datum is read several times, its absorbing restriction must leave one of the eight-gate three-free circuits.

Of the 2,024 ordinary circuits reconstructed at that boundary, 990 have a missing address relevant to the two candidates permitting an irregular reader. None can restore the required change. For the last orbit at twelve gates, (23,104), every one-datum restriction needs at least ten gates. Only regular readers remain. The two-pair search checked 313,693 topologies and 709,691,292 flag and output trials, with no match. The archive includes working insertion controls and a complete native replay.

##### 4.2 Five, six and seven free data

At five free data, exactly two symmetry orbits attain thirteen gates. An independent search for a multiply read input on a four-free cofactor examined 14,221,152 guarded whole-table simulations and found zero matches. The other five-free choices have fourteen-gate circuits. At six free data all 112 choices attain the common sixteen-gate lower bound.

At seven free data, a hypothetical eighteen-gate circuit must reduce to one of the enumerated four- or five-free configurations. An exhaustive restoration check on 381 candidate gate lists excludes all of them. A Shannon multiplexer tree with one constant datum uses nineteen gates. Appendix A gives the detailed enumeration and its controls.

##### 4.3 The unrestricted multiplexer

If a datum has several direct readers, fixing it eliminates at least two gates. If it has just one reader, its absorbing setting eliminates both the reader and a successor. The reader cannot itself be the output because a seven-free restriction still selects other data. A full circuit must therefore have at least $19+2=21$ gates. The balanced tree of seven three-gate switches attains twenty-one.

For $D$ a power of two at least eight, this base case yields $`C(D)\ge 2D+\log_{2} D+2`$. Fixing one half of the data removes at least $D$ gates, and fixing the selector that chooses that half removes one more. Iterating $C(D)\ge C(D/2)+D+1$ proves the formula. [Carmosino, Dang and Jackman, proof of Theorem 12](https://arxiv.org/pdf/2604.23958).

#### Appendix A. Proof for one fixed datum

<a id="supplement-08-section-a-1"></a>

##### A.1. The eight-data multiplexer with one datum fixed

Three selector bits specify an address from 0 to 7. At seven of those addresses, the circuit must return an independent data bit. At the eighth, it must return a prescribed constant. How much does fixing that one input save?

**Every one of the sixteen restrictions has exact circuit size 19.** Gates are binary AND or OR. Wire negations and constants are free, and a wire may feed any number of gates. The full eight-data multiplexer has exact size 21.

###### A.1.1 The circuit attaining 19

A normal two-way switch uses three gates to choose between $u$ and $v$ under selector $a$. When $u$ is fixed at zero its output is $a \land v$. When $u$ is fixed at one its output is $\neg a \lor v$. Fixing the other input exchanges the selector phases. The bottom switch containing the fixed datum therefore takes one gate, and the other six switches take three each. The construction checks on all 1,024 rows for every fixed address and value.

Flipping address bits can move the fixed datum to any of the eight addresses. Complementing the output and all data exchanges the two fixed values. These changes cost no gates, so all sixteen restrictions have the same minimum size.

###### A.1.2 Why an eighteen-gate circuit would be different

Fixing data to the values that force their first gates to zero saves gates downstream. In an eighteen-gate candidate, every free datum would have just one direct reader and that reader would have just one successor. The first step finds two data whose readers merge and whose joint removal must save five gates. That would leave an optimal thirteen-gate circuit on five free data.

The last step works backwards. Keep the wires of every possible four- and five-data circuit that can remain, then try to reinsert the deleted gates. None of the 309 five-data circuits can regain both missing addresses. A separate check on 72 four-data circuits covers the possibility that the five-data circuit has a less regular wire pattern.

<a id="supplement-08-section-a-2"></a>

##### A.2. Finding a pair that loses five gates

Represent gates as ANDs with signed inputs and output. The direct reader of datum $i$ is $`G_{i} = y_{i} \land W_{i}`$, where $`y_{i} = x_{i} \oplus d_{i}`$ and $`d_{i}`$ is the absorbing value. Every six-free cofactor needs 16 gates. Multiple readers, multiple successors of $`G_{i}`$, or a positive reading of $`G_{i}`$ would allow its removal to save at least three. Hence its unique successor reads $`\neg G_{i}`$. Distinct data have distinct direct readers because all are independently selectable.

###### A.2.1 Collect the private reader wires

A group exposes the conjunction $B$ of its members’ negated readers. When $B$ has only one successor and is read positively there, two groups can merge at that gate. If there is just one group, it closes by multiplying the other signed input by $B$. Stop a group when its inhibitor $B$ is used more than once or is read negatively by its unique successor. Its internal wires then have no outside uses.

A closed group can be reassociated into a sequence of singleton operations at the same cost. Each stopped group can use one pair of direct readers followed by singletons. Therefore zero or one stopped groups would give a circuit with at most one common-reader pair. With all data absorbing, those cases have four or five raw selector gates. Exact reconstruction leaves zero witnesses among 300,350 and 16,991,332 normalized cores, respectively.

###### A.2.2 Exclude groups of three or more

At least two groups stop. If each contains three or more data, the sizes must be 3 and 3 with one closed singleton, or 3 and 4. Absorb the optional singleton. Both patterns have six raw gates on the selectors and two activity flags. The 1,088 admissible seven-free baseline and address-mask pairs project to 142 distinct baseline vectors.

Of the 134 vectors in the earlier full-multiplexer proof, none yielded a $`3`$-and-4 circuit. Their 1,200 triple-pair wirings could not restore even one missing datum. The eight additional vectors give 16 preliminary triple-pair splits and zero completed wirings. A stopped group must therefore contain exactly two data. Its activation $`A = G_{i} \lor G_{j}`$ costs three gates, and absorbing it removes at least two more.

<a id="supplement-08-section-a-3"></a>

##### A.3. Only two kinds of restoration remain

Five-free cofactors need at least 13 gates. Fixing the two members of the stopped pair in an 18-gate candidate must remove exactly five gates. Three form the activation A. The other two gates connect it to the rest of the circuit. The same accounting applies later to a single reader when one datum and three gates disappear.

| Pattern | Effect when the activation is one |
| --- | --- |
| Two branches | Two gates each read $\neg A$. They clamp two possibly different wires on their respective outgoing sockets. |
| One branch | An AND $K = A \land U$ is followed by a gate reading $\neg K$. This clamps one carrier under the additional signed guard $U$. |

###### A.3.1 Why these cases cover every use of A

If A has more than one successor, it can have only two. If one reads A positively it becomes constant when $A = 0$. Its only possible consumer is the other deleted gate, which must then combine signed versions of A and $A \land U$. The result simplifies to a constant, an existing signed wire, or a single AND of A and $\neg U$. A gate was already redundant. Both successors therefore read $\neg A$ and pass their other inputs at baseline.

If the stopped activation has one successor, that gate reads A positively and becomes zero. It has exactly one successor, which reads its negation. Otherwise an extra gate would disappear or the restricted output would be constant. The second gate passes its signed carrier at baseline.

###### A.3.2 Allow fan-out and nested uses

Mark a socket for each input of a retained gate and for the final output. Bypassing a neutral gate traces its affected sockets back to a physical wire. When one of two clamping gates originally takes the other as its carrier, assign each socket to the last clamp on its path. The resulting sets are disjoint. Both clamps have fixed outputs when $A$ is one and pass their carriers when $A$ is zero, so this assignment preserves the truth table. An earlier gate with no independent socket would itself be redundant.

<a id="supplement-08-section-a-4"></a>

##### A.4. The circuits that can remain

Each of the remaining five data still has a unique direct reader. If its original reader disappears, it must pass the data literal because the datum remains selectable. Its former unique successor then reads that literal. In the one-branch case the first exterior gate becomes constant, so only the second could pass a surviving datum. Its successor persists.

In the two-branch case, losing both a reader $G$ and its original successor $H$ would give $G = y \land \neg A$ and $H = \neg G \land \neg A$. Then $H = \neg y \land \neg A$ and the original $G$ could have been removed. This leaves a unique direct reader in every case.

###### A.4.1 Reduce an irregular five-data reader once more

Call a reader regular when it has exactly one successor, which reads its negation. If a reader in the five-free circuit is irregular, absorbing it saves its own gate and at least two exterior gates. The four-free floor is ten, so exactly three disappear. The same two exterior patterns apply. Every ten-gate four-free circuit has regular readers because a three-free cofactor needs at least eight gates.

###### A.4.2 Enumerate all regular possibilities

With $k$ pairs of direct readers sharing a successor, the four-free circuits leave $2+k$ raw selector gates and the five-free circuits leave $3+k$. Each candidate records all connections, including wire identities used by guards. The exact reconstruction checks which output sockets each conditional clamp reaches, enumerates the nesting order of coincident cuts, and checks guard dependencies and acyclicity before evaluating the full truth table.

| Free data | Required size | Zero pairs | One pair | Two pairs | Records |
| --- | --- | --- | --- | --- | --- |
| Four | 10 | 24 | 24 | 24 | 72 |
| Five | 13 | 200 | 77 | 32 | 309 |

The two-pair search can assign the zero-source sockets to the two distinct activity flags before reconstructing the guards. A gate fed an actual literal constant in a minimum circuit would have simplified. All physical zero occurrences in the contracted selector circuit therefore arise from a flag, and the flags partition those sockets. The size counts retain gate identities even when two circuits agree as functions.

<a id="supplement-08-section-a-5"></a>

##### A.5. Full truth tables rule out restoration

For a proposed wire and a nonempty set of receiving sockets, temporarily clamp that signal to either bit. For a two-branch restoration make both clamps at once. Let $\Delta$ be the bitwise change in the cofactor output table over every selector and data assignment.

To restore address $i$, $`\Delta\land W_i`$ must equal its entire address slab. In the one-branch pattern, intersect $\Delta$ with the additional guard $U$ first. A slab contains every assignment of the existing data at address $i$ and no row at another address.

A stopped pair has two member guards. Each one must isolate its own missing address under the same clamp choices and the same common guard. Both guards are earlier than the activity signal they create. Trace their original wires through the bypassed gates to enumerate every possible signed cofactor wire. Existing data primaries and constants are admitted.

| Cofactor circuits | Addresses to restore | One-branch tests | Two-branch tests | Hits |
| --- | --- | --- | --- | --- |
| 72 four-free | 1 | 6,288 | 13,854 | 0 |
| 309 five-free | 2 | 35,362 | 67,436 | 0 |

These counts include interventions that pass the preliminary requirement that every row of at least the requisite number of address slabs changes. The one-branch column then counts choices of common guard. A native checker and an independent Python implementation using integer truth tables obtain identical results. Both patterns have positive controls for adding one and two data.

The first zero rules out an irregular reader in the five-free remainder. The second shows that a regular five-free remainder cannot regain the stopped pair. Every eighteen-gate candidate required such a pair, completing the lower bound. An independent ordinary-gate evaluator also checks the 381 recorded cofactor circuits on 88,320 input rows.

The result also recovers the 21-gate lower bound for the unrestricted eight-data function. Fix a datum at the absorbing setting of its last direct reader. At least that reader and a consumer disappear. The remaining circuit must contain at least 19 gates.

<a id="supplement-08-section-a-6"></a>

##### A.6. Which four-data cofactors cost ten?

There are 70 choices of four free addresses and 16 assignments to the other four, giving 1,120 cofactors. The ten-gate catalogue covers **exactly 24 of them**. Coordinate permutations, flips of address bits and simultaneous complementation of all data and the output reduce these to two representatives, each with an orbit of size 12.

| Low selector bits | One free face, high selector 0 | One free face, high selector 1 | Two free parallel edges, high selector 0 | Two free parallel edges, high selector 1 |
| --- | --- | --- | --- | --- |
| $`00_2`$ | $`0 \mapsto x_{0}`$ | $4 \mapsto 0$ | $0 \mapsto 1$ | $`4 \mapsto x_{4}`$ |
| $`01_2`$ | $`1 \mapsto x_{1}`$ | $5 \mapsto 0$ | $1 \mapsto 1$ | $`5 \mapsto x_{5}`$ |
| $`10_2`$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ |
| $`11_2`$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ |

Each entry gives an address and its value. The variable $`x_{i}`$ denotes a free datum. In the first representative all four fixed data are zero. In the second representative addresses 0 and 1 are fixed to one, while 6 and 7 are fixed to zero. Every four-free cofactor outside the two orbits needs at least 11 gates.

###### A.6.1 Run the finite proof

From the multiplexer directory in the companion archive, run `python -B verify_nineteen.py`. The driver compiles the $`C`$# programs using the .NET Framework compiler on Windows or mcs and Mono. It regenerates the two-free leaves and the independent three-free bound, reconstructs all four profile tables and the earlier 1,200 records, then checks each of the 381 new records and all four restoration controls.

The three-free census checks 1,720,320 six-variable target words in 30 classes. Its seven-gate layer visits 15,440 wirings and 2,187,440 final evaluations with no matches. The complete derivation of the six-free minimum floor and the earlier seven-free lower bound is reproduced separately by `python -B verify_exact.py`.

The detailed structural proof is in `mux-seven-19-proof.md`. Its circuit enumeration permits every intermediate signal to feed multiple later gates.

<a id="supplement-08-section-a-7"></a>

##### A.7. Which five-data cofactors cost thirteen?

**Exactly 96 of the 448 five-free cofactors have size 13.** Each of the other 352 requires at least 14 gates.

Choose five free addresses, then assign bits to the remaining three. The table gives one representative of each size-13 class under coordinate permutations, address-bit flips and simultaneous complementation of the data and output.

| Free addresses | Fixed to one | Fixed to zero | Class size |
| --- | --- | --- | --- |
| 0, 1, 2, 3, 4 | None | 5, 6, 7 | 48 |
| 0, 2, 3, 4, 5 | 1 | 6, 7 | 48 |

###### A.7.1 Ruling out a datum with two readers

The four-free restoration check in Section A.5 already excludes any irregular datum with a unique reader. To extend the 309-circuit catalogue to every five-free circuit of size 13, consider a datum read more than once. Choose its phase $y$ so that setting $y = 0$ forces its last reader $Z$ to zero. Every reader and a consumer of $Z$ disappear. The four-free floor of ten permits exactly two readers and one consumer $H$. A positive reading would make $H$ constant and force a fourth deletion or a constant output, so $H$ reads $\neg Z$.

If the earlier reader $X$ also uses $y$ positively, $X$ becomes zero. Its successors would have to be among $Z$ and $H$. A direct edge from $X$ to $H$ would make $H$ constant, forcing a fourth deletion. Therefore $X$ could feed only $Z$. With $X = y \land U$, either $Z = y \land X$ or $Z = y \land \neg X$ simplifies in the original circuit and saves a gate.

The only remaining signs give $X = \neg y \land U$ and $Z = y \land V$. Switching $y$ to one first clamps the uses of $X$, then conditionally clamps the uses of $H$ under the updated guard $V$. The cuts can overlap. In that case the second clamp takes priority at a shared socket. Restoring a datum must toggle all 16 rows of one missing address and no other row.

Across all 72 ten-gate four-free circuits, the native checker evaluated 323,208 ordered cut pairs and 14,221,152 guarded truth tables. It found zero missing-address hits. An independent Python implementation agrees and accepts controls with overlapping and disjoint cuts. The 309 regular circuits are therefore exhaustive at size 13. Their two classes each contain 48 distinct functions.

The companion archive includes the proof in `five-free-classification.md` and the two implementations in `verify_double_read.py` and `MuxDoubleReader.cs`.

<a id="supplement-08-section-a-8"></a>

##### A.8. The complete five- and six-free spectrum

Fifteen ordinary circuits attain the lower bounds for every symmetry class with five or six free data. For five free data, the preceding classification gives the two classes with minimum 13 and a floor of 14 everywhere else. For six free data, the uniform floor is 16.

| Free data | Exact minimum | Cofactors | Symmetry classes |
| --- | --- | --- | --- |
| Five | 13 gates | 96 | 2 |
| Five | 14 gates | 352 | 7 |
| Six | 16 gates | 112 | 6 |

###### A.8.1 Sharing one selector gate

Let $a, b$ and $c$ be the low, middle and high selector bits. Computing $\neg b \land \neg c$ once and reusing its output gives 14-gate circuits for two five-free representatives. One fixes addresses 5 and 6 to one and address 7 to zero. The other fixes addresses 2, 4 and 7 to zero. Their free-address and fixed-one masks are **(31, 96)** and **(107, 0)**, with 48 and 16 functions in their respective classes.

The same shared conjunction yields a $`16`$-gate circuit when addresses 4 and 7 are both zero. When addresses 0 and 7 are both zero, a circuit of the same size reuses $a \land \neg c$. These are the equal-valued distance-two and antipodal cases. The sixteen-gate minimum holds for every choice of the two fixed addresses and both fixed bits.

###### A.8.2 A sixteen-gate formula with unequal fixed values

Fix address 4 at one and address 7 at zero. When $c = 1$, four gates select the required value for the high addresses.

```math
(\neg a \land (\neg b \lor x_{6})) \lor (\neg b \land x_{5})
```

A nine-gate four-data multiplexer supplies the low addresses. Choosing between the two branch results on $c$ takes three more gates.

The archive contains the fifteen signed gate lists in `small-upper-gates.txt`. Running `verify_small_upper.py` checks all 5,376 input rows and verifies that the fifteen address orbits cover all 448 five-free and 112 six-free functions. An independent evaluator also checks the gate lists and a separate orbit computation reproduces the counts.

<a id="supplement-09"></a>

### 10.9  Recovering completions from masked-key observations

[Standalone Markdown edition](../../../research/reports/Recovering-completions-from-masked-key-observations.md)



#### Contents

- [1. What an observation determines](#supplement-09-section-1)
- [2. The conflict graph of a fiber](#supplement-09-section-2)
- [3. The optimal list after parity observations](#supplement-09-section-3)
- [4. Recovering a cover without an inverse](#supplement-09-section-4)
- [5. A sharp inversion test](#supplement-09-section-5)
- [6. A worst-case list can reveal a SAT witness](#supplement-09-section-6)
- [7. Changing headers in the record reduction](#supplement-09-section-7)
- [8. A rank cost for transferring hardness](#supplement-09-section-8)
- [9. One spare output bit](supplements-07.md#supplement-09-section-9)
- [10. Recovering hidden affine fibers locally](supplements-07.md#supplement-09-section-10)
- [11. Why two flips suffice at one spare bit](supplements-07.md#supplement-09-section-11)
- [12. When a fiber needs several tables](supplements-07.md#supplement-09-section-12)
- [13. When the graph has a unique optimum](supplements-07.md#supplement-09-section-13)
- [14. Equal-size fibers with prescribed answers](supplements-07.md#supplement-09-section-14)
- [15. Filling the row and column quotas](supplements-07.md#supplement-09-section-15)
- [16. Realizing a whole query transcript](supplements-07.md#supplement-09-section-16)

<a id="supplement-09-section-1"></a>

#### 1. What an observation determines

A masked graph table prescribes two bits in each four-entry square. The writer knows a key for every vertex. An observer sees some function of those keys. How many total Boolean tables must the observer list to ensure that one of them supplies every missing entry consistently?

For arbitrary parity observations, a shortest list can be computed deterministically in time proportional to its length, up to polynomial factors. For nonlinear observations, even when one table serves an entire fiber, finding that table can be as hard as inverting a specified permutation.

##### 1.1 When an evaluator reveals a minimum cover

Suppose that a public encoder has $M$ possible outputs, at most $p$ completions serve each output, and the graph has minimum cover size $\tau$. With $L$ independent key positions, counting forces $Mp \ge 2^{L\tau}$. At equality, if $`L \gt \lfloor \log_{2} p\rfloor`$, a deterministic algorithm with access to the forward encoder alone finds a minimum vertex cover using $O(pv)$ evaluations on a $`v`$-vertex graph.

With one spare bit and one table per observation, a random key and its single and double flips recover a minimum cover with probability at least $1-2/L$. Even when all outputs are equally likely, a general deterministic algorithm would imply $\mathrm{P}=\mathrm{NP}$. Sections 9–16 give these proofs and deterministic algorithms for hidden affine fibers and for balanced observations with a unique optimum.

##### 1.2 Scope of the reduction question

The extraction and inversion theorems separate two tasks. The first asks for a cover of a public graph. The second asks for a completion compatible with keys behind a particular published value. The permutation construction makes the published word uniform for every permutation. A deterministic reduction from SAT to ordinary scalar MCSP still requires a circuit-size gap between the two source cases. [Goldberg, Juvekar and Kabanets, §1](https://eccc.weizmann.ac.il/report/2026/091/download/).

<a id="supplement-09-section-2"></a>

#### 2. The conflict graph of a fiber

Let $G$ have $v$ vertices. A key $K$ gives one bit to every vertex at each of $L$ positions, for $d=vL$ bits in total. At edge $uv$ and position $r$, write a for the pair of key bits. The partial table prescribes zero at a and one at the complementary address $a\oplus 11$. A candidate completion $T$ prints all four bits of each square. This is the construction in §3.2 of the supplied monograph.

For a four-bit square $t$ the permitted pairs are those $c$ with $t(c)=0$ and $t(c\oplus 11)=1$. Each antipodal pair contributes at most one possibility. The result is empty, a singleton, or two points sharing one coordinate. Collect the forced endpoint bits across all edges. If they agree, the compatible keys form exactly a coordinate subcube. At each position the pinned vertices form a cover.

Known values on a cover also suffice to print a table. On an edge use one of its covered endpoints and return its ciphertext bit XOR its key bit. This gives the prescribed zero and one for every key with the indicated values.

Join two keys when they differ at both endpoints of one edge in one position. For every nonempty observation fiber, the exact minimum list length is the chromatic number of this graph on the keys in that fiber.

A single table serves an independent set. In each square, the keys in that set use at most two patterns, with at least one common fixed coordinate. Conversely opposite patterns prescribe conflicting labels, so each compatible table serves only an independent set. Color each key by its first successful table, or print a table for each color class. [Witsenhausen on zero-error coding and graph coloring](https://ieeexplore.ieee.org/document/1055607/).

##### 2.1 One underlying edge already realizes all finite graphs

For a desired graph $H$, represent each of its vertices by a key and each of its edges by a position. Put 00 at the first endpoint, 11 at the second, and 01 everywhere else. Add binary identifier positions using only 00 and 01. The keys are distinct and conflict exactly on $H$. Thus deciding whether three completions suffice is NP-complete even when the fiber is explicitly listed. [Garey, Johnson and Stockmeyer on graph 3-colorability](https://doi.org/10.1016/0304-3975%2876%2990059-1).

<a id="supplement-09-section-3"></a>

#### 3. The optimal list after parity observations

Suppose the observation is $AK+b$ over the binary field. A row may mix key bits from all vertices and positions. Put $R=\mathrm{row}(A)$. For any choice $W$ of a cover in each position, write $E(W)$ for the span of the corresponding coordinate unit vectors, and set $\rho$ to the minimum of $\dim (R+E(W))-\dim R$ over all such choices.

Every nonempty fiber has a shortest list of exactly $2^{\rho}$ tables. For a uniform key in that fiber, a list of $p$ tables can succeed with probability at most $\min (1,p/2^{\rho})$, and this probability is attained.

The coordinate literals forced by a compatible table have incremental rank at least $\rho$. Given the observation, their probability is either zero or two to the negative incremental rank. Add this bound over the $p$ tables. Conversely, fix a minimizing family of covers. Its specified coordinates have exactly $2^{\rho}$ equally likely assignments on the fiber. Print the endpoint table for each selected assignment. These slices cover the corresponding fraction.

##### 3.1 Search in time proportional to the optimum list length

Start with the public $`\mathrm{span}\,R`$. If its coordinate units already give a cover in every layer, stop. Otherwise take an uncovered edge in some layer. Branch on adding its first or its second endpoint unit. Each increases dimension by one, and a feasible extension must contain at least one of them. Try depth bounds from zero until the first success. The search visits $O(2^{\rho})$ nodes in total. Gaussian elimination then enumerates all the coordinate assignments and their full tables in $2^{\rho}$ times polynomial input size.

##### 3.2 Recover a cover directly from the observed forms

A faster procedure adjoins both endpoint units whenever an edge is uncovered. At least one belongs to any fixed optimal cover family, and lies outside the previous span. Hence there are at most $\rho$ iterations. The final dimension is at most $\mathrm{rank} (A)+2\rho$. Its coordinate units cover every layer. Choosing the smallest layer gives a verified cover of size at most $\lfloor (\mathrm{rank} (A)+2\rho)/L\rfloor$, using only the public matrix and graph.

A public adaptive sequence of parity queries obeys the same decoding theorem on each feasible transcript. The queries along that transcript and their answers specify its affine fiber.

<a id="supplement-09-section-4"></a>

#### 4. Recovering a cover without an inverse

Each compatible table admits at most $2^{d-L\tau}$ keys. If at most $p$ such tables cover each of at most $M$ observations, summing over all keys proves $Mp\ge 2^{L\tau}$. At equality, every table in a witnessing list attains the maximum volume. Every box lies wholly inside its fiber, the boxes are disjoint, and each pins a minimum cover at every position. Otherwise the sum would fall short of $2^{d}$.

Choose any key $K$. At position $r$ compute the set $`D_{r}(K)`$ of vertices whose individual flip changes the public observation. A flip of an unpinned bit stays in the same box, hence in the same fiber. Thus $`D_{r}(K)`$ is contained in that box’s minimum cover. For $p=1$ the fiber is the whole box, so a single such test at each vertex recovers its minimum cover.

For general $p$, search breadth first. At a node with key $K$ inspect its next unused position. If $`D_{r}(K)`$ covers the graph, return it. Otherwise choose an uncovered edge $uv$. Create two children by flipping $u$ alone and $v$ alone at that position.

Both children keep the original observation. They differ at both endpoints of $uv$, and every descendant keeps those differences because later flips use fresh positions. Consequently all keys at the same search depth are pairwise conflicting. If $`L\gt \lfloor \log_{2} p\rfloor`$ and no cover appeared, depth $`\lfloor \log_{2} p\rfloor +1`$ would contain more than $p$ mutually conflicting keys in one fiber. The search therefore returns a minimum cover in $O(pv)$ forward evaluations.

##### 4.1 With slack, sensitivity is a separate sufficient condition

Suppose the total number of sensitive individual key bits is at most $B$ on every input. At each node inspect all fresh positions and choose one whose set $`D_{r}(K)`$ is smallest. The same conflict argument returns a cover by depth $`\lfloor \log_{2} p\rfloor`$. At that depth at least $`L-\lfloor \log_{2} p\rfloor`$ positions remain before the next choice. The cover size is at most $`\lfloor B/(L-\lfloor \log_{2} p\rfloor)\rfloor`$, using $O(pvL)$ evaluations. This also applies when every observation has a certificate on its input fixing at most $B$ bits.

One parity bit can be sensitive to every input coordinate. The affine rank theorem in Section 3 and the sensitivity theorem here therefore cover different encoders.

<a id="supplement-09-section-5"></a>

#### 5. A sharp inversion test

Fix an efficiently evaluable permutation $f$ on $`q`$-bit words. The graph consists of one edge with endpoints A and $B$. Give it $q$ header positions and $q$ payload blocks of $R$ positions each. Write $L=q(1+R)$. Let $t$ be the $`q A`$-bits in the header. Publish $f(t)$. In block $i$ publish the A-bit at every position when $`t_{i}=0`$, and the $`B`$-bit when $`t_{i}=1`$.

The resulting $`L`$-bit word is uniform for uniform keys. Given $f(t)$ and the published payload, exactly $L$ independent bits are free: the $`B`$-header and the unselected payload bits. Thus a single completion works on the entire fiber. Someone who knows $t$ prints it by selecting A in the header and the indicated side in every block.

If a decoder given just the observation prints at most $p$ tables and succeeds on a uniform input key with probability $\varepsilon$, one can invert $f$ on a uniform challenge with probability at least $\varepsilon -p\cdot 2^{-\lceil R/2\rceil}$.

Given the challenge $y$, choose a uniform payload and run the decoder. In each candidate square read a forced side, choosing either if both are forced. A candidate with an impossible square can be dropped. Take the majority side in each payload block to form a suggested preimage $t'$. Forward evaluation tests $f(t')=y$.

Fix $y$, the public payload and the decoder’s random coins. If the suggested word is wrong, on at least $\lceil R/2\rceil$ positions of one block the forced side is free in the actual fiber. All of those distinct independent bits must take the values specified by this table. The bound follows by adding the probabilities over the list. Conversely an inverter gives a common completion whenever it returns a valid preimage.

Taking $R=q$, a polynomial list with inverse-polynomial success implies inversion with noticeable probability. The implication holds for every permutation family. A one-way permutation makes this particular decoding task hard on average. Evaluating the encoder on chosen keys still allows the graph-cover algorithm in Section 4. Knowledge of an original key also reveals its header $t$ directly.

<a id="supplement-09-section-6"></a>

#### 6. A worst-case list can reveal a SAT witness

Use the same single edge, header and payload. For a supplied formula $\phi$ on $q$ variables, publish the $`B`$-header bits. In each payload block publish the side named by $`t_{i}`$ when $\phi (t)=1$, and publish the A side otherwise. The writer evaluates its input’s tag directly in polynomial time. Its output remains uniform on $L$ bits.

For every observation one default table serves all unsatisfying tags. There is also one table per satisfying assignment, selecting that assignment’s side in each block. The header always uses $B$. Hence at most two tables cover each entire fiber whenever $\phi$ has at most one satisfying assignment.

A uniform polynomial-time algorithm that prints a polynomial-sized list covering an entire given fiber whenever two tables suffice would imply $\mathrm{NP}=\mathrm{RP}$. This holds even for this single-edge encoder.

For a uniquely satisfiable $\phi$ run the proposed algorithm on the all-zero observation. Among the keys in that fiber, condition on the unique satisfying tag $t$. The unused payload bits are still independent. Unless one candidate majority-decodes to $t$, their total conditional coverage is at most $p\cdot 2^{-\lceil R/2\rceil}$. Take $R$ at least the formula input length. For a polynomial list and large inputs this is strictly below one, contradicting full coverage. Checking $\phi$ on every proposed tag identifies the witness and gives zero acceptance on unsatisfiable instances.

Randomized isolation maps a satisfiable input to a uniquely satisfiable one with inverse-polynomial probability, while preserving unsatisfiability. Repetition yields the claim, including when the decoder itself outputs a covering list with inverse-polynomial probability. [Valiant and Vazirani, 1986](https://ics.uci.edu/~vazirani/ValVaz.pdf).

On a uniquely satisfiable formula the default table alone works for almost every uniform tag. Full fiber coverage is essential for this SAT argument. Section 5 gives the separate average-case result.

##### 6.1 Finite replay

The archived checker compares optimal lists against exact graph coloring on 358 affine fibers, realizes all 1,024 labeled five-vertex graphs, and checks 10,240 deterministic cover searches. Direct enumeration also checks 1,024 orientation probabilities and all 16 Boolean predicates on two-bit tags.

<a id="supplement-09-section-7"></a>

#### 7. Changing headers in the record reduction

The monograph’s conditional record construction employs a certified $`N`$-bit raw key $f$ of bounded-time hardness rate $\delta$, an exponentially secure demi-bit of seed length $d$, and short witness-indistinguishable proofs. Take these three assumptions, called $H1, H3$ and $H4$ there. The independent hitting-word assumption $H2$ enters at a later step of the original construction.

Fix a NO graph. An auxiliary word $z$ selects a complete scalar record table $`F_{z}`$. Bad syntax, a nonedge or a rejected proof gives zero. For a nonimage $z$, a verified proof guarantees that all endpoints of the encoded edge decrypt to the same bit. At endpoint $j$ the value is a public ciphertext bit plus the binary inner product of $f$ and a public vector $`\ell_{j}`$. The XOR amplifier reads a fixed number $w$ of raw bits, so $`\ell_{j}`$ has at most $w$ nonzero coordinates.

In §2.1 the fixed-coin tester rejects every image and accepts each nonimage $y$ whose complete $`F_{y}`$ has an addresswise program shorter than $\lfloor \delta N/3\rfloor$ at the protected clock. Demi-bit security therefore bounds their number by $`K_{0}=\lfloor 2^{d+1-\alpha d}\rfloor`$. We use this property of the original proof to constrain simulations that can change both headers and proofs. [Hirahara and Ilango, underlying record method](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf).

An interpreter may change headers, select templates after earlier answers and make polynomially many calls. Across all its actual accepted calls, choose one decryption form per call. If those forms together have binary $`\mathrm{rank}\,r`$, at most $wr$ raw key coordinates suffice to reproduce every one of its answers.

Every accepted actual call must use a nonimage template. Choose a basis among its selected forms. Their combined support $U$ has at most $wr$ coordinates, and every selected form vanishes outside $U$. To simulate an accepted query, inspect its public header and choose any endpoint whose form lies entirely on $U$. One exists on the actual path. All such endpoints decrypt to the same bit. Return its ciphertext XOR the parity of the stored raw key bits. Rejected queries need no key bits. Induction on the calls gives the entire adaptive transcript.

The support $U$ may depend on the NO graph, the key and the actual interpreter. It is supplied as charged program data. There is no need to determine the actual adaptive paths in advance or to enumerate every proof address.

<a id="supplement-09-section-8"></a>

#### 8. A rank cost for transferring hardness

Let $a$ be the bit length of the interpreter, including every template name, lookup description and graph parameter it needs. Put $q=\min (N,wr)$. Store $U$ by its rank among the subsets of size at most $q$, and store $f$ on $U$. If the simulation has $t$ wrong source rows, supply their addresses and flip those answers. For addresses of $m$ bits the exact description length is at most

```math
a + \log_{2}(\sum_{j\le q} \binom{N}{j}) + q + tm + O(\log N),
```

with the logarithmic count rounded up.

Subset unranking and raw-bit retrieval use fixed polynomial time. Fix the interpreter time exponent and the needed simulation clock before choosing the multiplier in $`d=C \log_{2} N`$, as permitted in §2.1. Scanning each compact proof and its $w$ coordinates per endpoint preserves this order of parameter choices.

Choose any $0\lt c\lt 1/2$ satisfying $`h_{2}(c)+c\lt \delta /3`$, where $`h_{2}`$ is binary entropy. If $a=o(N), t=o(N/\log N)$ and $r\le cN/w$, this program fits the tester’s cutoff. Hence at most $`K_{0}`$ nonimage words on a NO graph can admit any such simulation. The restriction allows arbitrary changes of header and polynomially many adaptive calls. The archive checks its simulation identity on 16,200 calls, including 4,326 for which a different endpoint supplies the answer.

##### 8.1 What would suffice to remove the hitting word

A deterministic graph-polynomial writer would suffice under $H1, H3$ and $H4$ if it printed an ordinary table $U$ of cost at most $S'$ on YES and, on every NO graph, more than $`K_{0}`$ distinct nonimage slices each admitted an exact circuit using one call to $U$ and $b$ further gates, with $hS'+b\le 2hS$. Here $S$ is the original record budget and $h$ its chosen gap.

Indeed, if $U$ had cost at most $hS'$ on a NO graph, substituting its circuit once would make all those slices cost at most 2hS. The same density tester bounds them by $`K_{0}`$. This contradiction gives the NO direction at cutoff $S'$. For a writer built from nonimage record templates, the preceding theorem shows that covering so many slices requires a simulation that reaches linearly many independent raw decryption forms, or incurs one of the stated description or error costs.

Constructing a writer with those properties remains open. The bound identifies a necessary property of this approach and provides a quantitative test for proposed simulations.
