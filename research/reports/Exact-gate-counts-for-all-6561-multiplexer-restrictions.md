# Exact gate counts for all 6,561 restrictions of the eight-data multiplexer

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/masked-keys/README.md)

## Contents

- [1. The complete spectrum](#section-1)
- [2. Reading an optimal gate list](#section-2)
- [3. How the small cases reach their lower bounds](#section-3)
- [4. Four through eight free data](#section-4)
- [A.1. The eight-data multiplexer with one datum fixed](#section-a-1)
- [A.2. Finding a pair that loses five gates](#section-a-2)
- [A.3. Only two kinds of restoration remain](#section-a-3)
- [A.4. The circuits that can remain](#section-a-4)
- [A.5. Full truth tables rule out restoration](#section-a-5)
- [A.6. Which four-data cofactors cost ten?](#section-a-6)
- [A.7. Which five-data cofactors cost thirteen?](#section-a-7)
- [A.8. The complete five- and six-free spectrum](#section-a-8)

<a id="section-1"></a>

## 1. The complete spectrum

Each of the eight data inputs may stay free, be fixed to zero, or be fixed to one. The three selector inputs remain available. The table gives the exact minimum for every such restriction in circuits with binary AND and OR gates, free negation, free constants, and unrestricted sharing.

### 1.1 Minimum gates and number of labeled restrictions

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

### 1.2 Checking a particular restriction

The companion archive contains 147 representative gate lists and a lookup that returns an optimal circuit for any two address masks. After expanding the symmetries, its independent evaluator checked all 6,561 circuits on all 524,288 relevant input rows. The lower-bound replays are included separately.

<a id="section-2"></a>

## 2. Reading an optimal gate list

Let $F$ mark the free addresses and $B$ the addresses fixed to one. Address zero is the low bit of each mask. All remaining addresses are fixed to zero. A gate list uses signed wires feeding binary AND gates. A complemented wire is free, so a signed AND also implements OR by De Morgan’s law.

### 2.1 The hardest four-free case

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

### 2.2 Reproducing the lookup

From the extracted archive, use the following command for the example above. The output gives the gate count and the ordinary signed-wire record.

```text
python -B lookup/cofactor_lookup.py 23 104
```

Use `--verify` in place of the masks to check all labeled cases. The companion JSON also indexes every minimum by the base-three word of the eight slot states, with address zero as the low trit.

<a id="section-3"></a>

## 3. How the small cases reach their lower bounds

A candidate circuit proves an upper bound when it returns the selected value at every input. A matching lower bound must exclude every smaller circuit, including circuits that reuse intermediate gates. The archive combines direct enumeration on few essential inputs with reductions obtained by fixing a datum.

### 3.1 Zero and one free datum

With all data fixed, the target is an arbitrary function of three selector bits. Eight functions need zero gates, the two constants and six signed selector literals. The census counts only essential variables, renames and complements inputs when enumerating candidates, and tests all corresponding targets. With one free datum the function has at most four essential inputs. The same direct search supplies the lower bounds across all resulting truth tables.

### 3.2 Two free data

The three selectors and the two data inputs give five essential inputs. A direct signed-gate census through eight gates settles the lower bound on each orbit, using size nine as the floor for any target it misses. Ordinary nine-gate constructions attain that floor for the five remaining orbits. The 38 address-symmetry classes together give 1,792 labeled restrictions.

### 3.3 The last three-free cases

A six-input gate census, lower bounds from fixing a datum and explicit constructions settle all but three possible ten-gate orbits. Their representatives have masks (7,120), (22,104), and (22,105). For each, fixing the free datum at address 1 to zero or one gives respective two-free minima of nine and eight.

If a ten-gate circuit read this datum at two or more gates, fixing it at the absorbing value of its last reader would delete at least three gates. Both restricted functions need at least eight. A lone reader must have an absorbing setting of one, a single successor, and exactly two gates must disappear. Its eight-gate cofactor would therefore admit a conditional change at a subset of the uses of one wire.

The independent five-input census examined 486,356,960 final evaluations at eight gates. The 2,590 eligible lists admit no conditional change that toggles precisely the required four rows. Eleven-gate witnesses attain the resulting lower bound. Across all three-free inputs the exact sizes are eight through eleven, with the multiplicities in Section 1.

<a id="section-4"></a>

## 4. Four through eight free data

### 4.1 Four free data

An ordinary circuit for each of 28 symmetry representatives gives the upper bounds. Any four-free circuit with eleven gates or fewer has tight restrictions when a datum is fixed. For seven candidate orbits at size eleven, the search enumerates single readers with zero, one or two pairs of gates sharing a successor. If a reader is irregular or the datum is read several times, its absorbing restriction must leave one of the eight-gate three-free circuits.

Of the 2,024 ordinary circuits reconstructed at that boundary, 990 have a missing address relevant to the two candidates permitting an irregular reader. None can restore the required change. For the last orbit at twelve gates, (23,104), every one-datum restriction needs at least ten gates. Only regular readers remain. The two-pair search checked 313,693 topologies and 709,691,292 flag and output trials, with no match. The archive includes working insertion controls and a complete native replay.

### 4.2 Five, six and seven free data

At five free data, exactly two symmetry orbits attain thirteen gates. An independent search for a multiply read input on a four-free cofactor examined 14,221,152 guarded whole-table simulations and found zero matches. The other five-free choices have fourteen-gate circuits. At six free data all 112 choices attain the common sixteen-gate lower bound.

At seven free data, a hypothetical eighteen-gate circuit must reduce to one of the enumerated four- or five-free configurations. An exhaustive restoration check on 381 candidate gate lists excludes all of them. A Shannon multiplexer tree with one constant datum uses nineteen gates. Appendix A gives the detailed enumeration and its controls.

### 4.3 The unrestricted multiplexer

If a datum has several direct readers, fixing it eliminates at least two gates. If it has just one reader, its absorbing setting eliminates both the reader and a successor. The reader cannot itself be the output because a seven-free restriction still selects other data. A full circuit must therefore have at least $19+2=21$ gates. The balanced tree of seven three-gate switches attains twenty-one.

For $D$ a power of two at least eight, this base case yields $`C(D)\ge 2D+\log_{2} D+2`$. Fixing one half of the data removes at least $D$ gates, and fixing the selector that chooses that half removes one more. Iterating $C(D)\ge C(D/2)+D+1$ proves the formula. [Carmosino, Dang and Jackman, proof of Theorem 12](https://arxiv.org/pdf/2604.23958).

## Appendix A. Proof for one fixed datum

<a id="section-a-1"></a>

### A.1. The eight-data multiplexer with one datum fixed

Three selector bits specify an address from 0 to 7. At seven of those addresses, the circuit must return an independent data bit. At the eighth, it must return a prescribed constant. How much does fixing that one input save?

**Every one of the sixteen restrictions has exact circuit size 19.** Gates are binary AND or OR. Wire negations and constants are free, and a wire may feed any number of gates. The full eight-data multiplexer has exact size 21.

#### A.1.1 The circuit attaining 19

A normal two-way switch uses three gates to choose between $u$ and $v$ under selector $a$. When $u$ is fixed at zero its output is $a \land v$. When $u$ is fixed at one its output is $\neg a \lor v$. Fixing the other input exchanges the selector phases. The bottom switch containing the fixed datum therefore takes one gate, and the other six switches take three each. The construction checks on all 1,024 rows for every fixed address and value.

Flipping address bits can move the fixed datum to any of the eight addresses. Complementing the output and all data exchanges the two fixed values. These changes cost no gates, so all sixteen restrictions have the same minimum size.

#### A.1.2 Why an eighteen-gate circuit would be different

Fixing data to the values that force their first gates to zero saves gates downstream. In an eighteen-gate candidate, every free datum would have just one direct reader and that reader would have just one successor. The first step finds two data whose readers merge and whose joint removal must save five gates. That would leave an optimal thirteen-gate circuit on five free data.

The last step works backwards. Keep the wires of every possible four- and five-data circuit that can remain, then try to reinsert the deleted gates. None of the 309 five-data circuits can regain both missing addresses. A separate check on 72 four-data circuits covers the possibility that the five-data circuit has a less regular wire pattern.

<a id="section-a-2"></a>

### A.2. Finding a pair that loses five gates

Represent gates as ANDs with signed inputs and output. The direct reader of datum $i$ is $`G_{i} = y_{i} \land W_{i}`$, where $`y_{i} = x_{i} \oplus d_{i}`$ and $`d_{i}`$ is the absorbing value. Every six-free cofactor needs 16 gates. Multiple readers, multiple successors of $`G_{i}`$, or a positive reading of $`G_{i}`$ would allow its removal to save at least three. Hence its unique successor reads $`\neg G_{i}`$. Distinct data have distinct direct readers because all are independently selectable.

#### A.2.1 Collect the private reader wires

A group exposes the conjunction $B$ of its members’ negated readers. When $B$ has only one successor and is read positively there, two groups can merge at that gate. If there is just one group, it closes by multiplying the other signed input by $B$. Stop a group when its inhibitor $B$ is used more than once or is read negatively by its unique successor. Its internal wires then have no outside uses.

A closed group can be reassociated into a sequence of singleton operations at the same cost. Each stopped group can use one pair of direct readers followed by singletons. Therefore zero or one stopped groups would give a circuit with at most one common-reader pair. With all data absorbing, those cases have four or five raw selector gates. Exact reconstruction leaves zero witnesses among 300,350 and 16,991,332 normalized cores, respectively.

#### A.2.2 Exclude groups of three or more

At least two groups stop. If each contains three or more data, the sizes must be 3 and 3 with one closed singleton, or 3 and 4. Absorb the optional singleton. Both patterns have six raw gates on the selectors and two activity flags. The 1,088 admissible seven-free baseline and address-mask pairs project to 142 distinct baseline vectors.

Of the 134 vectors in the earlier full-multiplexer proof, none yielded a $`3`$-and-4 circuit. Their 1,200 triple-pair wirings could not restore even one missing datum. The eight additional vectors give 16 preliminary triple-pair splits and zero completed wirings. A stopped group must therefore contain exactly two data. Its activation $`A = G_{i} \lor G_{j}`$ costs three gates, and absorbing it removes at least two more.

<a id="section-a-3"></a>

### A.3. Only two kinds of restoration remain

Five-free cofactors need at least 13 gates. Fixing the two members of the stopped pair in an 18-gate candidate must remove exactly five gates. Three form the activation A. The other two gates connect it to the rest of the circuit. The same accounting applies later to a single reader when one datum and three gates disappear.

| Pattern | Effect when the activation is one |
| --- | --- |
| Two branches | Two gates each read $\neg A$. They clamp two possibly different wires on their respective outgoing sockets. |
| One branch | An AND $K = A \land U$ is followed by a gate reading $\neg K$. This clamps one carrier under the additional signed guard $U$. |

#### A.3.1 Why these cases cover every use of A

If A has more than one successor, it can have only two. If one reads A positively it becomes constant when $A = 0$. Its only possible consumer is the other deleted gate, which must then combine signed versions of A and $A \land U$. The result simplifies to a constant, an existing signed wire, or a single AND of A and $\neg U$. A gate was already redundant. Both successors therefore read $\neg A$ and pass their other inputs at baseline.

If the stopped activation has one successor, that gate reads A positively and becomes zero. It has exactly one successor, which reads its negation. Otherwise an extra gate would disappear or the restricted output would be constant. The second gate passes its signed carrier at baseline.

#### A.3.2 Allow fan-out and nested uses

Mark a socket for each input of a retained gate and for the final output. Bypassing a neutral gate traces its affected sockets back to a physical wire. When one of two clamping gates originally takes the other as its carrier, assign each socket to the last clamp on its path. The resulting sets are disjoint. Both clamps have fixed outputs when $A$ is one and pass their carriers when $A$ is zero, so this assignment preserves the truth table. An earlier gate with no independent socket would itself be redundant.

<a id="section-a-4"></a>

### A.4. The circuits that can remain

Each of the remaining five data still has a unique direct reader. If its original reader disappears, it must pass the data literal because the datum remains selectable. Its former unique successor then reads that literal. In the one-branch case the first exterior gate becomes constant, so only the second could pass a surviving datum. Its successor persists.

In the two-branch case, losing both a reader $G$ and its original successor $H$ would give $G = y \land \neg A$ and $H = \neg G \land \neg A$. Then $H = \neg y \land \neg A$ and the original $G$ could have been removed. This leaves a unique direct reader in every case.

#### A.4.1 Reduce an irregular five-data reader once more

Call a reader regular when it has exactly one successor, which reads its negation. If a reader in the five-free circuit is irregular, absorbing it saves its own gate and at least two exterior gates. The four-free floor is ten, so exactly three disappear. The same two exterior patterns apply. Every ten-gate four-free circuit has regular readers because a three-free cofactor needs at least eight gates.

#### A.4.2 Enumerate all regular possibilities

With $k$ pairs of direct readers sharing a successor, the four-free circuits leave $2+k$ raw selector gates and the five-free circuits leave $3+k$. Each candidate records all connections, including wire identities used by guards. The exact reconstruction checks which output sockets each conditional clamp reaches, enumerates the nesting order of coincident cuts, and checks guard dependencies and acyclicity before evaluating the full truth table.

| Free data | Required size | Zero pairs | One pair | Two pairs | Records |
| --- | --- | --- | --- | --- | --- |
| Four | 10 | 24 | 24 | 24 | 72 |
| Five | 13 | 200 | 77 | 32 | 309 |

The two-pair search can assign the zero-source sockets to the two distinct activity flags before reconstructing the guards. A gate fed an actual literal constant in a minimum circuit would have simplified. All physical zero occurrences in the contracted selector circuit therefore arise from a flag, and the flags partition those sockets. The size counts retain gate identities even when two circuits agree as functions.

<a id="section-a-5"></a>

### A.5. Full truth tables rule out restoration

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

<a id="section-a-6"></a>

### A.6. Which four-data cofactors cost ten?

There are 70 choices of four free addresses and 16 assignments to the other four, giving 1,120 cofactors. The ten-gate catalogue covers **exactly 24 of them**. Coordinate permutations, flips of address bits and simultaneous complementation of all data and the output reduce these to two representatives, each with an orbit of size 12.

| Low selector bits | One free face, high selector 0 | One free face, high selector 1 | Two free parallel edges, high selector 0 | Two free parallel edges, high selector 1 |
| --- | --- | --- | --- | --- |
| $`00_2`$ | $`0 \mapsto x_{0}`$ | $4 \mapsto 0$ | $0 \mapsto 1$ | $`4 \mapsto x_{4}`$ |
| $`01_2`$ | $`1 \mapsto x_{1}`$ | $5 \mapsto 0$ | $1 \mapsto 1$ | $`5 \mapsto x_{5}`$ |
| $`10_2`$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ |
| $`11_2`$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ |

Each entry gives an address and its value. The variable $`x_{i}`$ denotes a free datum. In the first representative all four fixed data are zero. In the second representative addresses 0 and 1 are fixed to one, while 6 and 7 are fixed to zero. Every four-free cofactor outside the two orbits needs at least 11 gates.

#### A.6.1 Run the finite proof

From the multiplexer directory in the companion archive, run `python -B verify_nineteen.py`. The driver compiles the $`C`$# programs using the .NET Framework compiler on Windows or mcs and Mono. It regenerates the two-free leaves and the independent three-free bound, reconstructs all four profile tables and the earlier 1,200 records, then checks each of the 381 new records and all four restoration controls.

The three-free census checks 1,720,320 six-variable target words in 30 classes. Its seven-gate layer visits 15,440 wirings and 2,187,440 final evaluations with no matches. The complete derivation of the six-free minimum floor and the earlier seven-free lower bound is reproduced separately by `python -B verify_exact.py`.

The detailed structural proof is in `mux-seven-19-proof.md`. Its circuit enumeration permits every intermediate signal to feed multiple later gates.

<a id="section-a-7"></a>

### A.7. Which five-data cofactors cost thirteen?

**Exactly 96 of the 448 five-free cofactors have size 13.** Each of the other 352 requires at least 14 gates.

Choose five free addresses, then assign bits to the remaining three. The table gives one representative of each size-13 class under coordinate permutations, address-bit flips and simultaneous complementation of the data and output.

| Free addresses | Fixed to one | Fixed to zero | Class size |
| --- | --- | --- | --- |
| 0, 1, 2, 3, 4 | None | 5, 6, 7 | 48 |
| 0, 2, 3, 4, 5 | 1 | 6, 7 | 48 |

#### A.7.1 Ruling out a datum with two readers

The four-free restoration check in Section A.5 already excludes any irregular datum with a unique reader. To extend the 309-circuit catalogue to every five-free circuit of size 13, consider a datum read more than once. Choose its phase $y$ so that setting $y = 0$ forces its last reader $Z$ to zero. Every reader and a consumer of $Z$ disappear. The four-free floor of ten permits exactly two readers and one consumer $H$. A positive reading would make $H$ constant and force a fourth deletion or a constant output, so $H$ reads $\neg Z$.

If the earlier reader $X$ also uses $y$ positively, $X$ becomes zero. Its successors would have to be among $Z$ and $H$. A direct edge from $X$ to $H$ would make $H$ constant, forcing a fourth deletion. Therefore $X$ could feed only $Z$. With $X = y \land U$, either $Z = y \land X$ or $Z = y \land \neg X$ simplifies in the original circuit and saves a gate.

The only remaining signs give $X = \neg y \land U$ and $Z = y \land V$. Switching $y$ to one first clamps the uses of $X$, then conditionally clamps the uses of $H$ under the updated guard $V$. The cuts can overlap. In that case the second clamp takes priority at a shared socket. Restoring a datum must toggle all 16 rows of one missing address and no other row.

Across all 72 ten-gate four-free circuits, the native checker evaluated 323,208 ordered cut pairs and 14,221,152 guarded truth tables. It found zero missing-address hits. An independent Python implementation agrees and accepts controls with overlapping and disjoint cuts. The 309 regular circuits are therefore exhaustive at size 13. Their two classes each contain 48 distinct functions.

The companion archive includes the proof in `five-free-classification.md` and the two implementations in `verify_double_read.py` and `MuxDoubleReader.cs`.

<a id="section-a-8"></a>

### A.8. The complete five- and six-free spectrum

Fifteen ordinary circuits attain the lower bounds for every symmetry class with five or six free data. For five free data, the preceding classification gives the two classes with minimum 13 and a floor of 14 everywhere else. For six free data, the uniform floor is 16.

| Free data | Exact minimum | Cofactors | Symmetry classes |
| --- | --- | --- | --- |
| Five | 13 gates | 96 | 2 |
| Five | 14 gates | 352 | 7 |
| Six | 16 gates | 112 | 6 |

#### A.8.1 Sharing one selector gate

Let $a, b$ and $c$ be the low, middle and high selector bits. Computing $\neg b \land \neg c$ once and reusing its output gives 14-gate circuits for two five-free representatives. One fixes addresses 5 and 6 to one and address 7 to zero. The other fixes addresses 2, 4 and 7 to zero. Their free-address and fixed-one masks are **(31, 96)** and **(107, 0)**, with 48 and 16 functions in their respective classes.

The same shared conjunction yields a $`16`$-gate circuit when addresses 4 and 7 are both zero. When addresses 0 and 7 are both zero, a circuit of the same size reuses $a \land \neg c$. These are the equal-valued distance-two and antipodal cases. The sixteen-gate minimum holds for every choice of the two fixed addresses and both fixed bits.

#### A.8.2 A sixteen-gate formula with unequal fixed values

Fix address 4 at one and address 7 at zero. When $c = 1$, four gates select the required value for the high addresses.

```math
(\neg a \land (\neg b \lor x_{6})) \lor (\neg b \land x_{5})
```

A nine-gate four-data multiplexer supplies the low addresses. Choosing between the two branch results on $c$ takes three more gates.

The archive contains the fifteen signed gate lists in `small-upper-gates.txt`. Running `verify_small_upper.py` checks all 5,376 input rows and verifies that the fifteen address orbits cover all 448 five-free and 112 six-free functions. An independent evaluator also checks the gate lists and a separate orbit computation reproduces the counts.
