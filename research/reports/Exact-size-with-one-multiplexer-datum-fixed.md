# The eight-data multiplexer with one datum fixed

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/masked-keys/README.md)

## Contents

- [1. The model and the nineteen-gate theorem](#section-1)
- [2. Finding a pair that loses five gates](#section-2)
- [3. Only two kinds of restoration remain](#section-3)
- [4. The circuits that can remain](#section-4)
- [5. Full truth tables rule out restoration](#section-5)
- [6. Which four-data cofactors cost ten?](#section-6)
- [7. Which five-data cofactors cost thirteen?](#section-7)
- [8. The complete five- and six-free spectrum](#section-8)

<a id="section-1"></a>

## 1. The model and the nineteen-gate theorem

Three selector bits specify an address from 0 to 7. At seven of those addresses, the circuit must return an independent data bit. At the eighth, it must return a prescribed constant. How much does fixing that one input save?

**Every one of the sixteen restrictions has exact circuit size 19.** Gates are binary AND or OR. Wire negations and constants are free, and a wire may feed any number of gates. The full eight-data multiplexer has exact size 21.

### 1.1 The circuit attaining 19

A normal two-way switch uses three gates to choose between $u$ and $v$ under selector $a$. When $u$ is fixed at zero its output is $a \land v$. When $u$ is fixed at one its output is $\neg a \lor v$. Fixing the other input exchanges the selector phases. The bottom switch containing the fixed datum therefore takes one gate, and the other six switches take three each. The construction checks on all 1,024 rows for every fixed address and value.

Flipping address bits can move the fixed datum to any of the eight addresses. Complementing the output and all data exchanges the two fixed values. These changes cost no gates, so all sixteen restrictions have the same minimum size.

### 1.2 Why an eighteen-gate circuit would be different

Fixing data to the values that force their first gates to zero saves gates downstream. In an eighteen-gate candidate, every free datum would have just one direct reader and that reader would have just one successor. The first step finds two data whose readers merge and whose joint removal must save five gates. That would leave an optimal thirteen-gate circuit on five free data.

The last step works backwards. Keep the wires of every possible four- and five-data circuit that can remain, then try to reinsert the deleted gates. None of the 309 five-data circuits can regain both missing addresses. A separate check on 72 four-data circuits covers the possibility that the five-data circuit has a less regular wire pattern.

<a id="section-2"></a>

## 2. Finding a pair that loses five gates

Represent gates as ANDs with signed inputs and output. The direct reader of datum $i$ is $`G_{i} = y_{i} \land W_{i}`$, where $`y_{i} = x_{i} \oplus d_{i}`$ and $`d_{i}`$ is the absorbing value. Every six-free cofactor needs 16 gates. Multiple readers, multiple successors of $`G_{i}`$, or a positive reading of $`G_{i}`$ would allow its removal to save at least three. Hence its unique successor reads $`\neg G_{i}`$. Distinct data have distinct direct readers because all are independently selectable.

### 2.1 Collect the private reader wires

A group exposes the conjunction $B$ of its members’ negated readers. When $B$ has only one successor and is read positively there, two groups can merge at that gate. If there is just one group, it closes by multiplying the other signed input by $B$. Stop a group when its inhibitor $B$ is used more than once or is read negatively by its unique successor. Its internal wires then have no outside uses.

A closed group can be reassociated into a sequence of singleton operations at the same cost. Each stopped group can use one pair of direct readers followed by singletons. Therefore zero or one stopped groups would give a circuit with at most one common-reader pair. With all data absorbing, those cases have four or five raw selector gates. Exact reconstruction leaves zero witnesses among 300,350 and 16,991,332 normalized cores, respectively.

### 2.2 Exclude groups of three or more

At least two groups stop. If each contains three or more data, the sizes must be 3 and 3 with one closed singleton, or 3 and 4. Absorb the optional singleton. Both patterns have six raw gates on the selectors and two activity flags. The 1,088 admissible seven-free baseline and address-mask pairs project to 142 distinct baseline vectors.

Of the 134 vectors in the earlier full-multiplexer proof, none yielded a $`3`$-and-4 circuit. Their 1,200 triple-pair wirings could not restore even one missing datum. The eight additional vectors give 16 preliminary triple-pair splits and zero completed wirings. A stopped group must therefore contain exactly two data. Its activation $`A = G_{i} \lor G_{j}`$ costs three gates, and absorbing it removes at least two more.

<a id="section-3"></a>

## 3. Only two kinds of restoration remain

Five-free cofactors need at least 13 gates. Fixing the two members of the stopped pair in an 18-gate candidate must remove exactly five gates. Three form the activation A. The other two gates connect it to the rest of the circuit. The same accounting applies later to a single reader when one datum and three gates disappear.

| Pattern | Effect when the activation is one |
| --- | --- |
| Two branches | Two gates each read $\neg A$. They clamp two possibly different wires on their respective outgoing sockets. |
| One branch | An AND $K = A \land U$ is followed by a gate reading $\neg K$. This clamps one carrier under the additional signed guard $U$. |

### 3.1 Why these cases cover every use of A

If A has more than one successor, it can have only two. If one reads A positively it becomes constant when $A = 0$. Its only possible consumer is the other deleted gate, which must then combine signed versions of A and $A \land U$. The result simplifies to a constant, an existing signed wire, or a single AND of A and $\neg U$. A gate was already redundant. Both successors therefore read $\neg A$ and pass their other inputs at baseline.

If the stopped activation has one successor, that gate reads A positively and becomes zero. It has exactly one successor, which reads its negation. Otherwise an extra gate would disappear or the restricted output would be constant. The second gate passes its signed carrier at baseline.

### 3.2 Allow fan-out and nested uses

Mark a socket for each input of a retained gate and for the final output. Bypassing a neutral gate traces its affected sockets back to a physical wire. When one of two clamping gates originally takes the other as its carrier, assign each socket to the last clamp on its path. The resulting sets are disjoint. Both clamps have fixed outputs when $A$ is one and pass their carriers when $A$ is zero, so this assignment preserves the truth table. An earlier gate with no independent socket would itself be redundant.

<a id="section-4"></a>

## 4. The circuits that can remain

Each of the remaining five data still has a unique direct reader. If its original reader disappears, it must pass the data literal because the datum remains selectable. Its former unique successor then reads that literal. In the one-branch case the first exterior gate becomes constant, so only the second could pass a surviving datum. Its successor persists.

In the two-branch case, losing both a reader $G$ and its original successor $H$ would give $G = y \land \neg A$ and $H = \neg G \land \neg A$. Then $H = \neg y \land \neg A$ and the original $G$ could have been removed. This leaves a unique direct reader in every case.

### 4.1 Reduce an irregular five-data reader once more

Call a reader regular when it has exactly one successor, which reads its negation. If a reader in the five-free circuit is irregular, absorbing it saves its own gate and at least two exterior gates. The four-free floor is ten, so exactly three disappear. The same two exterior patterns apply. Every ten-gate four-free circuit has regular readers because a three-free cofactor needs at least eight gates.

### 4.2 Enumerate all regular possibilities

With $k$ pairs of direct readers sharing a successor, the four-free circuits leave $2+k$ raw selector gates and the five-free circuits leave $3+k$. Each candidate records all connections, including wire identities used by guards. The exact reconstruction checks which output sockets each conditional clamp reaches, enumerates the nesting order of coincident cuts, and checks guard dependencies and acyclicity before evaluating the full truth table.

| Free data | Required size | Zero pairs | One pair | Two pairs | Records |
| --- | --- | --- | --- | --- | --- |
| Four | 10 | 24 | 24 | 24 | 72 |
| Five | 13 | 200 | 77 | 32 | 309 |

The two-pair search can assign the zero-source sockets to the two distinct activity flags before reconstructing the guards. A gate fed an actual literal constant in a minimum circuit would have simplified. All physical zero occurrences in the contracted selector circuit therefore arise from a flag, and the flags partition those sockets. The size counts retain gate identities even when two circuits agree as functions.

<a id="section-5"></a>

## 5. Full truth tables rule out restoration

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

<a id="section-6"></a>

## 6. Which four-data cofactors cost ten?

There are 70 choices of four free addresses and 16 assignments to the other four, giving 1,120 cofactors. The ten-gate catalogue covers **exactly 24 of them**. Coordinate permutations, flips of address bits and simultaneous complementation of all data and the output reduce these to two representatives, each with an orbit of size 12.

| Low selector bits | One free face, high selector 0 | One free face, high selector 1 | Two free parallel edges, high selector 0 | Two free parallel edges, high selector 1 |
| --- | --- | --- | --- | --- |
| $`00_2`$ | $`0 \mapsto x_{0}`$ | $4 \mapsto 0$ | $0 \mapsto 1$ | $`4 \mapsto x_{4}`$ |
| $`01_2`$ | $`1 \mapsto x_{1}`$ | $5 \mapsto 0$ | $1 \mapsto 1$ | $`5 \mapsto x_{5}`$ |
| $`10_2`$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ | $`2 \mapsto x_{2}`$ | $6 \mapsto 0$ |
| $`11_2`$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ | $`3 \mapsto x_{3}`$ | $7 \mapsto 0$ |

Each entry gives an address and its value. The variable $`x_{i}`$ denotes a free datum. In the first representative all four fixed data are zero. In the second representative addresses 0 and 1 are fixed to one, while 6 and 7 are fixed to zero. Every four-free cofactor outside the two orbits needs at least 11 gates.

### 6.1 Run the finite proof

From the multiplexer directory in the companion archive, run `python -B verify_nineteen.py`. The driver compiles the $`C`$# programs using the .NET Framework compiler on Windows or mcs and Mono. It regenerates the two-free leaves and the independent three-free bound, reconstructs all four profile tables and the earlier 1,200 records, then checks each of the 381 new records and all four restoration controls.

The three-free census checks 1,720,320 six-variable target words in 30 classes. Its seven-gate layer visits 15,440 wirings and 2,187,440 final evaluations with no matches. The complete derivation of the six-free minimum floor and the earlier seven-free lower bound is reproduced separately by `python -B verify_exact.py`.

The detailed structural proof is in `mux-seven-19-proof.md`. Its circuit enumeration permits every intermediate signal to feed multiple later gates.

<a id="section-7"></a>

## 7. Which five-data cofactors cost thirteen?

**Exactly 96 of the 448 five-free cofactors have size 13.** Each of the other 352 requires at least 14 gates.

Choose five free addresses, then assign bits to the remaining three. The table gives one representative of each size-13 class under coordinate permutations, address-bit flips and simultaneous complementation of the data and output.

| Free addresses | Fixed to one | Fixed to zero | Class size |
| --- | --- | --- | --- |
| 0, 1, 2, 3, 4 | None | 5, 6, 7 | 48 |
| 0, 2, 3, 4, 5 | 1 | 6, 7 | 48 |

### 7.1 Ruling out a datum with two readers

The four-free restoration check in Section 5 already excludes any irregular datum with a unique reader. To extend the 309-circuit catalogue to every five-free circuit of size 13, consider a datum read more than once. Choose its phase $y$ so that setting $y = 0$ forces its last reader $Z$ to zero. Every reader and a consumer of $Z$ disappear. The four-free floor of ten permits exactly two readers and one consumer $H$. A positive reading would make $H$ constant and force a fourth deletion or a constant output, so $H$ reads $\neg Z$.

If the earlier reader $X$ also uses $y$ positively, $X$ becomes zero. Its successors would have to be among $Z$ and $H$. A direct edge from $X$ to $H$ would make $H$ constant, forcing a fourth deletion. Therefore $X$ could feed only $Z$. With $X = y \land U$, either $Z = y \land X$ or $Z = y \land \neg X$ simplifies in the original circuit and saves a gate.

The only remaining signs give $X = \neg y \land U$ and $Z = y \land V$. Switching $y$ to one first clamps the uses of $X$, then conditionally clamps the uses of $H$ under the updated guard $V$. The cuts can overlap. In that case the second clamp takes priority at a shared socket. Restoring a datum must toggle all 16 rows of one missing address and no other row.

Across all 72 ten-gate four-free circuits, the native checker evaluated 323,208 ordered cut pairs and 14,221,152 guarded truth tables. It found zero missing-address hits. An independent Python implementation agrees and accepts controls with overlapping and disjoint cuts. The 309 regular circuits are therefore exhaustive at size 13. Their two classes each contain 48 distinct functions.

The companion archive includes the proof in `five-free-classification.md` and the two implementations in `verify_double_read.py` and `MuxDoubleReader.cs`.

<a id="section-8"></a>

## 8. The complete five- and six-free spectrum

Fifteen ordinary circuits attain the lower bounds for every symmetry class with five or six free data. For five free data, the preceding classification gives the two classes with minimum 13 and a floor of 14 everywhere else. For six free data, the uniform floor is 16.

| Free data | Exact minimum | Cofactors | Symmetry classes |
| --- | --- | --- | --- |
| Five | 13 gates | 96 | 2 |
| Five | 14 gates | 352 | 7 |
| Six | 16 gates | 112 | 6 |

### 8.1 Sharing one selector gate

Let $a, b$ and $c$ be the low, middle and high selector bits. Computing $\neg b \land \neg c$ once and reusing its output gives 14-gate circuits for two five-free representatives. One fixes addresses 5 and 6 to one and address 7 to zero. The other fixes addresses 2, 4 and 7 to zero. Their free-address and fixed-one masks are **(31, 96)** and **(107, 0)**, with 48 and 16 functions in their respective classes.

The same shared conjunction yields a $`16`$-gate circuit when addresses 4 and 7 are both zero. When addresses 0 and 7 are both zero, a circuit of the same size reuses $a \land \neg c$. These are the equal-valued distance-two and antipodal cases. The sixteen-gate minimum holds for every choice of the two fixed addresses and both fixed bits.

### 8.2 A sixteen-gate formula with unequal fixed values

Fix address 4 at one and address 7 at zero. When $c = 1$, four gates select the required value for the high addresses.

```math
(\neg a \land (\neg b \lor x_{6})) \lor (\neg b \land x_{5})
```

A nine-gate four-data multiplexer supplies the low addresses. Choosing between the two branch results on $c$ takes three more gates.

The archive contains the fifteen signed gate lists in `small-upper-gates.txt`. Running `verify_small_upper.py` checks all 5,376 input rows and verifies that the fifteen address orbits cover all 448 five-free and 112 six-free functions. An independent evaluator also checks the gate lists and a separate orbit computation reproduces the counts.
