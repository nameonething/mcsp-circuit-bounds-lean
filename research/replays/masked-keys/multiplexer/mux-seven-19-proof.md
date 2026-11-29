# Every seven-free cofactor of the eight-data multiplexer needs 19 gates

Count binary AND and OR gates with free negation, constants, and unrestricted fan-out. Fix any one of the eight data to either bit. Seven ordinary binary selections give the full multiplexer in 21 gates. The low-level selection containing the fixed datum then reduces from three gates to one, giving 19. The earlier bound of 18 for every such cofactor makes it sufficient to exclude a minimum circuit of size 18.

The proof uses three established cofactor bounds. Every three-free cofactor costs at least 8, every four-free cofactor at least 10, and every five-free cofactor at least 13. These follow from the leaf censuses and simultaneous-deletion recurrence. Every six-free cofactor costs at least 16 by the earlier six-free proof.

## Locating an exposed pair

In an eighteen-gate seven-free circuit each datum has one direct reader $`G_i=y_iW_i`$ in signed AND notation, with $`y_i=x_i\oplus d_i`$ and $`d_i`$ its absorbing setting. The readers are distinct. Each $`G_i`$ has a unique immediate successor which reads $`\neg G_i`$. Any extra deletion when one datum is fixed would contradict the sixteen-gate floor. The proof of these facts and the exclusion of zero or one common-reader pairs are given in mux-seven-18-frontier.md.

Initialize a group for each datum, exposing its signed inhibitor $`B_i=\neg G_i`$. When an inhibitor $`B_A=\bigwedge_{i\in A}\neg G_i`$ has exactly one successor and that successor reads $`B_A`$ positively, process the successor in the original topological order. Two such inhibitors entering the same gate merge. If only one enters, the group closes on the other signed input $`V`$ with output $`VB_A`$. Stop an inhibitor that has more than one successor or whose only successor reads it negatively. A proper group cannot end at the full output since outside data remain selectable when the group is clamped. An all-seven group ending at the output exposes an OR of guarded data or its complement. Count it as one stopped group. A group with a unique successor cannot have that successor inside another direct reader, since every member remains selectable when all other readers are clamped.

The interior of each group has no outside use. A closed group can be reassociated into successive singleton operations $`V\gets V\land\neg G_i`$, at the same cost. A stopped group of at least two can be reassociated into a single pair followed by singleton operations on that pair's carrier. Every dependency on another group's output or a guard precedes the receiving group's original final gate. Placing each reassociated group at its original final gate therefore preserves an acyclic order and keeps its output available to every former user. Each newly formed singleton operation is a separate immediate successor of its direct reader. The external carrier of a closed group cannot itself be another direct reader because such a reader would have merged at that gate. Thus the reassociation gives exactly one common-reader pair for each stopped group, including a possible group ending at the output. The zero- and one-pair exclusions force at least two stopped groups. Every singleton had a unique neutral successor, so stopped groups have size at least two.

If no stopped group has size two, the only possibilities are $`3+3`$ with one closed singleton, or $`3+4`$. In the former case remove the singleton absorbingly. The resulting six-free cofactor has 16 gates and its two triples use ten. In the latter case the two groups use twelve gates in the original eighteen. Both cases therefore leave exactly six raw gates on three selectors and two group flags. The formal irredundancy, guard chronology and reinsertion arguments of mux-exact-proof.md apply here. The restricted circuit in the first case meets the six-free floor. In the second the full circuit meets the seven-free floor.

The 1,088 allowed seven-free baseline/mask pairs from the earlier census project to 142 baseline truth vectors. Of these, 134 were tested in the full-multiplexer proof. That search found zero $`3+4`$ circuits and 1,200 $`3+3`$ cofactor wirings, none permitting even one missing-address insertion. The other eight vectors, in least-significant-address order, are $`23,43,77,113,142,178,212,232`$. Passing only these eight through the same six-gate census gives 16 preliminary $`3+3`$ splits, zero exact wirings, and zero $`3+4`$ splits. Consequently every eighteen-gate candidate has a stopped size-two group $`A=G_i\lor G_j`$ whose activation has multiple successors or is read positively by its unique successor.

## The two possible deletion patterns

The following observation applies both to a single activation $`A=G_i`$, costing one gate, and to the size-two activation $`A=G_i\lor G_j`$, costing three gates. Assume $`A=0`$ at the absorbing settings, $`A`$ has multiple successors or its only successor reads it positively, and exactly two additional gates beyond the activation's interior may disappear when it is fixed. The cofactor stays nonconstant.

* If there are multiple successors, there are exactly two. Both read $`\neg A`$. To prove this, suppose one is $`K=A\land U`$. It becomes constant, so all its successors must already be among the two deleted gates. It is not the circuit output and must feed the other gate. That gate then has a signed $`A`$ and a signed $`K`$ as its inputs. The four possibilities for its unsigned AND value are $`K`$, zero, $`\neg A`$, or $`A\land\neg U`$. All permit removing a gate from the original circuit. Thus both successors have the form $`\neg A\land V_j`$. They each pass their signed carrier at baseline and clamp it when $`A=1`$.
* If there is one successor, it is $`K=A\land U`$. It becomes zero. Its only successor must be $`L=\neg K\land V`$. Additional successors or a positive occurrence of $`K`$ would consume another gate, since the result after restriction is nonconstant. Thus one carrier is clamped under $`A\land U`$.

Remove the two exterior gates and the activation's interior. Every original new guard $`W_i`$ and, in the second case, the common guard $`U`$, is a signed wire of the remaining cofactor. A guard is upstream of its affected sockets and cannot receive a change through those sockets. Existing data primaries and constants are explicitly admitted as possible wires.

In the second case take a nonempty subset of the outgoing sockets of a physical cofactor wire $`v`$ and choose the bit to which it is clamped. Tracing through the bypass at $`L`$ gives this subset and bit, including physical phase. In the first case there are two such cuts. When one of the two exterior gates directly uses the other as its carrier, they bypass to the same physical wire. Assign each final raw or output socket to the last removed clamp on its path. The two subsets are then disjoint. They give exactly the original outputs when $`A=0`$ and when $`A=1`$, because each clamp has a fixed physical output when activated. If the earlier gate had no independent socket, it fed only the other exterior gate. With both reading $`\neg A`$, their composition with either carrier phase reduces to a single gate. Minimality rules this out. Indirect connections through retained raw gates are preserved by ordinary evaluation with both cuts applied.

## The intermediate five-free circuit

Clamping the stopped pair removes its three interior gates and at least two exterior gates. The thirteen-gate five-free lower bound forces equality. Every remaining datum still has exactly one direct reader. If its original $`G_l`$ survives, its sole original direct input remains. If it disappears, it must bypass to the corresponding data literal, since the datum stays selectable and any other simplified value would erase it. Its only previous successor $`H_l`$ then supplies its unique new direct reader, unless $`H_l`$ was the other exterior deletion. In the serial pattern a first exterior gate $`K=A\land U`$ cannot be $`G_l`$, because it becomes constant. If $`G_l`$ is the second gate, $`H_l`$ survives. In the parallel pattern losing both $`G_l`$ and $`H_l`$ would require $`G_l=y_l\land\neg A`$ and $`H_l=\neg G_l\land\neg A`$. Then $`H_l=\neg y_l\land\neg A`$, so $`G_l`$ could have been deleted in the original circuit. This proves uniqueness for all five data.

Call a unique direct reader regular when its only immediate successor reads it negatively. If any of the five readers is irregular, absorbing that datum removes its reader and at least two exterior gates. The four-free lower bound of ten again forces equality. The same two deletion patterns therefore apply with a one-datum activation. Every ten-gate four-free circuit has regular readers because a multiply read datum or an irregular unique reader would admit a restriction saving three gates, leaving a three-free function with at most seven.

It remains to check two finite possibilities. An irregular reader in the five-free cofactor must arise by adding one datum and three gates to a regular ten-gate four-free circuit. If all five readers are regular, the stopped pair must arise by adding two data and five gates to a regular thirteen-gate five-free circuit.

## The finite checks

With $`n`$ regular free readers and $`k`$ disjoint common-reader pairs, closed singletons cost two gates and retained pairs cost three. The selector-only raw cores have $`2+k`$ gates at size 10 with four data, or $`3+k`$ gates at size 13 with five data. The full reconstruction from mux-seven-18-frontier.md enumerates every joint guard and carrier placement, checks acyclicity, and evaluates all input rows. Here it exports every successful ordinary signed gate list. The profile recurrence yields 628 baseline/mask pairs for four data and 1,808 for five.

| Free data | Zero pairs | One pair | Two pairs | Total cofactor records |
|---:|---:|---:|---:|---:|
| 4 | 24 | 24 | 24 | 72 |
| 5 | 200 | 77 | 32 | 309 |

The four-data catalogue covers all ten-gate circuits up to the recorded normalizations. Evaluate each record with its free data set to zero to recover the fixed-one mask, then take the orbit of its free-address and fixed-one masks under all six coordinate permutations, eight coordinate flips, and global complementation. The two orbit representatives are $`(15,0)`$ and $`(60,3)`$, both of size twelve. The first has a free face, with all other addresses zero. The second has free addresses 2, 3, 4 and 5, fixes 0 and 1 to one, and fixes 6 and 7 to zero. Every member of either orbit has size ten by a recorded witness and symmetry. Exactly 24 of the $`\binom84 2^4=1120`$ four-free functions therefore cost ten. The other 1,096 require at least eleven.

For the faster two-pair enumeration, a literal constant cannot originally feed a raw gate or be the carrier of a singleton closing gate in a minimum circuit. Either use would remove a gate. Hence every occurrence of physical zero after bypassing all readers is reached from one of the two primitive pair flags. Their nonempty socket cuts are disjoint and partition those zero sockets. Each cut includes a socket reaching the raw output, by the one-datum change condition. The optimized program enumerates both parts of every such partition and marks two disjoint member addresses for each before running the full reconstruction. It reproduces the general enumeration's 24 four-free two-pair records byte-for-byte. The unoptimized general program also accepts $`k=2`$.

For each cofactor record, let $`\Delta`$ be the output change when the selected cut or cuts are unconditionally clamped to their specified bits. For a single exterior clamp, its common guard restricts this to $`\Delta\land U`$. For each prospective new data member, intersect with its signed guard $`W_i`$. The intersection must equal the entire slab at address $`i`$, over every assignment of all cofactor data. Candidate guards may be any cofactor wire independent of the altered sockets in the physical graph. Distinct required addresses must be obtained with the same clamps and common guard. This covers the actual activation because its member guards enter through an OR, and the indicator slabs are disjoint.

| Starting cofactor | Required new addresses | Serial tests | Parallel tests | Restorations |
|---|---:|---:|---:|---:|
| 72 four-free circuits | 1 | 6,288 | 13,854 | 0 |
| 309 five-free circuits | 2 | 35,362 | 67,436 | 0 |

The tests count interventions surviving the elementary condition that every row of each required address slab changes when the clamp is applied. The serial count includes each eligible signed common guard. The C# search and an independent Python integer truth-table implementation agree exactly. A separate Python evaluator checked all 381 ordinary circuits on 88,320 rows. Both serial and parallel insertion return positive answers on the supplied controls. The first zero result excludes an irregular remaining reader. The second excludes a stopped pair when all remaining readers are regular. This contradicts the necessary stopped pair and proves the exact size 19.

## Replay

Run <code>python -B verify_nineteen.py</code> from the source directory for an end-to-end rebuild with the .NET Framework C# compiler on Windows or mcs with Mono. The driver generates the two-free leaf costs through eight gates and verifies the uniform three-free floor through seven gates. The latter search covers 1,720,320 six-variable targets and has zero matches among 2,187,440 final evaluations on its seven-gate layer. These freshly generated leaf bounds give the same four-, five-, seven- and eight-data profiles as the archived tables, with digest checks in the driver. It replays the first pair-count exclusions, the old and new two-flag cases, the ordinary circuits, the restoration checks, both four-free cube orbits, and the 19-gate upper bound for all sixteen restrictions.

Use the directory containing mux_deletion.py, mux_census.py, mux_two_eight.tsv and mux_three_nine.tsv as BASE. Generate the existing full and seven-free profiles first. The eight extra baselines can be checked with the existing MuxFinalGroups program. Compile MuxReaderCatalog.cs, MuxTwoPairCatalog.cs and MuxBadRestore.cs separately with the C# compiler and optimization enabled.

~~~
python mux-final-profiles.py BASE full.bin
python mux-seven-18-profiles.py BASE seven.bin
python mux-seven-19-profiles.py BASE . seven.bin full.bin
MuxFinalGroups.exe mux-seven-18-extra.bin extra-records.bin
MuxReaderCatalog.exe 0 4 2 mux-4-reader-allowed.bin four0.txt
MuxReaderCatalog.exe 1 4 2 mux-4-reader-allowed.bin four1.txt
MuxTwoPairCatalog.exe 2 4 2 mux-4-reader-allowed.bin four2.txt
MuxReaderCatalog.exe 0 5 3 mux-5-reader-allowed.bin five0.txt
MuxReaderCatalog.exe 1 5 3 mux-5-reader-allowed.bin five1.txt
MuxTwoPairCatalog.exe 2 5 3 mux-5-reader-allowed.bin five2.txt
python mux-check-reader-records.py four0.txt four1.txt four2.txt five0.txt five1.txt five2.txt
MuxBadRestore.exe 1 both four0.txt four1.txt four2.txt
MuxBadRestore.exe 2 both five0.txt five1.txt five2.txt
python mux-check-bad-restore.py 1 four0.txt four1.txt four2.txt
python mux-check-bad-restore.py 2 five0.txt five1.txt five2.txt
python mux-check-reader-records.py controls .
MuxBadRestore.exe 1 serial mux-4-restore-control.txt
MuxBadRestore.exe 1 parallel mux-4-restore-control.txt
MuxBadRestore.exe 2 serial mux-5-restore-control.txt
MuxBadRestore.exe 2 parallel mux-5-restore-control.txt
~~~

Each catalogue line contains the free-address bit mask, the signed output wire, and one integer per gate. For signed operands $`u\le v`$, that integer is $`128u+v`$. Physical wires are zero, the three low-to-high selectors, the eight data at addresses zero through seven, and consecutive gate outputs. A signed operand $`2w+p`$ reads physical wire $`w`$ with complement bit $`p`$.
