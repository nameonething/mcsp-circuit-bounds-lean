# What an eighteen-gate seven-data multiplexer would require

Fix one of the eight data of a three-selector multiplexer at either value. Every resulting cofactor needs between 18 and 19 binary De Morgan gates. At size 18, at least two disjoint pairs of direct data readers must have a common immediate successor. The statements below use the established six-free lower bound 16 and seven-free lower bound 18 in § “Reproduction” of the accompanying multiplexer note.

## Forced first and second gates

A multiply read datum can be fixed at the absorbing setting of its last direct reader, removing at least three gates. This would give at most 15 gates for six free data. Hence every free datum has a unique direct reader. These readers are distinct, since fixing either input absorbingly in a common reader of two data would destroy the other datum's influence at its own address. Write the signed AND reader as \(G_i=y_i W_i\), where \(y_i=x_i\oplus d_i\) and \(W_i\) is a signed guard wire. The circuit with \(y_i=0\) must retain 16 gates. Thus \(G_i\) has exactly one successor \(H_i\), which reads \(\neg G_i\). Two different successors would both simplify, and a successor reading \(G_i\) positively would become constant and simplify another gate. No such constant can be the output, since the cofactor is nonconstant. The sole successor cannot be a different direct reader, since datum \(i\) remains essential when every other reader is forced to zero.

If \(H_i=H_j\), their common gate is \(\neg G_i\land\neg G_j\) and its exposed activation is \(G_i\lor G_j\). This pairs \(i,j\), and these pairs are disjoint. For an unpaired datum \(H_i=\neg G_i\land P_i\) with a signed carrier \(P_i\). At baseline \(y_i=0\), this gate passes its signed carrier. A pair accounts for three gates and a singleton for two gates. With \(k\) paired successors, setting every \(y_i=0\) leaves \(4+k\) signed ANDs on the three selectors and the zero wire. This count retains all raw gates, including constant or redundant ones that might still feed a guard in the original circuit. Every prospective baseline output vector \(b\) records the actual fixed value at the omitted address and the absorbing values at the free addresses. A possible free-address mask \(P\) and \(b\) must pass

\[
 L(S,b|_{\bar P}\cup z)+2(7-|S|)
 -\operatorname{dist}(z,b|_{P\setminus S})\ \le\ 18
\]

for every \(S\subsetneq P\) of size at least two and every assignment \(z\) on \(P\setminus S\), by simultaneous deletion. The five-input and six-input leaf tables and the cofactor recurrence produce 1,088 allowed \((b,P)\). Cube automorphisms and global complementation preserve the set.

## Reconstructing the full wiring

Give each raw gate two signed input sockets and give the output a socket. Turning a single free datum on inserts a conditional clamp on one physical raw wire \(v\), at a nonempty subset \(D\) of its outgoing sockets. This remains true if an intermediate singleton carrier was inverted, because we may select either physical clamp value \(t\). Inactive singletons pass their signed carriers, and inactive pairs expose zero. Branches ending in an inactive reader guard cannot affect the baseline output. If the changed datum reached no raw or output socket after these bypasses, it could not affect the selected address. Its baseline guard is some signed selector, constant, or raw gate output. For \(J_D\) the output change when all sockets in \(D\) are inverted, an option \((v,D,t,W)\) must satisfy \(J_D\land(v\oplus t)\land W=1_{\{i\}}\) on the eight selector values. Both members of each paired successor must share \((v,D,t)=(0,D,1)\).

To recover the wiring when more data change, group a chosen option for each address into singletons and exactly \(k\) pairs. Along an original raw input or output socket, tracing inactive carrier copies upstream gives a unique path to its raw wire. Two groups on that path have an ancestor order, and every socket reached through the descendant also passes through its ancestor. Thus for groups rooted on the same raw wire the socket sets are disjoint or one contains the other. Strict inclusion fixes the ancestor order and equal sets may occur in any order. Disjoint sets need no order for purposes of tracing a socket. Route a raw socket through its deepest group, and a group's carrier through the nearest containing predecessor. A primitive pair flag is a root, because its baseline zero comes from its two direct readers. This description also applies when a group fans out to several raw gates.

Now trace each original signed guard back through the same carrier copies. In the restored circuit it can use its baseline raw wire or **any group output on that raw wire**, including a group with a different socket set. Its sign is fixed by the baseline representation. Interior \(G_i\) wires are unavailable, since they have a unique successor inside their group, and a data primary has a unique direct reader. A guard cannot come from its own descendant. There is no time-order restriction inherited from the canonical selector-only circuit. The reconstructed graph is finally checked for acyclicity across both guard and carrier edges.

For a singleton the reconstructed output is \(v\lor(y_iW_i)\) if \(t=1\), and \(v\land\neg(y_iW_i)\) if \(t=0\), with \(v\) now the carrier that can include upstream groups. Replace \(y_iW_i\) by \(y_iW_i\lor y_jW_j\) in a retained pair. Every original circuit is included by tracing its physical wires as above. The program first checks all pairs of changed data, optimistically allowing each of the two affected guards to tap the other affected carrier if the origins agree. This relaxation includes the true choices after other groups become inactive. Once group orders and guard choices are fixed, it again checks the actual two-data restrictions, topologically sorts all surviving groups and raw gates, and evaluates each selector at every one of 256 assignments of the eight \(y\) coordinates. The inactive coordinate duplicates rows. The desired value is \(b(a)\oplus y_a\) on free address \(a\) and \(b(a)\) on the omitted address.

The raw selector enumeration uses the first occurrence to name and choose the phase of new selectors; the 1,088-entry table permits the resulting cube symmetries. It also chooses a lexicographically earliest order of available raw gates under the unsigned fanin key \(16v+u\) for \(u\le v\). If a later gate's fanins were already available earlier, its key cannot precede the chosen earlier one in that order. Both signs, constants, repeated inputs, unused gates, and every root are represented. Normalize the overall output phase by complementing the baseline vector and the signs of all actual data together, a symmetry included in the mask table.

| Paired successors \(k\) | Raw gates | Canonical cores | Constant roots | Other roots | Pair-compatible option lists | Groupings | Complete guard assignments | Full witnesses |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 300,350 | 861,160 | 1,541,640 | 672 | 672 | 2,000 | 0 |
| 1 | 5 | 16,991,332 | 55,866,993 | 97,054,995 | 141 | 141 | 255 | 0 |

## Reproduction and the remaining cases

The directory supplied as BASE must contain mux_deletion.py, mux_census.py, mux_two_eight.tsv and mux_three_nine.tsv. The binary profile table is 65,536 bytes in baseline-major order, SHA-256 d54575a6076fe84ad2e41d451fce4072532e1448bd5b35f1c05d7f5989efb871. Compile MuxSevenFrontier.cs as a single source.

~~~
python mux-seven-18-profiles.py BASE mux-seven-18-targets.bin mux-seven-18-control.bin
csc /nologo /optimize+ MuxSevenFrontier.cs
MuxSevenFrontier.exe 0 7 4 mux-seven-18-targets.bin
MuxSevenFrontier.exe 1 7 4 mux-seven-18-targets.bin
MuxSevenFrontier.exe 0 5 3 mux-seven-18-control.bin
python mux-small-witnesses.py
~~~

The positive control reaches five active addresses, baseline 87, free mask 122, with a chain of three equal-cut clamps and a guard supplied by a different group's output. The last script independently evaluates ordinary signed gate lists. It verifies a tight 13-gate five-free cofactor on 256 rows and a tight 16-gate six-free cofactor with unequal antipodal fixed data on 512 rows.

The exhaustive restoration algorithm also covers \(k=2,3\) by substituting those pair counts in the same command, giving respectively six or seven raw selector gates. The table above reports completed exclusions only. For \(k=2\), removing all three ordinary singletons leaves a twelve-gate four-free cofactor, six raw gates on three selectors and two pair flags. The four-free cofactor can cost as little as ten, so these raw gates may become redundant on restriction. For \(k=3\), removing the one ordinary singleton leaves an optimal sixteen-gate six-free cofactor, seven raw gates on three selectors and three pair flags. In that branch a formally duplicate raw gate can be eliminated in its original causal order and would violate the six-free floor. These are the two remaining structural cases at size 18.
