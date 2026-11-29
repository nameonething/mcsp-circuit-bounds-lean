# Six free multiplexer data require sixteen gates

Fix any two data of the eight-data multiplexer, at arbitrary distinct addresses and to arbitrary bits. Every resulting six-data function requires at least sixteen binary De Morgan gates. Fixing adjacent addresses to the same bit gives an example attaining sixteen.

The five-free cofactors require at least 13 gates by the five-input leaf census and simultaneous-deletion recurrence. In a putative 15-gate six-free circuit, each free datum has one direct reader. Otherwise fixing a multiply read datum absorbingly at its last direct reader removes at least three gates and leaves a five-free circuit with at most twelve. The six reader gates \(G_i\) are distinct, and fixing a datum absorbingly removes exactly two gates. Each \(G_i\) therefore has one successor, which reads \(\neg G_i\) in the signed-AND normalization. An absorbing sign at the successor would propagate a third deletion. Each datum remains selectable when the other readers are clamped, so its path to the output can avoid the other five readers.

Let \(P\) be the six free addresses. For a prospective baseline truth vector \(b\), the two fixed values are \(b\) outside \(P\) and the six absorbing values are \(b\) on \(P\). Apply the simultaneous-deletion bound to every subset \(S\subset P\) with two to five free data and every choice \(z\) of the just-fixed data. A necessary condition is

\[
 L\bigl(S,b|_{\bar P}\cup z\bigr)+2(6-|S|)-\operatorname{dist}(z,b|_{P\setminus S})\le15.
\]

Exactly 400 pairs \((b,P)\) satisfy these tests across all six-free cofactors. This collection is invariant under signed selector permutations and global output complementation.

Group two data together when their reader gates have the same immediate successor. A pair exposes the activation flag \(G_i\lor G_j\). Every unpaired datum has a private successor which is a conditional clamp on its other carrier input. With \(k\) pairs, these gates leave a signed selector core of \(3+k\) gates after taking the baseline. The possibilities are \(k=0,1,2,3\).

For \(k\le2\), use the single-insertion and two-insertion tests derived in `mux-twenty-proof.md`. Seven-to-six changes are the six selected addresses, their allowed baseline, and the pairing constraint. The six single-data options must pass the tests for all fifteen pairs of toggled data. A member of a retained pair clamps the physical zero wire to one. Two members of that pair must have the same target socket set. The enumerator therefore requires a matching of size \(k\) in the options that have been chosen. It allows the matching for distinct pairs to reuse a socket set, a relaxation that suffices for this search. The search found no feasible options.

`MuxSixFloor.cs` canonicalizes a selector-only signed AND graph by naming selector primaries in order of first occurrence and normalizing their first edge signs. The constant-zero source is distinguished. Equal operands, constants, inessential gates and arbitrary output roots are explicitly allowed. For a sorted unsigned fanin pair \((u,v)\) with \(u\le v\), the gate key is \(16v+u\). When a later pair was already available at some earlier gate position, its key must be at least that earlier key in a lexicographically first ordering. The name and sign normalization changes only coordinates of the selector cube, under which the 400-entry list is closed. The guard may use **any** baseline wire. This matters because reordering the core can change the relative position of a guard and a receiving gate once inactive data operations have been contracted. Physical two-datum restrictions are acyclic and are included in the pair test.

With three pairs, six raw ANDs remain on three selectors and three activation flags. All guards are signed selectors, constants, raw outputs, or earlier flags. For each raw circuit and selector address, flip one flag from its baseline. Intersect its resulting change mask with a possible guard's baseline truth vector. A guard can represent a datum exactly when this intersection equals its required singleton. In an ordering of the flags, a guard must be syntactically independent of its own and later flags. Enumerate all three disjoint address pairs from the resulting options and require their union with the baseline to belong to the 400-entry list. Check all two-data changes. Any assignment surviving those must also pass the complete six-data table. Substituting the six reader gates and three pair joins then gives an ordinary circuit. `MuxSixThreePairs.cs` implements these tests. Its two omitted addresses may occur anywhere after the primary input normalization. Formal-network duplicate elimination, internal gate ordering, and padding are justified as for the five- and six-gate raw networks in `mux-seven-free-proof.md`.

| Retained pairs | Canonical signed selector cores or raw topologies | Further trials | Survivors |
|---|---:|---|---:|
| 0 | 6,480 selector cores | 15,947 constant and 29,413 nonconstant output trials | 0 |
| 1 | 300,350 selector cores | 861,160 constant and 1,541,640 nonconstant output trials | 0 |
| 2 | 16,991,332 selector cores | 55,866,993 constant and 97,054,995 nonconstant output trials | 0 |
| 3 | 410,142 raw topologies | 16,008,455 signed raw networks, 710,468,416 root and flag trials, and 4,354,832 singleton-compatible splits | 0 |

Generate the table with `python mux-six-profiles.py BASEDIR mux-six-allowed.bin`, where `BASEDIR` contains `mux_deletion.py`, `mux_census.py`, and `mux_two_eight.tsv`. Compile both C# sources separately with `csc /nologo /optimize+`. Run `MuxSixFloor.exe K mux-six-allowed.bin` for \(K=0,1,2\), followed by `MuxSixThreePairs.exe mux-six-allowed.bin`. Both `MuxSixFloor.exe 2 mux-six-allowed.bin known16` and `MuxSixThreePairs.exe mux-six-allowed.bin known16` accept a shell with the two remaining high-address data fixed to zero.

For the sixteen-gate control, let \(a,b,c\) be the selectors from least to most significant. Compute three two-way selections on \(a\) from data pairs at addresses \(0,1\), \(2,3\), and \(4,5\), using nine gates. Select the first or second pair result on \(b\) using three gates. Gate the third pair result with \(\neg b\), using one gate. A final three-gate selection on \(c\) gives the required function, with addresses six and seven fixed at zero.

In a full 20-gate circuit, fixing two data of a pair absorbingly removes the two readers and their common AND. A six-free cofactor needs at least sixteen gates, so the pair inhibitor must have one successor and be read with its neutral sign there. It can therefore be closed or joined to another active group by the same argument used for groups of size two in `mux-twenty-proof.md`.
