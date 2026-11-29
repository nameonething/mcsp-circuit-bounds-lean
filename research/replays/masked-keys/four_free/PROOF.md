# Exact gate counts with four multiplexer data free

Let $`s\in\{0,1\}^3`$ address eight data slots. The free set $`F`$ has four addresses, each containing a different input bit. The other slots have fixed values, with $`B`$ the subset fixed to one. The output is the value at address $`s`$. Count binary AND gates with signed incoming wires and a signed output. Constants, negation and wire forks are free. This is the binary De Morgan circuit model with unrestricted fan-out.

**Theorem.** Among the $`\binom84 2^4=1120`$ functions, exactly 24 require 10 gates, 664 require 11, 416 require 12, and 16 require 13. The last class consists of copies of the following function. Make the three neighbors of vertex $`000`$ and that vertex itself free. Fix the three vertices at distance two to one and $`111`$ to zero. Permuting or complementing selector coordinates, and simultaneously complementing all data and the output, generates the 16 labeled functions.

Encode $`F`$ and $`B`$ by their eight-bit masks, with the least significant bit at address zero. For each symmetry orbit choose its lexicographically smallest $`(F,B)`$. Coordinate permutations and complements form the 48 isometries of the three-cube. Simultaneous output and data complementation supplies a second action. A data-variable name follows its free address.

| Gates | Orbits | Labeled functions | Representatives $`(F,B)`$ |
|---:|---:|---:|---|
| 10 | 2 | 24 | (15,0), (60,3) |
| 11 | 15 | 664 | (15,48), (23,0), (23,8), (27,0), (27,4), (27,36), (27,68), (30,1), (30,32), (30,33), (60,0), (60,1), (60,65), (60,66), (105,6) |
| 12 | 10 | 416 | (15,16), (15,96), (23,40), (27,64), (27,96), (30,0), (30,96), (30,97), (105,0), (105,2) |
| 13 | 1 | 16 | (23,104) |

The 28 ordinary gate lists in witnesses.txt prove all the upper bounds. The scalar evaluator checks each on all $`8\cdot16=128`$ inputs, independently constructs each full orbit and checks that the orbits are disjoint and cover all 1,120 functions. The following lower bound uses only circuits on three or four free data.

## Three-data leaves and deletion

For three free data, enumerate all signed fan-in-two circuits of sizes five through nine. All six primaries are essential. For any selector coordinate, moving from a free address to the neighbor on that coordinate changes which free datum or fixed value is selected. A circuit with six essential primaries needs at least five gates. A minimum circuit has every gate in its output cone, has two distinct unsigned inputs at each gate, and has no constant gate or duplicate or complementary intermediate function. Each such redundancy can be removed.

DirectThree.cs generates all topological gate lists under these reductions, using the following normalizations. Name primaries in order of first occurrence and normalize each first occurrence to positive by changing that input phase. Among all orders and primaries choose a lexicographically minimum sequence of unsigned fanin keys. A pair $`u\le v`$ has key $`16v+u`$, which uniquely orders these pairs in this enumeration. Once both its inputs have appeared, a later pair cannot have an earlier key than a gate past that availability point. Otherwise move it to the earlier position. The preceding prefix stays fixed and renaming previously unused primaries in order of first use can only decrease its pair. This justifies the nonconsecutive gate-order comparison in the generator. At eight gates the program exports every matching signed gate list.

For each function the target dictionary includes all assignments of the six physical primaries to three selector and three data positions, all free data phases, all selector relabelings and the fixed-bit choices. The 1,720,320 dictionary values cover the 30 three-data symmetry classes and 1,792 labeled profiles. The seven-gate layer tests 2,187,440 final outputs and has zero matches. The eight-gate layer tests 173,151,466 and reaches eight classes. The nine-gate layer tests 12,921,865,156 and has reached 20 classes in total. Thus $`L(T)`$, the first size seen for $`T`$, or 10 when no match occurs through size nine, is a valid lower bound. In particular every leaf needs at least eight gates.

For a four-data circuit, fix one datum $`i`$. Let $`L_{i,0},L_{i,1}`$ denote these bounds for its two three-data cofactors. Either setting simplifies each gate reading $`i`$ directly. Pick the last direct reader in a topological ordering and choose the datum value absorbing at that reader, so the AND becomes zero. It has a successor, as a constant output would contradict the essential remaining data. Its successor is later than every direct reader and also simplifies. Consequently the circuit size is at least

```math
L_{\rm single}=\max_i\max(1+\max_c L_{i,c},\ 2+\min_c L_{i,c}).
```

Call a datum regular when there is one direct reader $`G`$ and $`G`$ has one immediate successor reading it negatively. A multiply read datum deletes at least three gates by the last-reader argument. For an irregular unique reader, setting it to zero deletes its two distinct successors, or, in the single-positive-successor case, makes that successor constant and deletes the next gate. Thus a circuit containing any irregular or multiply read datum has size at least

```math
L_{\rm irregular}=\min_i (3+\min_c L_{i,c}).
```

This gives a uniform size floor of ten and forces regularity at ten. It also identifies exactly when a nonregular circuit must be tested at the larger candidate sizes below.

## Regular readers

In signed AND form write a regular reader as $`G_i=y_i\land W_i`$, where $`y_i=x_i\oplus d_i`$ and $`W_i`$ is signed. Distinct free data cannot share a direct reader. Fixing one absorbingly would erase the other's only route to the output. The immediate successor of $`G_i`$ cannot be another reader $`G_j`$, because $`i`$ is still selectable with $`y_j=0`$. Two readers with a shared successor therefore form a disjoint pair, with its exposed signal $`G_i\lor G_j`$. An unpaired reader has successor $`\neg G_i\land V_i`$. Its effect is to clamp the signed carrier $`V_i`$ to zero when $`y_iW_i=1`$. The zero setting of all $`y_i`$ deletes two gates for each singleton and three gates for each pair. At size $`s`$ and $`k`$ pairs there remain $`s-8+k`$ raw gates on three selectors. These gates may occur solely in reader guards.

For the baseline selector table $`b`$, its four free coordinates give the absorbing physical data settings $`d_i`$ and its other coordinates give the specified fixed values. Consequently a necessary baseline condition is

```math
L_{i,c}+2-\mathbf 1[c\ne b(i)]\le s
\quad\text{for each free }i\text{ and }c=0,1.
```

The replay uses exactly these single-datum tests. The ten-gate stage covers all classes and admits 1,108 $`(b,F)`$ pairs. The size-11 and size-12 stages restrict to the remaining classes and admit 404 and 256 pairs, respectively.

MuxReaderCatalog.cs enumerates the raw signed circuits. It retains repeated raw operands, constants, unused gates and all possible roots. Contracted groups can expose these features even in a minimum circuit. A positive output root suffices by the simultaneous complementation symmetry. Selector first occurrence and gate-order normalization use the argument given above. Selector phase and coordinate changes carry their address positions with them.

Every original clamp determines its underlying physical carrier, a nonempty subset of its fanout sockets (the output is an additional socket), and its forced bit. A pair contracts to the zero wire and forces one on activation. The subset must affect an output route when this datum alone is switched, as its designated selector row must change. A group guard may read a signed raw wire or the output of a restored group with the same original physical source. This includes guard dependencies on other branches. Socket sets from clamps on the same physical wire are nested or disjoint by tracing each carrier backwards to its source. The enumeration considers all orders for equal subsets. It rejects incompatible two-data responses, then jointly assigns the cuts, their order and the guard sources. It checks acyclicity and the entire final truth table. In particular a carrier or guard need not be selector-only in the reconstructed circuit.

MuxTwoPairCatalog.cs specializes the case of two pairs. Here all four data belong to pairs. A true constant feeding a raw gate of an original minimum circuit would simplify that gate. Thus every physical-zero raw socket in the contracted circuit comes from one of the two pair flags. Their disjoint nonempty socket sets partition those sockets. Each has a socket reaching the output cone when its datum alone is switched. This gives the initial partition test before the ordinary reconstruction.

| Size | Pairs | Raw gates | Canonical signed selector cores | Matching ordinary lists |
|---:|---:|---:|---:|---:|
| 10 | 0 | 2 | 183 | 24 |
| 10 | 1 | 3 | 6,480 | 24 |
| 10 | 2 | 4 | 300,350 | 24 |
| 11 | 0 | 3 | 6,480 | 0 |
| 11 | 1 | 4 | 300,350 | 0 |
| 11 | 2 | 5 | 16,991,332 | 0 |
| 12 | 0 | 4 | 300,350 | 0 |
| 12 | 1 | 5 | 16,991,332 | 0 |

The 72 ten-gate records yield exactly the two orbits in the first row of the theorem. Every other class therefore has lower bound at least 11. Combining that fact with $`L_{\rm single}`$ and the upper witnesses leaves only seven size-11 candidates, namely $`(15,16),(23,40),(27,64),(30,0),(30,96),(105,0),(105,2)`$, and one size-12 candidate, $`(23,104)`$. These are exactly the targets of the last five rows of the table. The irregular-reader floor exceeds the candidate size for all but $`(30,0),(105,2)`$.

## Two pairs in the possible twelve-gate circuit

For the orbit of $`(23,104)`$, every restriction of one free datum needs at least ten gates. A 12-gate realization must therefore have only regular readers. The two earlier searches have excluded zero and one pair. With two pairs, view their OR flags as formal primaries in a six-gate raw network on those flags and the three selectors. If a formal gate duplicates an earlier wire up to complement, or is constant, the original circuit can also remove it. Each flag affects the output, so the root is a raw gate. Raw gates used solely to compute guards remain present.

FourTwoFlags.cs tries all normalized six-gate networks on the five formal primaries, all ways of choosing which two primaries are flags, the two flag orders, their baseline polarities and each gate root. For a specified order the first group's guards are syntactically upstream of both flags, and the second group's guards may depend on the first. Constants and earlier raw outputs are admitted. For one data toggle its flag flips exactly on rows where its guard is true. Intersecting the flag's change mask with this signed guard must give the singleton for the selected address. Choose two disjoint two-member sets from these singleton-compatible addresses. The baseline and free-set mask must be admitted. Cross-group two-data assignments and then all 128 circuit rows are checked for any such choice.

The enumeration covered 313,693 topologies, 12,468,915 signed networks and 709,691,292 flag and root trials. There were zero singleton-compatible splits meeting the target profiles. A separate two-flag test builds the three-selector function that selects data at $`0,1,4,5`$ and fixes the other four slots to zero. Its pair flags use the low selector as their guards and the raw output chooses between the two flags at high selector values. The verifier recovers its split and checks all rows.

## Nonregular readers in the two eleven-gate candidates

For either $`(30,0)`$ or $`(105,2)`$, suppose the size is eleven and a datum is irregular or multiply read. Its absorbing restriction removes at least three gates and leaves a three-free function. Since that function needs at least eight gates, exactly three disappear and the remaining eight-gate circuit is minimum. From each exported signed six-primary gate list at size eight, try all 20 unordered selector triples. Within a triple, different orders and selector phases are already included by the cube action. For each selector address the remaining three-variable table must be constant or one signed data literal. The assignment to free data positions and its phases follow from these literals. Global output complementation changes all fixed bits and data phases together. This construction yields 2,024 ordinary netlists up to the stated normalizations. Their full tables are checked. Of these, 990 have a missing address whose addition belongs to either candidate orbit.

Let a raw socket comprise a retained gate input or the output. A cut forces any subset of sockets on the same physical wire to a common bit before their individual signs are applied. The empty cut is admitted. Each necessary restoration below is tested on all 64 input rows of the three-free circuit, including the eight assignments of its three data at every selector address.

**One direct reader.** Write $`A=yW`$. With $`y=0`$ the two exterior deletions have one of two forms. If $`A`$ has two immediate successors they must both read $`\neg A`$. Otherwise an absorbing successor $`K=A\land U`$ would become zero. Its only possible successor in the original circuit must then be the other removed gate. This gate combines signed $`A,K`$, and the four choices reduce to $`K,0,\neg A,A\land\neg U`$. Each permits deleting a gate before restriction. Thus the two genuine successors clamp signed carriers simultaneously when $`A=1`$. If $`A`$ has one positive successor $`K=A\land U`$, its only successor must be $`\neg K\land V`$, since any further propagated constant entails a fourth deletion or a constant output. This realizes a single cut under $`A\land U`$.

In either case $`W`$, and $`U`$ in the second case, precede the controlled gates and are available as signed cofactor wires. Let $`\Delta`$ be the output change when the relevant cuts are applied unconditionally. To add a free datum at missing address $`i`$, the change must be exactly its address slab $`S_i`$ on every assignment of the other data. The necessary tests are $`\Delta\land W=S_i`$ for simultaneous cuts and $`\Delta\land W\land U=S_i`$ for a single cut. Every signed wire is tried independently as a guard. Simultaneous cuts may overlap, with either priority, a relaxation of tracing the original sockets.

**More than one direct reader.** Write the last reader as $`H=y\land U`$ and set $`y=0`$. If there are $`r`$ readers, they disappear together with at least one later successor of $`H`$. Equality at three forces $`r=2`$. The unique successor of $`H`$ is $`L=\neg H\land V`$. If the earlier reader were $`G=y\land P`$, then $`G=0`$ could have successors only in $`H,L`$. If $`G`$ feeds $`L`$, both inputs of $`L`$ become constant, forcing a fourth deletion or a constant output. Thus $`G`$ could feed only $`H`$. The two forms $`H=y\land G`$ and $`H=y\land\neg G`$ simplify already in the original circuit. It follows that $`G=\neg y\land P`$. The baseline bypasses $`G,L`$ to $`P,V`$.

At $`y=1`$, first clamp the bypassed occurrences of $`G`$'s carrier to the physical bit making $`G=0`$. Let $`O_1`$ be the output with this first cut. The value $`U`$ is now a signed wire of this changed circuit, or a constant if it directly read $`G`$. It precedes $`H,L`$. When $`U=1`$, $`L`$ forces its carrier sockets to a fixed physical bit. Let $`O_{12}`$ be the output with this second cut also applied, giving it priority at overlapping sockets. The $`y=1`$ output is

```math
O_1\oplus\bigl(U\land(O_1\oplus O_{12})\bigr).
```

It must equal the original baseline $`O_0\oplus S_i`$. Trying every ordered pair of cuts and both imposed bits, including empty cuts, covers a reader that feeds only another removed gate. Intervening retained gates are evaluated in the ordinary order, so indirect paths between the two deletions are included.

Across all 990 target-relevant anchors, none passes any of these three necessary insertions. The positive controls add an available selector minterm and root socket for serial and parallel restoration. For the opposite-reader case they include the complementary cofactor as a spare signal and realize the ordinary three-gate selection of the two cofactors. These exclusions cover every eleven-gate candidate with nonregular data. Together with the regular censuses, the witnesses meet the lower bounds in every row of the theorem.

## Reproduction

Run the following from this directory with Python 3.10 or newer. Native enumeration uses the .NET Framework C# compiler on Windows, or mcs and Mono on other platforms.

~~~text
python -B replay_four.py
~~~

The default run rebuilds the six-input census through nine gates from source and compares every leaf cost with reference-three.tsv. The remaining checks build the three profile tables from those costs, evaluate the upper witnesses and controls, reconstruct the eight-gate ordinary leaves, and run the regular and nonregular exclusions. The program uses a temporary directory. Supply an output location with the optional flag --keep DIRECTORY to retain intermediate files.

The optional --quick mode rebuilds the three-data census through eight gates, reproducing the whole eight-gate netlist collection, and takes the nine-gate layer from the bundled table. Both modes execute the complete four-data search. The result reports gate counts in the order 10, 11, 12, 13.

The netlist format stores a free mask, a signed output, then one integer $`128u+v`$ per gate for its signed inputs $`u,v`$. A literal $`2w+p`$ is physical wire $`w`$ with complement bit $`p`$. Wire zero is constant zero, wires 1–3 are selectors from low to high, 4–11 are data slots, and consecutive gate outputs start at 12. The source files are derived from the signed De Morgan gate-list, regular-reader and two-flag censuses in the accompanying multiplexer research. All raw data and executable sources needed for this theorem are present here.
