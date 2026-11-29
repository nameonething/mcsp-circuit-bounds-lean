# Exact live gate counts for zero through three free multiplexer data

Let $`F`$ be the eight-bit mask of free data addresses and $`B`$ the mask of fixed-one addresses, with $`F\cap B=\varnothing`$. Addresses have three binary selector bits, least significant first. Every address in $`F`$ selects its own independent datum. Gates are binary AND or OR with arbitrary fan-out, free negation and constants. Representing OR by a complemented AND gives the signed-edge convention used here. Size counts only gates reaching the output.

| Free data | Labeled restrictions | Exact size and multiplicity |
|---|---:|---|
| 0 | 256 | 0: 8, 1: 24, 2: 64, 3: 30, 4: 104, 5: 8, 6: 18 |
| 1 | 1,024 | 3: 208, 4: 96, 5: 384, 6: 208, 7: 112, 8: 16 |
| 2 | 1,792 | 5: 168, 6: 432, 7: 704, 8: 288, 9: 200 |
| 3 | 1,792 | 8: 544, 9: 688, 10: 432, 11: 128 |

## Replay

From this directory on Windows, with Python 3.10+ and the .NET Framework C# compiler:

<pre>python -B replay_small_bounds.py fresh-census</pre>

The argument is a writable directory for generated files. A fresh run compiles the included C# sources and generates every lower census. The fully exhaustive six-input nine-gate layer dominates the running time. On a machine with another C# toolchain use <code>--csc PATH</code> and, if needed, <code>--runner PATH</code>. Only the Python standard library is required. To check the ordinary circuits and lookup alone, run <code>python -B verify_small_profiles.py</code>. If a full nine-gate TSV from a previous run is already available, <code>--cached-nine PATH</code> verifies its digest and reuses it. All other lower-bound computations still run.

The folder contains the complete dependencies. Its two input data files are <code>small-upper-gates.txt</code> and <code>small-costs.tsv</code>. The first contains 102 ordinary gate lists, one per orbit of the cube of address selectors and simultaneous output/data complementation. Each line is <code>free,output,packed_gate_0,...</code>. Physical wire 0 is constant zero, wires 1 through 3 are selectors, wires 4 through 11 are the data at addresses 0 through 7, and wires 12 onward are gate outputs. A signed wire is twice its physical index plus its complement bit. Each gate packs its signed inputs $`a,b`$ as $`128a+b`$. The second file lists every labeled $`F,B,\mathrm{size}`$ triple.

## Complete low-arity censuses

For zero free data a selector can be inessential. Fixing all inessential selectors and simplifying gives a circuit of no greater size on the essential inputs. Conversely such a circuit works with all selectors available. Thus minimizing on the essential variables is exact. The two constants and six signed selector literals give the eight zero-gate cases. For a nonempty free set every selector is essential. Compare a selected free address to its bit-flipped neighbor, choosing the data to give distinct outputs. All free data are likewise essential.

<code>lower_small.py</code> isolates the essential inputs and generates input-permutation, input-complementation and output-complementation orbits of the zero- and one-free targets. <code>SmallAigCensus.cs</code> tests circuits on two, three and four essential inputs in increasing gate counts. Its twenty four-essential-input classes all match by size eight. The separate ordinary circuits are transported to all 1,280 labeled targets and evaluated on every input row.

<code>mux_census.py</code> identifies the five-input target orbits for the two-free case. It additionally contains one historical auxiliary target. <code>MuxThree.cs</code> in external-target mode tries all five-input circuits through eight gates. For an unmatched class its recorded value 9 is a lower bound. The explicitly verified ordinary circuits attain it on all 200 affected labeled cofactors. In six-input mode the same search through nine gates gives exact hits on 544 three-free size-eight and 688 size-nine cases. Its 560 remaining cases have lower bound 10.

The census uses all live signed-AND topologies on the essential inputs up to harmless symmetries. A minimum circuit has no gate equal to a constant or a signed earlier signal. Rerouting such a gate would save it. In particular each gate uses two distinct physical predecessors. Take an input naming and gate order with lexicographically least sequence of predecessor keys (larger predecessor, smaller predecessor). Input names first appear in ascending order. A later gate whose predecessors were available at an earlier step cannot have a smaller key than the gate chosen there, since moving it there would improve the sequence. This justifies the ordering filter, including when the alternative order changes the first-use sequence. Complement each primary to make its first edge positive. The target orbits account for these phases and output phase. The unread-input and unread-gate socket check discards only wirings that lack enough future sockets. Terminal wirings use all essential primaries and have only their last gate unread. In particular every physical gate lies in the output cone. For recording every circuit in a size-eight orbit, functional-duplication pruning is sound because all recorded outputs need at least eight gates.

## Three-free lower bounds above ten

Fixing a free datum always deletes at least one direct reader by making it unary or constant. At least one setting removes two gates. Choose a setting that makes a direct reader constant and consider its successor. The restricted output still depends on the other data, so the constant reader cannot be the output itself. Thus a datum whose two cofactors both need nine gates rules out ten. This applies to the 48-label orbit represented by $`(F,B)=(7,104)`$. The remaining three exceptional orbits have the following one-datum restrictions.

| Representative $`(F,B)`$ | Orbit size | Address fixed | Exact sizes at zero/one | Complete eight-gate records |
|---|---:|---:|---|---:|
| (7,120) | 48 | 1 | 9 / 8 | 1,652 |
| (22,104) | 16 | 1 | 9 / 8 | 590 |
| (22,105) | 16 | 1 | 9 / 8 | 348 |

Suppose some listed cofactor has a ten-gate realization. If the chosen datum feeds two or more direct readers, fix it absorbingly at its last reader. Every earlier direct reader becomes unary or constant, the last reader becomes constant, and its successor also simplifies. These are at least three distinct removals, contradicting either restricted minimum. Hence the datum has a single direct reader $`G`$. Its absorbing setting must be one, because absorbing removes at least two gates and the zero cofactor requires nine.

At that setting exactly two gates disappear. The direct reader therefore has only one successor $`J`$. If $`J`$ became constant, a further successor would disappear, since the restricted output is nonconstant. Thus $`J`$ passes through a signed copy of its other input, the carrier. The remaining eight live gates form a minimum circuit for the five-input cofactor. With the datum switched to zero, $`G`$ conditionally changes $`J`$ under its other signed input, the guard. The physical effect is to clamp a single carrier to one bit at those sockets previously supplied through $`J`$. The sockets form a nonempty subset of that carrier's fanout, including the output socket if $`J`$ was the output. Every guard of a true extension is a signed existing cofactor signal or a constant. Admitting guards from all positions in the cofactor is sufficient for this exclusion.

For physical carrier $`v`$, socket subset $`S`$, clamp bit $`t`$ and signed guard $`W`$, let $`D_S`$ be the change in the five-input truth table when the carrier is always inverted precisely at $`S`$. The necessary change for a conditional clamp is $`D_S\land(v\oplus t)\land W`$. The required change is the complete four-row selector slab at the restored address, since the two other free data can take all four settings there.

<code>record_eight.py</code> enumerates the full permutations and phases of the five inputs and the output. It transports each four-row slab with its corresponding truth table. It instruments the included C# census to record every matching live size-eight signed DAG. The 11,520 distinct truth words yield 2,590 normalized gate lists out of 1,200,765 terminal wirings and 486,356,960 evaluated signed outputs. <code>clamp_eight.py</code> tries every physical carrier, every nonempty subset of its input/output sockets, both clamp bits, and every allowed signed guard. There are 58,318 carrier/socket choices and 3,265,808 conditional clamps. It independently reevaluates the circuit with the physical socket values overwritten on the appropriate rows, packing all guards into separate lanes. Both implementations return zero matches for all three exception orbits.

Two genuine positive controls start with the ordinary size-ten representative $`(7,40)`$. Fixing address 1 or 2 to one yields an eight-gate baseline. Both checks recover the required four-row slab on restoring that datum. The address-2 control exercises two separate sockets of a shared selector and a clamp to one. An additional control exercises the terminal output socket.

The three excluded orbits add 80 size-eleven cases to the first 48. Every class at its final lower bound has a matching circuit in the ordinary-witness file. The upper checker verifies all physical fanins, rejects reads of fixed data, traverses the output cone to ensure every listed gate is live, transports the circuits to the 4,864 labeled cofactors, and checks their entire truth tables.
