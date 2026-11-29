# A seven-free multiplexer cofactor needs eighteen gates

Fix any one datum of the eight-data multiplexer to either bit. The resulting function of three selectors and seven free data needs at least eighteen binary De Morgan gates. Selector permutations and translations move the fixed address, and complementing the output and all data exchanges the fixed values. It therefore suffices to study address seven fixed at zero.

## Cofactor bounds and absorbing settings

The five-input enumeration through eight gates and the simultaneous-deletion recurrence give lower bounds 17, 15, and 13 for cofactors with seven, six, and five free data, respectively. Suppose the seven-free cofactor had a 17-gate circuit. A datum with multiple distinct direct readers could be fixed absorbingly at its last direct reader, saving at least three gates and leaving a six-free cofactor with at most fourteen. The seven direct data readers \(G_i\) are therefore unique and distinct. Put \(G_i=(x_i\mathbin\oplus d_i)\land W_i\), where \(d_i\) is the absorbing value and \(W_i\) a signed wire. Each \(G_i\) has a path to the output avoiding all the other direct readers, because the datum remains essential after the other readers are clamped at their absorbing settings.

Let \(P=\{0,1,\ldots,6\}\), and let \(L(F,z)\) be the earlier deletion lower bound when \(F\) is the set of free addresses, address seven is still zero, and the fixed values on \(P\setminus F\) are \(z\). For each prospective absorbing word \(d\), simultaneous deletion gives the lower bound

\[
 \max_{F,z\, :\,2\le|F|\le 6}
 \left(L(F,z)+2(7-|F|)-\operatorname{dist}(d|_{P\setminus F},z)\right).
\]

Among the 128 words this quantity is 17 for four words, 18 for 64, and 19 for 60. The four survivors, with address zero in the least significant bit, are \(0,15,51,85\). With the fixed bit at address seven included, they are the zero table and the complements of the three selector literals. Allowing output inversion gives the constant and signed literal tables for the baseline output test. The short program `extended/verify_twenty.py` reproduces these counts from the five-input census.

## The groups left by a seventeen-gate circuit

Use signed AND gates. An active group \(A\) exposes \(B_A=\bigwedge_{i\in A}\neg G_i\). A group of one or two has one successor and that successor reads \(B_A\) positively. Indeed, clamping the members removes \(2|A|-1\) internal gates, and no more than \(2|A|\) may vanish by the six- and five-free bounds. Each distinct successor would also disappear. A negative input sign would propagate another constant one gate farther. The output stays nonconstant, and the remaining avoiding paths prevent the sole successor from being another \(G_j\).

Process the gates in their original order. If two active groups meet, join them. A new group of size three or four is stopped at once. Its exposed activation flag is \(X_A=\neg B_A\), an OR of its members' guarded data. With just one active group at a gate, close the group on the gate's other signed input. This operation conditionally clamps its carrier and passes the carrier unchanged at baseline. The closed groups use \(2|A|\) gates each, including the closing gate. Each stopped group uses \(2|A|-1\). There are at most two stopped groups. Outside the charged gates at most \(3+k\) gates remain if \(k\) groups were stopped.

### Zero or one stopped group

Use the three- or four-gate selector-only circuit obtained by setting all data to their absorbing values. A single changed datum conditionally clamps one physical wire on some nonempty subset of its receiving sockets, including the output port. Its guard is a signed wire earlier than the first receiving gate in the original residual order. A stopped group's members clamp the same constant-zero wire to one on the same set of sockets. Candidate placements must each toggle exactly the prescribed address. Two placements that share sockets on a wire must lie in a chain, and a guard may receive the other placement's output when it lies on the same underlying wire. Checking every permitted order and both versions of the guards gives the pair test proved in `twenty-gate-lower-bound.md`.

`MuxCoreSeven.cs` keeps seven single-address candidates, checks all 21 pair responses, and in the one-flag case requires three selected addresses to have the same stopped-group placement. The fixed location is seven throughout because these ordered selector circuits include every assignment of selector signs and fanins. All three- and four-gate circuits are covered, including dead gates, constants, and padding.

### Two groups covering the seven free data

The group sizes are three and four. Five raw gates remain on three selectors and two formal group flags. For each root, evaluate its change when one flag flips from baseline while the other stays at baseline. A group member needs a signed guard wire whose intersection with that group's change mask is exactly its address. In chronological group order, the first group may read neither flag in a guard and the second may read just the earlier flag. `MuxTwoClustersSeven.cs` tries every split of sizes three and four and every missing location after canonicalization. No split satisfies all seven single-address requirements.

### Two stopped triples and a closed singleton

Let \(X,Y\) be the two stopped activations, and expose \(Z=G_l\) as a third formal flag for the singleton datum. Its closing gate is now retained among the raw gates. The charged gates number \(5+5+1=11\), leaving six raw gates on three selectors and the three formal flags. The seven data divide into groups of sizes three, three, and one. In the original full circuit, all internal group wires have one successor. Thus each guard is a signed selector, constant, raw gate output, or earlier flag. In any chronological ordering of the flags, a guard has no syntactic dependence on its own or a later flag.

The singleton flag has one raw successor. This gate receives \(\neg G_l\), its neutral signed literal when \(G_l=0\). In the canonical raw circuit the first occurrence of each formal primary is normalized positive. The baseline of the normalized singleton flag is consequently one. The output is syntactically dependent on all three flags since changing a datum alone activates only its own group and must affect the output.

`MuxThreeFlagsSeven.cs` enumerates the six-gate raw circuits, every assignment of three input positions as flags, each possible root, allowed baseline phases, and all six chronological flag orderings. For each group \(g\) compute the eight-bit selector vector \(D_g\) by flipping the flag from baseline. For each admissible signed guard \(W\), its only possible address is determined by \(D_g\land W\) being a singleton. The candidate addresses must admit disjoint sets of sizes three, three, and one, leaving exactly one omitted address anywhere in the cube. No such split occurs.

The two formal-network programs keep outputs that feed only guards and allow unused primary inputs. Duplicate functions and constants can be eliminated in the full original chronological order before normalizing names. A raw gate equal to a primitive flag depends on that flag and therefore has it available already. Smaller irredundant networks can be padded with fresh signed conjunctions on pairs of distinct formal primaries, appended after the actual gates and avoiding the singleton flag as a padding operand. Primary names and first-edge signs may then be normalized because all flag roles, their admissible phases, and all eight locations of the fixed address are tried. The internal gate-order pruning is the lexicographic fanin ordering proved in `twenty-gate-lower-bound.md`.

## Reproduction

Compile `MuxCoreSeven.cs`, `MuxTwoClustersSeven.cs`, and `MuxThreeFlagsSeven.cs` separately with `csc /nologo /optimize+`. Run the commands in this table.

| Command | Enumerated candidates | Surviving candidates |
|---|---|---:|
| `MuxCoreSeven.exe 0` | 154,440 three-gate circuits, 319,260 constant and 605,232 literal root trials | 0 |
| `MuxCoreSeven.exe 1` | 16,216,200 four-gate circuits, 39,868,296 constant and 67,885,584 literal root trials | 0 |
| `MuxTwoClustersSeven.exe` | 16,950 topologies, 281,017 signed circuits, 11,596,276 root and flag trials | 0 singleton splits |
| `MuxThreeFlagsSeven.exe` | 410,142 topologies, 16,008,455 signed circuits, 358,432,121 separate root and flag trials | 0 singleton splits |

`MuxCoreSeven.exe 1 known19`, `MuxTwoClustersSeven.exe known19`, and `MuxThreeFlagsSeven.exe known19` accept explicit nineteen-gate seven-data examples. For the three-flag control, use the low two selectors to compute four shared minterms, group three rows from each half of the cube, and give the seventh row a singleton flag. The six data in triples use ten gates, and the singleton reader uses one. The four minterms and four raw combination gates account for the remaining eight gates.

The analysis excludes size seventeen for every seven-free cofactor. Clamping any one datum in the ordinary 21-gate multiplexer at a suitable absorbing value supplies a nineteen-gate upper bound, and output complementation covers the other value. In a full twenty-gate multiplexer, a multiply read datum would admit a restriction saving at least three gates. The resulting seven-free cofactor would have size at most seventeen, so every datum in a hypothetical size-twenty circuit has a unique direct reader.
