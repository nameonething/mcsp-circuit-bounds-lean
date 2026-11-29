# A twenty-gate lower bound for the eight-data multiplexer

Count binary AND and OR gates, with free inversions, fan-out, and constants. The circuit has three selectors and eight distinct data inputs. The output at address $`i`$ is $`x_i`$. This proof uses the independently enumerated cofactor lower bounds from `mux_deletion.py` and `extended/mux_two_eight.tsv`. The extended directory contains the two additional source files `MuxCorePairs.cs` and `MuxTwoClusters.cs`. Both are standalone programs.

## Inputs from the deletion bound

For any restriction of the data leaving seven, six, or five of them free, the previously verified lower bound is respectively 17, 15, or 13, regardless of the fixed values. At the full table, the multiple-reader case requires 20 gates. In a hypothetical 19-gate circuit, the eight data have distinct single direct-reader gates $`G_i`$. If $`d_i`$ is the absorbing input setting for that gate, the selector table $`i\mapsto d_i`$ must be constant or a signed selector literal. These are the only numerical inputs.

Use signed AND edges throughout. Write $`y_i=x_i\mathbin\oplus d_i`$. Then $`G_i=y_i\land W_i`$ for a signed wire $`W_i`$. Each $`G_i`$ has a path to the output that avoids the other seven direct readers. To see this, clamp all other data to their respective absorbing settings. Their direct readers become constants and the result still depends on $`y_i`$.

## Contracting groups of at most three data

An active group $`A`$ consists of $`r`$ reader gates and $`r-1`$ AND gates whose signed result equals $`B_A=\bigwedge_{i\in A}\neg G_i`$. All internal outputs have one successor inside the group. Start with the eight groups $`B_{\{i\}}=\neg G_i`$.

For $`r\le3`$, the group has one successor, and that successor reads $`B_A`$ positively. Fix its $`r`$ data absorbingly. This removes $`2r-1`$ internal gates, and each distinct immediate successor receiving the constant group output also simplifies away. At most $`2r`$ gates can disappear by the seven-, six-, and five-free bounds. The group cannot be the output because the restriction still depends on every remaining free datum. Thus it has exactly one successor. If the incoming sign there were negative, that successor would become constant. It cannot be the output, by nonconstancy. Its next gate would then also disappear, violating the bound. The unique successor cannot be a different $`G_j`$ because each member's avoiding path has to pass through it. The circuit can be assumed irredundant, including at gates with two occurrences of the same unsigned wire.

Process the original gates in topological order. When two active group outputs enter the same AND gate, form their union. The groups are disjoint because every active wire so far has had one successor. If the new group has at least four members, stop growing it and retain its output as a formal flag. When exactly one active group enters a gate, close it there. With the other signed input denoted by $`V`$, this gate is $`V\land B_A`$. An open flag from an earlier group may supply $`V`$ or an earlier guard. No reader gate can close an active group by the avoiding-path argument. Distinct groups have distinct closing gates.

A closed group of $`r`$ data charges $`2r`$ gates, including its closing AND. A group stopped at four or more charges $`2r-1`$. Let $`k`$ be the number stopped, so $`k\le2`$. Delete the charged gates while retaining symbolic flags and conditional operations at closed groups. The remaining circuit contains at most $`3+k`$ AND gates. A stopped flag is represented by $`X_A=\neg B_A`$, with value zero at the baseline $`y=0`$. A closed group passes its signed carrier $`V`$ at baseline and otherwise replaces it by zero exactly when $`X_A=1`$. Every guard is a signed selector, constant, remaining gate output, group flag, or closed-group wire. The uniqueness of internal successors excludes other ways of accessing a charged group's interior.

## Zero or one stopped group

Set all formal flags to zero and replace the closed groups by their baseline carriers. This yields a signed selector-only circuit $`H`$ on three inputs and constant zero, with $`g=3+k`$ gates after allowing unused padding. In addition to the two input sockets of each gate, treat the output position as a socket. Any original order of the residual gates is allowed. Complex gates that become redundant at baseline can still be useful guards and are retained.

Switching on a single $`y_i`$ inserts one conditional replacement into this baseline circuit. For a closed group it clamps the physical carrier wire $`v`$ to a bit $`t`$ when the signed guard $`W_i`$ is true. The bit $`t`$ accounts for the orientation of the carrier. For a stopped group it clamps the physical zero wire to one under the same condition. It acts at a nonempty subset $`S`$ of sockets originally reading $`v`$. Its baseline guard is a signed wire $`w`$ of $`H`$, available strictly before the first receiving gate in $`S`$. Indeed, take the original circuit order restricted to the residual gates. Every baseline source of $`W_i`$ precedes $`G_i`$, and each socket in $`S`$ is downstream of the group's carrier change. The enumerator includes that restricted order. If $`S`$ contains only the output socket, every wire is allowed. The subset is nonempty because switching $`y_i`$ must change the answer at its address.

All choices $`(v,S,t,w,\text{guard sign})`$ can be enumerated. Invert the signal at the sockets in $`S`$, and call the change in the output truth vector $`I_S`$. A candidate option for address $`i`$ must satisfy

```math
I_S\land(v\mathbin\oplus t)\land W_i=e_i,
```

where $`e_i`$ is the eight-bit selector truth vector having a single one at address $`i`$. In the one-stopped-group case at least two choices at different addresses have the same $`(v,S,t)=(0,S,1)`$. The search only demands that some such two options exist before the pair checks.

For each pair of chosen options, restore their two conditional replacements and permit all connections that can arise when the other six data are at baseline. If their targets coincide at any socket, the two replacements form a chain on the same underlying wire. The outer replacement's set of reached sockets lies inside the inner replacement's set. Enumerate both possible orders when the sets coincide. If the targets are disjoint, each replacement reads its own original carrier. A guard with underlying source equal to the other replacement's carrier may read the other replacement's output or the original wire. Evaluate the resulting acyclic circuit at both data switched on. Its selector table must be $`H\oplus e_i\oplus e_j`$. Two data in the same group have identical target cuts and clamp bits, so successive clamps under their two guards implement the group's required OR of guards.

These choices include every physical two-data restriction. After deleting inactive replacements, the edges representing a single physical wire form branches of unary copies and inversions between consecutive remaining binary gates. Two replacements with a common descendant socket there occur along one branch, in their original circuit order. A guard edge either takes its signal from the raw source or from the one other replacement on that source. The pair test allows these possibilities independently for each pair, which suffices for exclusion.

`MuxCorePairs.cs` enumerates all topologically ordered signed ANDs on the four initial wires, permitting repeated inputs, constants, and dead gates. Every physical candidate must have eight single-data options, one per address, passing all 28 two-data tests. The baseline output or its complement is constant or a signed selector by the deletion bound. The numbers obtained were as follows.

| Stopped groups | Ordered circuits | Constant-output trials | Literal-output trials | Candidates surviving |
|---|---:|---:|---:|---:|
| 0 | 154,440 | 319,260 | 605,232 | 0 |
| 1 | 16,216,200 | 39,868,296 | 67,885,584 | 0 |

## Two stopped groups

The groups both have four members and together contain all data. Let $`X,Y`$ be their formal flag wires. Apart from the groups, the original network has five binary gates. Its output $`D`$ and all guard inputs are wires of this network on $`a,b,c,X,Y`$, also permitting constants. Relabel the groups so the $`X`$ group finishes first in the original topological order. All its guards are syntactically independent of both flags. A guard for the $`Y`$ group may read $`X`$, and every such guard is syntactically independent of $`Y`$.

For every selector address define

```math
d_X=D(a,b,c,0,0)\oplus D(a,b,c,1,0),\qquad
d_Y=D(a,b,c,0,0)\oplus D(a,b,c,0,1).
```

A datum in the first group must have a signed admissible wire $`w`$ with $`d_X\land w(a,b,c,0,0)=e_i`$. The corresponding condition for the second group uses $`d_Y`$. Therefore the eight addresses must admit a four-plus-four partition each of whose eight singleton conditions has an admissible guard. Complementing a normalized formal input allows its baseline setting to be one, so the implementation tries all four formal baseline settings.

`MuxTwoClusters.cs` enumerates five-gate circuits with any output root and any further gates used solely for guards. Primary input names are introduced in order of first occurrence, and their first signs may be normalized positive since selector polarities, flag roles, and flag baseline settings are all tried. All choices of the two formal input positions, either chronological ordering, and either sign of a guard are tried. Among topological orderings and primary namings, take one whose sequence of sorted unsigned fanin pairs, keyed by larger operand and then smaller, is lexicographically first. A later operand pair that was available earlier cannot then be smaller than the pair chosen at that earlier position. This is the internal-order pruning used in the enumeration. Unused primary inputs are permitted.

No gate may compute a constant or the signed function of a previous wire on the five formal independent inputs. Eliminate duplicates in the original full circuit order, before normalizing any names or gate orders. Such a gate at its original topological position could be removed without changing any output or guard, giving an 18-gate multiplexer. Equality to a primitive flag requires an actual dependency on that flag, so the replacement is also available in the original ordering. This argument includes repeated operands, even though the original signed circuit need not have been simplified after setting the flags to zero. A smaller irredundant formal circuit can alternatively be padded to five gates by appending unused two-literal conjunctions on distinct formal primaries. There are 40 such conjunctions, distinct up to complement, and at most four previously formed gate functions at any padding step. The original output and guards are still available.

The search examined 16,950 unsigned multi-output topologies, 281,017 irredundant signed realizations, and 11,596,276 possible roots, flag roles, and baseline settings. No four-plus-four partition passes the singleton conditions. The optional two-address compatibility tests in the source are never reached in this census.

## Reproduction and endpoint

Compile the two C# files using `csc /nologo /optimize+ MuxCorePairs.cs` and `csc /nologo /optimize+ MuxTwoClusters.cs`. Run `MuxCorePairs.exe 0`, `MuxCorePairs.exe 1`, and `MuxTwoClusters.exe`. The runs `MuxCorePairs.exe 4 known21` and `MuxTwoClusters.exe known21` each recover the singleton or pair options for a 21-gate multiplexer. The first control uses the usual tree of two-way multiplexers. The second control computes four shared two-selector address minterms and selects between two four-data OR groups.

All three possible values of $`k`$ are excluded at size 19. The verified range is $`20\le C_{\rm DM}(\mathrm{MUX}_8)\le21`$. The upper bound uses seven ordinary three-gate two-way multiplexers.
