# The eight-data De Morgan multiplexer needs exactly 21 gates

Count fan-in-two AND and OR gates, allowing unrestricted fan-out, free negation, and constants. With three selectors and eight independent data bits, seven ordinary two-way selections use 21 gates. This note rules out twenty. It uses the previously established full lower bound 20, the seven-free cofactor lower bound 18, and the six-free cofactor lower bound 16. Their proofs and census dependencies are given in `mux-twenty-proof.md`, `mux-seven-free-proof.md` and `mux-six-free-proof.md`.

## Folding the mandatory data readers

Use signed AND edges. In a twenty-gate circuit, every datum has one direct reader. Fixing a multiply read datum absorbingly at its last direct reader would save three gates, leaving a seven-free cofactor with at most seventeen. Write each distinct direct reader as $`G_i=y_i\land W_i`$, where $`y_i=x_i\oplus d_i`$ and $`d_i`$ is its absorbing setting. Fixing $`y_i=0`$ can save at most two gates by the same seven-free lower bound. Thus $`G_i`$ has a private route to exactly one successor, which reads $`\neg G_i`$. Each $`G_i`$ has a path to the output avoiding the other direct readers because its datum remains selectable when all of them are clamped.

When two direct readers feed a common successor, their two-data inhibitor is $`B_A=\bigwedge_{i\in A}\neg G_i`$. Fixing both data removes three internal gates, and at most four gates may disappear by the six-free lower bound. Consequently $`B_A`$ has one successor and this successor reads it positively. A negative sign would propagate another constant. The output in each of these restrictions stays nonconstant.

Process gates in their full topological order. A group of one or two with just one ongoing group entering its next gate closes there, applying $`V\mapsto V\land B_A`$ to the gate's other signed input. When two ongoing group outputs enter together, join the groups. Stop growing a group as soon as it has size three or four. Each closed group of $`r`$ data accounts for $`2r`$ gates, including the closing gate. Each stopped group accounts for $`2r-1`$ gates. All interior wires of every group have one successor in the group. In particular, a three-data group consists of three reader gates and two merging ANDs, and its only externally accessible new wire is its group output. Disjoint counting and the avoidance of other direct readers are as in the twenty-gate lower-bound proof.

If there are zero or one stopped groups, taking the all-absorbing baseline leaves a four- or five-gate selector circuit, respectively. A single changed datum conditionally clamps a physical wire at some subset of its receiving sockets under a signed guard. A stopped group's data all clamp the physical zero wire at the same sockets. The single- and two-datum insertion tests from `mux-twenty-proof.md`, applied to *every* baseline output, exclude both possibilities. `MuxCanonicalTwenty.cs` tries all eight addresses. Its second branch requires two members of the stopped group to share a cut, which is necessary for a group of either three or four. It permits every baseline guard wire regardless of raw order, including all orders compatible with the original circuit. The normalized signed cores number 300,350 and 16,991,332. The respective constant/nonconstant root trials are 861,160/1,541,640 and 55,866,993/97,054,995. No choice passes all 28 pair tests. The canonicalization argument for selector-only circuits is given in `mux-six-free-proof.md`.

## All remaining cases have six raw gates

There must be two stopped groups, whose sizes $`a,b`$ belong to $`\{3,4\}`$. Put $`r=8-a-b`$. Set the other $`r`$ data to their absorbing values, removing their closed groups' $`2r`$ gates and bypassing their closing gates. Both stopped outputs remain formal flags $`X=\bigvee_{i\in A}y_iW_i`$ and $`Y=\bigvee_{j\in B}y_jW_j`$. The restricted circuit uses $`20-2r`$ gates, the known minimum possible at this stage for zero, one, or two fixed data. In the zero-fixed case this means the assumed candidate meets the existing lower bound. There can be no further reduction. Its two groups account for $`(2a-1)+(2b-1)`$ of those gates. Thus exactly six raw binary gates remain on the three selectors and $`X,Y`$, independent of which of the three size patterns occurs.

Before normalizing names or gate orders, a raw gate computing a constant or a signed copy of an earlier wire on the five independent formal inputs could be removed from the full restricted circuit. This would contradict its established lower bound. A gate equal to a primitive flag necessarily depends on the flag, so that primitive is already available at its original position. This justifies the irredundancy pruning even though the two flags in the assembled circuit can be correlated. Taking the original physical order of the two groups, guards of the earlier group are syntactically independent of both flags. A guard of the later group may read the earlier flag and is syntactically independent of its own flag. All guards are signed wires of the raw circuit or constants because all charged group interiors have private successors.

`mux-final-profiles.py` independently regenerates the 134 eligible all-absorbing truth tables. It applies the simultaneous deletion bound from the five-input census to the full data and all proper sets of two through seven remaining data. The global truth table at the absorbing values stays the same after the closed groups are removed.

`MuxFinalGroups.cs` enumerates every irredundant six-gate raw circuit, every possible gate root, both flag choices and chronological orders, and both formal flag polarities. When one datum changes alone, only its own group can activate. Thus the root depends on both flags and must be a gate. The search permits raw gates used only for guards. The unsigned name and gate-order normalization is the same as in `mux-twenty-proof.md`. Every location of the omitted rows is tried after the selector normalization. For each group, the root's change mask from flipping the flag at baseline, intersected with a signed admissible guard at baseline, must equal the designated address singleton. The search checks pairs of data and evaluates every surviving guard assignment on the complete restricted truth table, allowing its six, seven, or eight data to vary. The six-data survivors are recorded with all guard and raw wire identities retained.

| Group sizes | Singleton-compatible assignments of the address groups | Completely verified cofactor wirings |
|---|---:|---:|
| 3 and 3 | 44,148 | 1,200 |
| 3 and 4 | 2,048 | 0 |
| 4 and 4 | 256 | 0 |

The common enumeration covers 313,693 unsigned raw topologies, 12,468,915 signed networks, and 709,691,292 root and flag trials. The 1,200 records are a covering catalogue of normalized wirings. Multiplicity does not affect the exclusion.

## Restoring a missing datum

In each surviving six-data circuit mark the 12 raw-gate input sockets, the six individual guard sockets, and the final output socket. The available signed wires are the three selectors, the two exposed triple flags, the six raw outputs, and the free constant. The ordering of the two merges within a triple does not affect these wires or sockets, because its interior is inaccessible in the original full circuit.

Consider one of the two missing data, changing $`y_i`$ to one while the other missing datum stays at its absorbing value. If they belonged to a common closed group, its activation becomes just $`W_i`$. If they belonged to distinct closed groups, the inactive closing gate passes its signed carrier. In either case, relative to the recorded cofactor, the single changed datum has exactly one operation. It clamps one physical wire $`v`$ to a bit $`t`$ under a signed guard $`W`$ on some nonempty subset $`S`$ of that wire's outgoing sockets. To see the socket assertion, follow outgoing branches of the original closing gate through the bypassed inactive operations until reaching a raw gate input, a retained reader's guard, or the final output. Inversions along the copies determine the signed socket and physical clamp phase. A branch ending at a removed guard has no influence when its datum is inactive. All remaining branches are among the enumerated sockets. The guard for the changing datum precedes its own direct reader, so after the same bypasses its value is a signed eligible wire of the cofactor, possibly a constant. It cannot use an interior wire of a retained triple because that wire has its sole successor inside the triple. It cannot use an existing data primary directly because that primary already has its unique direct reader.

Let $`I_S`$ be the truth-table change on inverting $`v`$ at precisely the sockets in $`S`$. Then a conditional clamp changes the table by

```math
I_S\land(v\mathbin\oplus t)\land W.
```

This identity holds pointwise even when the carrier or guard depends on any of the six retained data. If the clamp requests a value different from $`v`$ and its guard is true, all the selected sockets flip. Otherwise all sockets retain their original values. The necessary change is the 64-row slab consisting of address $`i`$ and every assignment of the six data. The input to the check therefore has 512 rows, rather than just the eight selector values at the all-absorbing baseline.

`mux-restore-singletons.py` evaluates all eligible wires as 512-bit integers, tries every nonempty socket subset for each wire, both clamp phases, and both signs of every possible guard. It also admits guard wires in arbitrary raw order, a relaxation because physical guards precede their reader. Across all 1,200 cofactor wirings, **no missing address in any record admits even its individual extension**. `MuxRestoreTwo.cs` independently gives zero records passing both singleton tests. A positive control from the 21-gate circuit, with a seven-gate raw network and two absent data, admits restoration at both missing addresses in both implementations.

This excludes the last group pattern. Together with the three-gate realization of each of seven binary selections, the exact gate count is 21.

## Reproduction

Compile `MuxCanonicalTwenty.cs`, `MuxFinalGroups.cs`, and optionally `MuxRestoreTwo.cs` separately with `csc /nologo /optimize+`. Use the directory containing the prior five-input census and deletion code for `BASEDIR`.

```text
MuxCanonicalTwenty.exe 0
MuxCanonicalTwenty.exe 1
MuxCanonicalTwenty.exe 4 known21
python mux-final-profiles.py BASEDIR mux-full-allowed.bin
MuxFinalGroups.exe mux-full-allowed.bin mux-final-records.bin
MuxFinalGroups.exe known16
MuxFinalGroups.exe known21
python mux-restore-singletons.py mux-final-records.bin
python mux-restore-singletons.py known21
MuxRestoreTwo.exe mux-final-records.bin
MuxRestoreTwo.exe known21
```

The binary catalogue contains 1,200 records of 27 bytes. Each record stores the 12 signed fanins, two flag identities, two baseline flag bits, the raw root, the earlier group's address mask, the total free-address mask, and eight signed guard identities with 255 for missing data. `mux-restore-singletons.py` independently verifies that each recorded cofactor selects the right variable at every free address, up to its data sign, and is constant at the two omitted addresses.
