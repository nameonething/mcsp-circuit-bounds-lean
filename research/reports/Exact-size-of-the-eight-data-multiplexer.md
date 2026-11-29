# The exact size of the eight-data multiplexer

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/exact-multiplexer/README.md)

*The later [one-fixed-datum result](Exact-size-with-one-multiplexer-datum-fixed.md) settles the seven-free case recorded as open in Section 6 of this report.*

## Contents

- [1. The circuit model and the minimum](#section-1)
- [2. What survives when data are fixed?](#section-2)
- [3. Forced wiring near a data input](#section-3)
- [4. Enumerating the two remaining groups](#section-4)
- [5. Restoring a missing datum](#section-5)
- [6. Reproduce the result](#section-6)

<a id="section-1"></a>

## 1. The circuit model and the minimum

Three selector bits give an address $i$ from 0 to 7. The circuit receives eight independent data bits $`x_{0}`$ through $`x_{7}`$ and must output $`x_{i}`$. A binary tree of seven two-way switches does this in 21 gates. Can sharing signals across switches save one gate?

**Exactly 21 gates are necessary and sufficient.** Count fan-in-two AND and OR gates. Allow free wire inversions, constants, and arbitrary fan-out. In particular, the lower bound covers circuits in which the same intermediate result feeds several gates.

### 1.1 The 21-gate circuit

One two-way switch computes $(\neg a \land u) \lor (a \land v)$ with three gates. Switch among four pairs using the low address bit, between the resulting pairs using the middle bit, and between the last two values using the high bit. This uses $4\cdot 3+2\cdot 3+3=21$. The replay also checks a second construction that shares four address minterms. Each agrees with the target on all 2,048 input rows.

### 1.2 Why 20 fails

Fixing any one datum leaves a function requiring at least 18 gates. Fixing any two leaves a function requiring at least 16. In a putative 20-gate circuit these floors force a specific local wiring around every datum. After contracting that wiring, the only surviving candidates have two groups of three active data and a six-gate network on their signals.

The exhaustive catalogue contains 1,200 such wirings. For each one, changing a missing datum has to toggle all 64 rows at its selected address and no others. Two implementations check the permitted interventions. None of the 1,200 wirings can even restore one missing input in the required way.

The proof combines gate elimination with finite case enumeration. The archive includes the structural arguments, source code, all 1,200 records, expected counts and upper-bound controls. The last section gives commands for a short audit and for full regeneration.

<a id="section-2"></a>

## 2. What survives when data are fixed?

A cofactor fixes some data inputs to zero or one while all three selector bits remain free. The required lower bounds must hold for every choice of fixed addresses and values. Normalize the circuit to AND gates with possibly inverted inputs and output. Remove gates that make a constant or a signed copy of an available wire.

| Free data | Lower bound for every cofactor | Role in the proof |
| --- | --- | --- |
| Five | 13 | Forces the shape of a possible 15-gate six-data circuit. |
| Six | 16 | Forces a neutral private successor after a paired reader. |
| Seven | 18 | Forces a private reader and successor for each datum. |
| Eight | 20 before this last exclusion | The final argument excludes equality at 20. |

### 2.1 Computing the starting bounds

With two free data there are five input variables. Enumerate signed AND circuits through eight gates, allowing all target input permutations, input signs and output signs. The eight-gate layer has 1,200,765 live wirings and 486,356,960 final evaluations. The catalogue supplies the leaves of a deletion recurrence.

If a free datum has multiple direct readers, force its last reader in a topological ordering to a constant. All its readers simplify, and a consumer of its last reader simplifies too. This saves at least three gates. If each datum has one reader, any proper set $R$ of readers can be forced at its absorbing settings with a saving of at least $2\vert R\vert$ gates. Each reader has a path to the output avoiding the others. Pass a token down such paths. One arriving constant deletes the receiving gate. When two tokens meet, the receiving gate becomes constant and one token continues. The nonconstant output prevents two tokens from terminating there.

For other settings, fix the absorbing matches first, then save at least the one reader for each remaining fixed datum. The recurrence gives initial floors of 13, 15 and 17 for five, six and seven free data. Finite signed-circuit exclusions raise the latter two to 16 and 18. The archive also supplies tight witnesses. Fixing data 0, 2 and 7 to 1, 1 and 0 admits 13 gates. Fixing opposite data 3 and 4 to 1 and 0 admits 16. Adjacent data 6 and 7 fixed to zero also admit 16.

<a id="section-3"></a>

## 3. Forced wiring near a data input

Assume a $`20`$-gate circuit exists. The $\ge 18$ seven-data floor rules out a multiply read datum. The eight distinct reader gates have the form $`G_{i}=y_{i} \land W_{i}`$, with $`y_{i}=x_{i} \oplus d_{i}`$ and $`d_{i}`$ the setting forcing $`G_{i}`$ to zero. Each reader has an output path avoiding all other readers because its datum remains selectable when they are all forced to zero.

Forcing one reader can remove at most two gates. Its output has exactly one successor, reading $`\neg G_{i}`$. Two successors would both simplify. A positive occurrence of $`G_{i}`$ would make the successor constant and simplify one further gate. The restricted output must still select seven data.

If two readers meet, the shared gate computes $`B=\neg G_{i} \land \neg G_{j}`$. Forcing both readers removes three gates inside the pair. The $\ge 16$ six-data floor allows at most one further gate to disappear. Consequently the pair also has one successor, reading $B$ positively. Every other group input remains selectable.

### 3.1 Contract closed groups and expose bigger groups

Follow the original gate order. A singleton or pair meeting an independent carrier closes at the receiving gate. Its effect is to clamp the carrier when a guarded group member activates. If two ongoing groups meet, merge them. Stop growing a group when it first reaches size three or four. No interior group wire is accessible from outside the group. A closed group of $r$ data accounts for $2r$ gates. A stopped group accounts for $2r-1$.

At the setting $y=0$, closed groups pass their carrier and stopped groups have zero activation. With $k$ stopped groups this leaves $4+k$ raw gates. With $k=0$ or 1, enumerate every signed selector network and possible output, including wires used only as guards. A changed datum clamps one wire at a nonempty subset of its receiving sockets. Two changed data can require a nested pair of clamps, and either guard can read the other clamp when its physical wire permits. All 28 two-datum tests must pass together.

The zero-group branch covers 300,350 normalized selector circuits. The one-group branch covers 16,991,332. Neither has any surviving placement. Two stopped groups are required.

<a id="section-4"></a>

## 4. Enumerating the two remaining groups

Let the two stopped groups have sizes a and $b$ in {3,4}. Set the other $r=8-a-b$ data to their absorbing bits. Their closed groups remove $2r$ gates. The resulting circuit meets the known lower bound of $20-2r$. The two remaining groups account for $(2a-1)+(2b-1)$ gates. Subtracting leaves exactly six raw gates in all three cases.

Their formal inputs are the selectors and the two group activations $X$ and $Y$. The first group’s guards can depend only on the selectors and raw wires independent of both flags. The second group’s guards may also depend on the first flag. A raw gate that is constant or a signed copy of an earlier wire on these five independent formal inputs could be deleted in the original restricted circuit, contradicting its lower bound. Gates used only to supply guards remain in the enumeration.

Signed gates are normalized by naming primary inputs in order of first appearance and flipping each first sign to positive. All assignments of selector and flag roles and both flag phases are tried. Among gate orders take one with lexicographically least available unsigned fanin pairs. The search includes every output root and both chronological group orders. The five-input leaf census and deletion recurrence allow 134 baseline tables after all data have been set to their absorbing bits.

At baseline, the output change on toggling one flag, intersected with the signed guard’s true addresses, must be the singleton for its datum. For each compatible disjoint choice of address groups check cross-group pairs, then evaluate every surviving assignment on the complete restricted truth table.

| Group sizes | Address splits passing singleton tests | Wirings passing full evaluation |
| --- | --- | --- |
| 3 and 3 | 44,148 | 1,200 |
| 3 and 4 | 2,048 | 0 |
| 4 and 4 | 256 | 0 |

Across these three cases the run visits 313,693 unsigned topologies, 12,468,915 signed networks and 709,691,292 flag and root trials. The 1,200 records retain all raw edges and all guard identities. Several records may describe equivalent circuits. The exclusion uses coverage of the candidate wirings.

<a id="section-5"></a>

## 5. Restoring a missing datum

Consider a surviving 16-gate circuit with two triples. Mark the twelve input sockets of the six raw gates, the six individual guard sockets and the final output socket. The available physical wires are the three selectors, the two triple flags, the six raw outputs and a constant. Each reader and each intermediate two-data merge inside a triple has its unique successor within that triple.

Toggle one missing datum while the other stays at its absorbing value. If the missing data belong to one closed pair, the pair activates under just the toggled datum’s guard. If they belong to separate closed groups, the inactive group passes its signed carrier. In either case the intervention clamps one physical wire $v$ to a bit $t$, on a nonempty subset $S$ of its outgoing sockets, when a signed available guard $W$ is true.

To see why this list is complete, trace each branch after the original closing gate through the bypassed inactive operations. It ends at a raw input, a surviving guard or the output. A branch reaching an inactive guard has no effect. The changing datum’s own guard precedes its reader. After the bypasses it is a signed available wire. It cannot tap the private interior of a surviving triple or directly reread an existing datum.

Let $`I_{S}`$ be the change in the output table if the signal is inverted at exactly $S$. The change from a conditional clamp is

```math
I_{S} \land (v \oplus t) \land W.
```

At the missing address this must be one for every assignment of the six free data. At every other address it must be zero.

The checker tries every eligible $v$ and nonempty $S$, both $t$, and both signs of every available $W$. Admitting guards regardless of their raw order includes every legal guard. For each intervention it evaluates all 512 rows. All 1,200 records have zero individually restorable addresses. A separately implemented $`C`$# test also rules out simultaneous restoration for every record. Both implementations accept restoration of addresses 3 and 7 in the positive 21-gate control.

This eliminates the 3-and-3 case and completes the lower bound. The output identity compares full truth tables. Checking it only at the all-absorbing data assignment would leave candidates that a remaining free datum can distinguish.

<a id="section-6"></a>

## 6. Reproduce the result

### 6.1 Short audit with Python alone

Unpack the companion archive. From its root run `python -B multiplexer/mux-restore-singletons.py multiplexer/cofactors.bin`. It reads the catalogue as 1,200 records of 27 bytes, checks the selected data and fixed addresses for every record, and evaluates the socket tests. The reported distribution is [(0, 1200)]. Run the same checker with **known21** as its only argument to get the two restorable addresses [3, 7].

### 6.2 Regenerate the catalogue from gate lists

Run `python -B multiplexer/verify_exact.py`. This compiles the supplied $`C`$# code, rebuilds the five-input leaves and deletion profiles, replays the 19-gate and seven-data exclusions, proves the six-data floor, and runs the full 20-gate exclusion. It compares the final catalogue byte for byte and runs the acceptance controls. The longer run needs the .NET Framework $`C`$# compiler on Windows or mcs with Mono.

The source archive includes the full structural proofs in `multiplexer/mux-exact-proof.md` and the three prerequisite proofs beside it. Retaining the wiring identities in each record matters here. Two circuits with the same output may expose different wires when a missing datum is restored.

With just one datum fixed the exact value is still 18 or 19. A separate optional census rules out all 18-gate candidates having zero or one pair of data readers with a common successor. The remaining cases have two or three such pairs. The archive includes this proof and its separate replay.

### 6.3 Consequence for larger powers of two

Let $C(D)$ denote the minimum size of the same multiplexer model on $D$ data. In a circuit on $2D$ data, freeze the $D$ entries in one half one at a time. At each step force a last direct reader to a constant. At least that reader and a consumer disappear, or at least two direct readers disappear. Until these restrictions finish the other half has a selectable datum. The high selector is still essential and fixing it to the live half saves at least one more gate. The resulting function on the remaining inputs is the $`D`$-data multiplexer.

Thus $C(2D) \ge C(D)+2D+1$. Starting with $C(8)=21$ and summing gives

```math
C(D) \ge 2D+\log_{2}D+2
```

for every power of two $D\ge 8$. At $D=16$ the resulting lower bound is 38.

The exact count here concerns eight data and three selector inputs in the signed AND$`/`$OR model. Table 1 of Carmosino, Dang and Jackman gives context for asymptotic multiplexer bounds. [STACS 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2026.23).
