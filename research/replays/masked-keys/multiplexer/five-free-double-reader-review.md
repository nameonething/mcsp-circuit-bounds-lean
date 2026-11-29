# The five-free cofactor classification

Among the 448 five-free cofactors of the eight-data multiplexer, 96 have size 13. The remaining 352 have size at least 14. The signed-AND model allows free wire inversions, constants and unrestricted fan-out.

The seven-free proof already covers a thirteen-gate five-free circuit in which every datum has one direct reader. Absorbing any unique reader with multiple successors or a unique nonneutral successor would leave a ten-gate four-free cofactor. Such a circuit cannot be restored with the necessary three-gate intervention, as checked on all 72 four-free anchors. Thus, in the single-reader case every direct reader is regular. The regular catalogue contains 309 actual five-free circuits.

Suppose a thirteen-gate circuit has a multiply read datum. Choose its last direct reader in a topological order and fix the datum at that reader's absorbing setting. Every direct reader and a consumer of the last one disappear. Ten gates must remain because the four-free minimum is at least ten. Thus there are exactly two direct readers, an earlier $`X`$ and a later $`Z`$, and $`Z`$ has one successor $`H`$. Normalize the new datum to $`y`$ so it is zero at the chosen setting. Write $`Z=yV`$. Gate $`H`$ must read $`\neg Z`$. A positive reading would make $`H`$ constant, simplify another gate or leave a constant output. The output at fixed $`y`$ remains selectable.

If $`X=yU`$ has the same input phase, its baseline is zero. Every successor of $`X`$ must therefore be among $`Z,H`$. If $`H`$ consumes $`X`$, then both inputs to $`H`$ are fixed at baseline and a fourth gate must disappear. Thus $`X`$ feeds only $`Z`$. The expressions $`yX=X`$ and $`y\neg X=y\neg U`$ both permit a gate to be removed from the original circuit. The two direct readers must have opposite phases.

Write $`X=\neg y\,U`$, $`Z=yV`$, and $`H=\neg Z\,W`$. At $`y=0`$, $`X`$ passes $`U`$, $`Z`$ is zero, and $`H`$ passes $`W`$. At $`y=1`$, the earlier reader pins all its outgoing uses. In the four-free cofactor this is a fixed value at a subset of the sockets of one physical wire. The later reader then conditionally clamps a second such subset under the value of $`V`$ after the first intervention. If $`V`$ directly reads the signed $`X`$, its new value is constant. Otherwise it is a signed wire of the circuit evaluated with the first intervention in place. A first cut may be empty if it is visible only to the new guard. On overlapping cuts the later clamp takes priority. This includes the case in which $`H`$ uses $`X`$ as its carrier.

The native checker allows both empty cuts, all ordered pairs of socket subsets, either clamp polarity, and both signs of every physical guard value after the first intervention. It even admits guards downstream of the second cut, interpreting their first-intervention truth table as an external control. This covers every genuine acyclic circuit. It directly recomputes the entire modified truth table and asks whether its difference from the original is the full 16-row slab of a missing address. The two 64-bit blocks represent all 128 cofactor input rows.

~~~
csc /nologo /optimize+ MuxDoubleReader.cs
MuxDoubleReader.exe four0.txt four1.txt four2.txt
python mux-double-reader-control.py overlap.txt
MuxDoubleReader.exe control overlap.txt
python mux-regular-orbits.py five0.txt five1.txt five2.txt
~~~

The input catalogues are the ordinary gate lists described in mux-seven-19-proof.md. The native run visits 72 circuits, 323,208 ordered cut pairs, and 14,221,152 guarded whole-table simulations. All restored-address counts are zero. The Python control builds a three-gate switch that uses the restored datum in opposite phases. Its first and second interventions both change the table, their cuts coincide at the output, and the explicit enlarged circuit verifies on 256 rows.

Thus the regular catalogue is exhaustive at size 13. Under the address cube's coordinate permutations and translations and simultaneous output/data complementation, its two orbit representatives are $`(P,B)=(31,0)`$ and $`(61,2)`$, where $`P`$ is the free-address mask and $`B`$ the fixed-one mask. Both have orbit size 48. The representatives respectively have free sets $`\{0,1,2,3,4\}`$ and $`\{0,2,3,4,5\}`$. In the former case all fixed entries are zero. In the latter case address 1 is fixed to one and addresses 6 and 7 to zero. The prior global five-free lower bound 13 and the recorded witnesses establish equality on every member of these two orbits.
