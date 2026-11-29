# Multiplexers, graph masks and circuit evidence

 Unpack the archive and run

```sh
python -B verify.py
```

Python 3.10 or later suffices. The eight checks use only the standard library. The default multiplexer verification rebuilds the five-input census through seven gates and reruns the deletion recurrence. This proves a lower bound of 19.

For the 20-gate lower bound, also run

```sh
python -B multiplexer/extended/verify_twenty.py
```

This compiles the six supplied C# sources and rebuilds the five-input census through eight gates. It compares the result table, computes all absorbing profiles, checks each of the three possible size-19 structures, and runs two positive controls of size 21. It also checks the four possible size-17 structures after one datum is fixed and tests the corresponding size-19 controls. The two full upper-bound circuits are separately evaluated on all 2,048 input rows each. Generated files go to a temporary directory. The script recognizes the standard .NET Framework C# compiler on Windows and mcs with mono. The structural proofs are in multiplexer/twenty-gate-lower-bound.md and multiplexer/seven-free-data.md. Their C# sources are in multiplexer/extended.

The graph mask checkers compare modular blocks, cancelled rational lifts, bounded norm equations and field power sums with direct evaluation. The asymptotic graph upper bounds use the lattice and nonuniform factoring proofs in the report and the graph_masks directory. The proof of the cutwidth constant used in the final individual-table rank test is external and cited in the PDF.

Extended proofs cover the symmetry obstruction, input access and fixed sketches, the selection of a full-budget quadratic key and affine projections of leaves. The numerical support thresholds on 24 variables are analytical guarantees. The exhaustive field-key experiment uses the smaller instance named in the note.

Optional six-input De Morgan census and manual five-input run

The extended subdirectory includes the full source and result tables. From that subdirectory run export_five.py, compile MuxThree.cs as an optimized executable using a C# compiler, then run the following arguments on the executable.

```sh
two_recomputed.tsv 8 five.bin
three_recomputed.tsv 9
```

The main five-input search has 39 target orbits, including the independent four-data cofactor. The six-input search has 30 target classes and tests every fully live circuit through nine gates up to the stated symmetries. Compare the resulting files with mux_two_eight.tsv and mux_three_nine.tsv. The final size field is capped at one above the corresponding search limit. Larger unmatched costs are lower bounds. No executable binaries are included.
