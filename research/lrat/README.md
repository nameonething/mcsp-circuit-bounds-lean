# Ten LRAT certificates for finite quadratic varieties

From this directory in a repository checkout, with Python 3.9 or later, Lake and the repository’s `leanprover/lean4:v4.36.0` toolchain installed, run

```sh
python -B replay.py
```

An independently unpacked copy can use `python -B replay.py --project-root PATH_TO_CHECKOUT`. The command checks the source and certificate digests, regenerates each DIMACS formula in a temporary directory, and invokes the repository’s `scripts/CheckMonographLRAT.lean` runner. The runner parses each formula and passes the recorded proof actions to Lean’s standard-library LRAT checker. The replay checks both polarities for each row below and compares clause counts and proof lengths with the archive. It needs no SAT solver.

| Certificate family | Truth word | Excluded counterexample | Clauses per color | LRAT actions for colors 0, 1 |
| --- | --- | --- | ---: | ---: |
| `four-disperse` | `0x017F` | A monochromatic common zero set of at least 8 points for four equations on four bits | 1,139 | 124, 392 |
| `five-disperse` | `0xBEA56C44` | A monochromatic common zero set of at least 14 points for five equations on five bits | 3,092 | 3,812, 2,391 |
| `five-count-two` | `0xBEA56C44` | A common zero set of at least 15 points with fewer than two points of one color, for five equations on five bits | 3,092 | 14,818, 14,939 |
| `relations` | `0xC2F161C47ADF83B0` | A monochromatic collection of at least 24 points obeying the generated three-dimensional affine-cube closure constraints | 1,399 | 13,366, 15,233 |
| `one-exception` | `0xC2F161C47ADF83B0` | A collection of at least 26 points with at most one minority-color point obeying the generated cube constraints | 4,192 | 26,831, 28,204 |

The first three families encode coefficients of unrestricted Boolean quadratics. A system with fewer than the indicated number can be padded by zero equations. Explicit systems immediately below the three displayed thresholds give the respective zero/one counts `(7, 0)`, `(13, 0)`, `(13, 1)`. The replay evaluates these witnesses directly. For the six-bit families the mathematical bridge uses a third difference. The XOR of the values of any degree-at-most-two polynomial over the eight points of an affine three-cube is zero, so seven common zeros force the eighth. The generator verifies the identity on all quadratic monomial coordinates of each cube used by the clauses. In the one-exception formulation a six-majority/two-minority cube also contributes the implication in which six majority vertices and one minority vertex force the other minority vertex.

The original certificate payloads and three generator files come from `Vertex-cover-proofs-and-checks.zip`, SHA-256 `1060ff09546ae3982daba716ff57564ec2e6bf8295bff9dca0050a4477943e20`. The archive describes the finite examples in `round7/quadratic/QuadraticFrontier.md` and `round7/sixbit/CubeCertificates.md`. `SOURCES.tsv` gives the original archive member and SHA-256 for each copied file. The integrated Lean runner reproduces `round7/quadratic/CheckLRAT.lean`, canonical LF SHA-256 `54ef115b269ef78de5caedcf548fef0d53c570ad71904e6104c10a096cb04682`. `SHA256SUMS` hashes the present package, excluding the manifest itself. Text uses UTF-8 with LF line endings. The certificates are stored byte for byte.
