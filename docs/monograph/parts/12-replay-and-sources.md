<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Open proof obligations](11-open-problems.md) · [Contents](../README.md) · [Verification ledger](../verification.md)

<!-- navigation:end -->

<a id="verification"></a>

# Verification, sources and executable replay

The historical source revision and replay instructions below refer to Parts 1–8. The supplied master had SHA-256 `63a81f0f924c95331462697eb29ea97c01134e8e8424246a9b4f942079c295f3`. This repository edition preserves all 76 embedded file names, contents, and SHA-256 digests. It retains attachment citation labels and omits their account-specific destinations. The pages of this edition are its source text, and the 76 files are held on the [source pages](../README.md#embedded-sources-and-certificates). [Original source manifest](../../../research/embedded-sources.sha256) · [Current verification commands](../verification.md)

**Public sources.** The main project revision is `1c384431ff03f7da04b871dcadd7f33128e42f59`. The repository history was later rewritten without changing any file. The revisions cited in this volume as `0d4bc408`, `bcd11d60` and `1c384431` are published on `main` as `4d54920b`, `8d84d222` and `394c54ac`, each with an identical file tree, and the links to this repository use the published commits. The last joshlf/pnp revision examined is `84a0f269c2c8dd85e2f3df202723f4263c7c32e0`. Its manifest and build-log claims are distinguished from local compilation in the repository audit. Other research groups’ theorems are attributed at the point of use. The supplied Revision 5 is reproduced as a source chapter. The attached record plan identifies proposed arguments. The affine chapter records the results obtained by testing those arguments. [MCSP repository](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/394c54ac464d51823a5c2a801081b895d94c9444) · [Proof-complexity repository](https://github.com/joshlf/pnp/tree/84a0f269c2c8dd85e2f3df202723f4263c7c32e0) · [Record analysis](07-affine-record.md#record-affine-record-attempt)

**Kernel verification.** The source-only rank-two replay builds the pinned dependency modules and the specialized weighted induction, verifies the audited declaration types and checks the polar identity. The main declarations use subsets of `propext`, `Classical.choice` and `Quot.sound`. The standalone leaf-mass, census and potential files compile on Lean 4.36.0. The census and leaf-mass theorems concern the finite logical and counting steps in the record and extractor proofs. The asymptotic extractors, analytical bounds, SAT selectors and conditional Karp theorem are mathematical proofs. The full public joshlf/pnp tree is represented here by source and manifest checks and its upstream build record.

**Kernel checks of the finite transfer steps.** The Veronese file exhibits inverse maps on each color and checks its equation budget. The proof-address file verifies all tags of the emitted table, the decoder on specified rows, and the two-default agreement bound on every finite rational distribution. The affine-cover file checks the rank-two product-clause identity, the pointwise multiplicity after any number of clauses, the translation involution laws, and the integer-scaled weighted bounds. These individual verifications use subsets of `propext` and `Quot.sound`. The geometric classification, asymptotic probability estimates, uniform extractors and conditional complexity implications use their mathematical proofs. [Veronese transfer](../sources/rounds-9-12.md#src-round10-veronesetransfer-lean) · [Proof decoder](../sources/rounds-9-12.md#src-round11-ordinary-guardprojection-lean) · [Affine-cover identities](../sources/rounds-9-12.md#src-round11-geometry-fractionalaffine-lean)

**Finite evidence.** The driver checks the two weighted-swap pairs, equality gadgets, field-curve counts, the Sidon lift, block rectangles, witness isolation and common-coin selection. It recomputes the five-input orbit classification from its representative data and the six-input thresholds from independent linear-algebra certificates. The historical Lean LRAT traces are documented in their chapters. The rerun in this edition uses the independent arithmetic and linear-algebra verifiers for those finite claims. A finite check carries no uniformity conclusion for other arities.

**Scope of the edition.** The chapters incorporate the seven earlier proof-source collections, both subsequent Markdown collections, the supplied monograph, the weighted-swap note and the completed investigations of record selection, partial-table completion and quadratic extraction. Repeated versions have a common entry. Later proofs give stronger hypotheses or stronger conclusions where indicated.

### Verification record for this edition

| Check | Reproduced result |
|---|---|
| Five-input symmetry and optimality | The input-affine and output-complement action has 206 orbits. Exactly 63,662,592 five-input tables achieve both optimal thresholds 14 and 15. |
| Independent six-input certificates | Requiring one point of each color gives sharp threshold 24. Requiring two gives 26, for the word `0xc2f161c47adf83b0`. The check exhausts the stated linear-algebra cases. |
| Ordered two-biclique writer | Packed supports agree in the $`K_6`$ pair. The second verifier tests 8,190 local pair cases, the two opposite SAT directions, and canonical examples with 1,746 distinct clauses per formula. |
| Field construction and lifted equations | All 65,280 nonconstant two-word affine curves over $`\mathbb F_{16}`$ were checked. The Sidon checker compares all 65,025 pairs of flat sources on an eight-point universe and all 248 distinct three-variable quadratic zero sets with their lifts. |
| Record compiler | All 255 nonempty three-bit witness sets admit the tested isolation bound. All 128 adaptive-query cases and 10,000 biased four-by-four tables pass, including 384 tables requiring more than one coin tape for exact agreement on all four addresses. |
| Rank-two and bounded-rank geometry | Exact rational covers on 8,401 systems. Separate checks classify 2,200 quadrics and test every four-bit affine flat and all 1,225 ordered pairs of two-spaces against all 256 linear maps in the cross-polar calculation. |
| Multiplicative complexity | All 64,008 sampled-choice certificates in 252 finite circuit and marked-gate cases satisfy the pointwise coverage and error-count identities. |
| Certified rows and records | The checks include 6,560 guarded partial tables, 2,172 finite-layer rank profiles, 125 perfect-privacy share specifications, 15,625 graph-and-rule assignments and 65,536 masked range decisions. |
| Seed-dependent record predictions | All 1,048,576 two-endpoint table and pad combinations were checked. A separate masked-share verifier tested 16,384 cube-face bounds and 796 exact predictor identities with overlapping seed coordinates. |
| Pooled key memory | 1,811 address-plane and length cases distinguish all packed locations. The finite verifier checks 196,608 masked reconstructions, including out-of-range raw addresses and key lengths between powers of two. |
| Choosing advice for a whole input length | The checker tests 442,368 advice tuples over 1,728 finite source families. Its largest observed failure count is 46 of 256 tuples, below the simultaneous bound of 48. |
| A shared quadratic-extractor key | 2,048 evaluations agree with direct coefficient expansion. The finite checker tests all 255 nonempty coefficient parities and the evaluation ranks on 14,811 four-input subsets of power-of-two size. |
| Entropy and witness-dependent circuits | The verifier checks 384 common-address memories, 163 preimage-hitting bounds, 125 finite group instances, 512 binary matrices, and 2,096 bounds on the probability that two outputs agree. |
| Lean 4.36.0 | The specialized weighted induction and Hamming theorem rebuild against nine pinned upstream modules. Nine standalone files check leaf mass, block censuses, potential inequalities, anchor recovery, cutoff identities, the color-preserving lift, the proof-address decoder, affine-cover identities and the telescoping prediction bound. [Seed-dependent identity](../sources/rounds-9-12.md#src-round11-records-maskinfluence-lean) |
| Artifact integrity | A one-file copy of the monograph contains the source texts for the driver and its data. Each extraction checks the file count, relative path and SHA-256 digest. |

The table counts below are recorded at the scopes indicated. The first two tables describe the earlier finite and Lean checks. The current edition also contains fresh reproductions from the embedded files, documented in the verification record above.

| Computation | Coverage |
|---|---|
| One-read rank and set cover | All 99,134 routings in 297 labelled systems, including reads into another key layer. Ranks are independently computed by binary Gaussian elimination. Both decoders and the complete side-table fibers are checked on 1,216 raw keys. |
| Varieties versus polynomial sources | Exhaustive small-subset XOR comparisons through a 64-point example, with 679,121 distinct sums of at most four points. On eight points, all 6,435 possible eight-output multisets are checked for quadratic cube parity. |
| Structured quadratic varieties | 7,818 nonempty systems, restricted rank counts, all subsets of an eight-point grid and explicit graphs without affine planes. The separate reachable-leaf checker covers zero paths through five product blocks and 340 signed equation lists. |
| Quadratic interaction graphs | 2,196 affine and quadratic tables through four inputs, with 1,540 matching upper bounds within the enumerated gate range. The constructive comparison checker tests 1,280 cases and finds the unique mismatch on a 128-input signed conjunction. |
| Linear queries | All 40,320 permutations of three-bit memory, another 40,320 one-erasure labelings, all 20,160 linear bases in dimension four, and the stated small erasure obstructions. |
| Previous six-bit case | Independent rank and subset enumeration produces the exact 24- and 26-point thresholds. The two JSON files give checked examples and the results of the intermediate optimizations. |

| Check | Scope |
|---|---|
| Independent sections | 5,304 packing configurations, 17,524 recovered positions crossing a memory-word boundary, 828 actual gate-built memories and 6,048 full-word comparisons. All 4,096 three-column affine maps have the predicted uniform fibers. |
| Sidon incidence | Every first support of size 4 in the 64-element test group, up to translation, with an optimal second support. There are 39,711 first supports containing zero. The largest probability of hitting the eight-point graph is 12/16. |
| Tagged tables | 81 padded graph pairs. All 7,232 short key assignments passed, giving 197,120 compared rows per layout. The three-gate versus five-gate example and both orientations of 227 sparse matrices were checked separately. |
| Bilinear graph tables | All 253 connected labeled matrices with one to three vertices per side, including 28 row/column permutation classes, agreed with a separate full-basis search through the essential input count. |
| Linear separators | 900 ordered-threshold tests on 300 small systems. The program checks both path and tree decompositions. It also evaluates the leaf recurrence by integer arithmetic for 2,201 potentials. |
| Residual circuits | Both output fibers of 201 circuits and 729 projected rectangles, including 122 with both factors nontrivial. |
| One-sided counts | All 6,561 subset certificates in the finite comparison and all 1,024 two-address adaptive transcript assignments. The latter yielded 324 feasible pairs and 64 exact pairs. |
| One-bit generators | All 4,096 maps from four seeds to eight possible outputs and all 32,768 nondeterministic census decisions. |
| Affine record attempt | The first and revised weight estimates give $3.5$ and $4$ respectively. The basic trace checker validates tight steps through 12 inputs, including every affine four-flat in its six-input fixture. The masked cases have 10 and 12 inputs. The standalone potential arithmetic compiles with Lean 4.36.0. |
| Upstream Git manifests | 495/495 proof-input entries at 0ed88338 and 492/492 at 4848bcdd. The separate release inventory has 26 previously present mismatches on non-proof files. The optional command reads pinned Git objects. [Earlier audit](08-joshlf-pnp/page-1.md#pnp-pnp-update) |

The following driver uses Python 3.10 or later and the standard library. Save it as `replay.py`. It reads a one-file copy of the monograph, which `python scripts/check_monograph.py --write-single-file Levin-MCSP-Master-Monograph.md` builds at the repository root. The default checks run in a temporary directory. The extract command writes to a new directory chosen by the reader. Running the external-repository checks requires the named pinned Git objects or source tree.

~~~console
python replay.py Levin-MCSP-Master-Monograph.md --only latest
python replay.py Levin-MCSP-Master-Monograph.md
python replay.py Levin-MCSP-Master-Monograph.md --only lean
python replay.py Levin-MCSP-Master-Monograph.md --only rank --checkout PATH_TO_MCSP_PIN
python replay.py Levin-MCSP-Master-Monograph.md --only manifest --checkout PATH_TO_PNP_GIT
python replay.py Levin-MCSP-Master-Monograph.md --only extract --directory NEW_DIRECTORY
~~~

The rank-two replay uses revision `1c384431ff03f7da04b871dcadd7f33128e42f59` and the installed Lean 4.36.0 toolchain. The manifest replay requires `4848bcdd`, `0ed88338`, `ad66f533` and `84a0f269` from joshlf/pnp. The early stage-specific command lines quoted in the proof chapters document the original experiments. The driver here reproduces the checks bundled in this volume.


<a id="replay-driver"></a>

### Replay driver

~~~~python
"""Replay the self-contained checks embedded in the master monograph."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def unpack(book, root):
    text = book.read_text(encoding="utf-8")
    pattern = r"^<!-- master-source (\S+) ([a-f0-9]{64}) -->\n~~~~~~~[a-z0-9]+\n(.*?)^~~~~~~~$"
    matches = re.findall(pattern, text, re.M | re.S)
    count = int(re.search(r"<!-- master-source-count (\d+) -->", text).group(1))
    if len(matches) != count:
        raise ValueError("Source count mismatch")
    extracted = set()
    for name, digest, body in matches:
        parts = PurePosixPath(name)
        if name in extracted or parts.is_absolute() or ".." in parts.parts or "\\" in name or ":" in name:
            raise ValueError(name)
        data = body.encode("utf-8")
        if sha256(data).hexdigest() != digest:
            raise ValueError("Digest mismatch for " + name)
        path = root.joinpath(*parts.parts)
        if not path.resolve().is_relative_to(root.resolve()):
            raise ValueError(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        extracted.add(name)
    print(f"Verified {len(extracted)} embedded files.", flush=True)


CHECKS = (
    "round12/records/check_global_seed.py","round12/ordinary/check_canonical_columns.py",
    "round12/extractor/check_implicit_seed.py",
    "round11/records/check_image_completions.py","round11/ordinary/check_certified_rows.py",
    "round11/ordinary/check_share_exposure.py","round11/extractor/check_fractional_cover.py",
    "round11/extractor/check_and_interpolation.py","round11/geometry/check_affine_threshold.py",
    "round11/records/check_seed_dependent.py","round11/ordinary/check_hybrid_assignment.py",
    "round11/ordinary/check_pooled_lookup.py",
    "round10/weighted_swap.py", "round10/ordinary/check_dual_swap.py",
    "round10/extractor/check_field_curves.py", "round10/extractor/check_block_combiners.py",
    "round10/records/check_isolation_and_coins.py","round10/extractor/check_sidon_patch.py",
    "initial/check_denominator.py", "initial/check_writer_rigidity.py",
    "one_read/one_read_cover.py", "source_limit/source_limit.py",
    "quadratic/check_quadratic_graphs.py", "quadratic/check_reachable_leaf.py",
    "alternative/check_quadratic_graphs.py", "alternative/check_read_once_witness.py",
    "lift/check_linear_interface.py", "sixbit/sixbit_closure.py", "sixbit/sixbit_robust.py",
    "round9/layers/check_layers.py", "round9/layers/check_sidon.py",
    "round9/ordinary/check_paired_tables.py", "round9/ordinary/check_bilinear.py",
    "round9/extractor/check_width.py", "round9/extractor/check_residual_circuit.py",
    "round9/records/check_census.py", "round9/records/check_demibit.py",
    "round4/record_attempt/check_measure_rows.py", "round4/record_attempt/check_tight_circuit.py",
    "round4/record_attempt/check_masked_tight.py",
    "round6/canonical/check_canonical_orbit.py", "round7/capacity/check_capacity.py",
    "round7/quadratic/check_quadratic.py",
    "round4/disperser/check_five_bit_optima.py", "round4/disperser/check_five_bit_symmetry.py",
)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("monograph", type=Path)
    cli.add_argument("--only", choices=("latest", "finite", "lean", "rank", "manifest", "extract"), default="finite")
    cli.add_argument("--checkout", type=Path, help="local checkout for rank or manifest replay")
    cli.add_argument("--directory", type=Path, help="new directory for extraction only")
    args = cli.parse_args()
    if args.only=="extract":
        if not args.directory:
            cli.error("--directory is required for extract")
        args.directory.mkdir(parents=True, exist_ok=False)
        unpack(args.monograph, args.directory)
        return
    if args.only in ("rank","manifest") and not args.checkout:
        cli.error("--checkout is required")
    checkout = str(args.checkout.resolve()) if args.checkout else ""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        unpack(args.monograph,root)
        python = [sys.executable, "-X", "utf8", "-B"]
        if args.only in ("finite","latest"):
            scripts = CHECKS if args.only == "finite" else tuple(s for s in CHECKS if s.startswith("round12/"))
            for script in scripts:
                subprocess.run(python+[script], cwd=root, check=True)
        elif args.only == "lean":
            for name in ("round9/lean/SpoiledLeafMass.lean","round9/censuslean/Census.lean",
                         "round4/record_attempt/PotentialBounds.lean","round5/records/AnchorRecovery.lean",
                         "round6/algebra/CutoffAlgebra.lean","round10/VeroneseTransfer.lean",
                         "round11/ordinary/GuardProjection.lean","round11/geometry/FractionalAffine.lean",
                         "round11/records/MaskInfluence.lean"):
                subprocess.run(["lean","+leanprover/lean4:v4.36.0","-DwarningAsError=true",name], cwd=root, check=True)
        elif args.only == "rank":
            subprocess.run(python+["ranklean/replay_rank_two.py",checkout],cwd=root,check=True)
        else:
            subprocess.run(python+["round9/pnp/check_pnp_pin.py",checkout],cwd=root,check=True)
            script = ("from check_pnp_pin import check\n"
                      "import sys\n"
                      "for commit in ('ad66f533be32f7469cd7b8918bb8a21591f101ea', "
                      "'84a0f269c2c8dd85e2f3df202723f4263c7c32e0'):\n"
                      "    m = check(sys.argv[1], commit)\n"
                      "    assert len(m) == 26\n"
                      "    assert sum(x.startswith('docs/') for x in m) == 4\n"
                      "    assert sum(x.startswith('source/') for x in m) == 22")
            subprocess.run(python+["-c",script,checkout],cwd=root/"round9/pnp",check=True)


if __name__ == "__main__":
    main()
~~~~

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Open proof obligations](11-open-problems.md) · [Contents](../README.md) · [Verification ledger](../verification.md)

<!-- navigation:end -->
