# Records, quadratic sources and partial completions

Unpack the archive and run the checks with Python 3.10 or later.

```sh
python -B replay_all.py
```

The checks require only the Python standard library. The additive examples, quadratic varieties, sparse-oracle transcripts, partial-table amplifier, read-once rectangle partitions and 24-bit circuit have separate scripts. The proof files give the full arguments for the quadratic, oracle and partial-table results. The two accompanying reports contain the code-membership proofs and the cutwidth transfer.

golay/golay_membership.json contains the ordinary two-input gate list. Input wires are numbered 0 through 23, and gate outputs start at 24 in order. For a negative wire number use the complement of the wire with number ~i. The last gate is the output. The verifier regenerates the list from the smaller encoder certificate and compares every row with polynomial encoding.

From this directory, `python -B ../code-membership/code_membership.py` runs the companion [code-membership checks](../code-membership/code_membership.py), including the code-size criteria and the 47-gate lower bound. The large numerical cutwidth certificates described in the cited McGuire-Schlesinger-Williams repository are external to this finite replay.
