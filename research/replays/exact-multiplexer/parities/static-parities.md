# Cost of a single static proof when verification uses few randomized parities

Fix \(s=n^2\) and the full binary Boolean basis. A prover who knows the table gives an \(L\)-bit message *before* any verifier randomness is revealed. A verifier may then make at most \(k\) adaptive binary parity queries, with arbitrary additional computation. Each hard table has a fixed message accepted with probability at least \(c\). Each easy table is accepted with probability at most \(0<e<c\) for every fixed message. Messages can be padded to a common length. This is a one-message, private-randomness proof model.

## Amplify the same message

Write \(r=s\log_2s\). For every fixed \(\alpha<1\) and \(d=\lfloor\alpha r\rfloor\), the construction in adaptive-parities.md gives one distribution \(\mu\) on easy tables under which every affine flat of codimension at most \(d\) receives at least \(p\) times its uniform measure, for an absolute \(p>0\) and all large \(n\). Fix the message and all verifier coins. An adaptive transcript is a flat, so any union of accepting transcripts for a depth-\(d\) test inherits this domination.

For \(k\ge1\) take \(R=\lfloor d/k\rfloor\) independent repetitions using the *same* message and accept only when they all pass. The total depth is at most \(d\). Choose the message itself uniformly and independently of the table. On a uniform table the probability of all-pass is at least \((1-o(1))2^{-L}c^R\): almost all tables are hard, and at least one fixed message attains the required completeness for each. On an easy table every message has probability at most \(e^R\) of all-pass. After averaging the independent messages and coins the domination implies

\[
        e^R\ \ge\ p(1-o(1))\,2^{-L}c^R,\qquad
        L\ \ge\ \left\lfloor\frac{\lfloor\alpha r\rfloor}{k}\right\rfloor
                     \log_2(c/e)-O(1).
\]

Variable-length proof counting changes the lower bound by at most one bit. If \(e=0,\ c>0,\ 1\le k\le d\), the same all-pass argument gives a contradiction directly for any finite \(L\). With perfect completeness, any fixed \(k\) and \(e=2^{-k}\), this gives \(L\ge(1-o(1))r\), by letting \(\alpha\) approach one. For \(k=2,\ c=1,\ e=1/3\) it gives \(L\ge(\tfrac12\log_2 3-o(1))r\).

## Match the leading constant at error \(2^{-k}\)

There is a uniform unbounded-computation verifier and, equivalently for information cost, a nonuniform verifier with a polynomial-in-\(2^n\)-size fixed table of field points. Put \(N=2^n\) and choose a binary field with degree \(m\) so that \(2^m>4N|E_s|\), using the compact upper bound on \(|E_s|\) if desired. Then \(m\le(1+o(1))r\). For any particular hard table \(T\), at most a quarter of field elements \(a\) have \(P_T(a)=P_F(a)\) for some easy \(F\), where \(P_V(Z)=\sum_{x<N}V(x)Z^x\).

Choose \(N+1\) field points independently. A fixed hard table misses all separating points with probability at most \(4^{-(N+1)}\). Union over the at most \(2^N\) hard tables: some *fixed common list* works for every one. Its index takes at most \(n+1\) bits. The list depends only on \(n,s\). It can be chosen as the lexicographically first winning list by finite exhaustive search, or stored as \(O(Nm)\) public advice bits.

The proof consists of a list index \(i\) and \(v=P_T(a_i)\). The verifier checks that \(i\) is valid and \(v\) is outside the range of easy fingerprints at this point. Then it chooses \(k\) independent uniform binary linear functionals on the field, and compares each coordinate of \(v\) with the corresponding table parity of \(P_T(a_i)\). Completeness is perfect. For an easy input any surviving static claim has \(v\ne P_T(a_i)\), hence all \(k\) checks pass with probability exactly \(2^{-k}\). The message length is at most \(m+n+1=(1+o(1))r\). Together with the lower bound this determines the optimal number of proof bits to leading order for **every fixed \(k\ge1\) at soundness \(2^{-k}\)**.

In particular, at two table queries and soundness \(1/4\), the optimal one-message proof has \((1+o(1))s\log_2 s\) bits when verifier computation is unrestricted. Given the public list, the upper bound still uses \(2^{O(s\log s)}\operatorname{poly}(N)\) time to check that no easy circuit has a given value. The existence and enumeration argument for a common list provides no polynomial-time uniform preprocessing guarantee. This result charges proof length and table access. Efficient deterministic static verification of ordinary circuit hardness remains open.
