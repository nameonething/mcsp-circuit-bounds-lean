# Two tests that would reach an unrestricted cutoff

## Exact ordinary sizes as short negative certificates

Seek a polynomial-time map from SAT to the admissible graphs such that satisfiability is equivalent to the graph YES condition. Require that on every NO output the exact ordinary circuit size of its explicit writer table has a polynomially long certificate accepted by a polynomial-time verifier. The verifier must be sound about the claimed minimum on all graph outputs. It may use a small circuit for the upper bound and a lower certificate that reaches the same integer.

Under these conditions, a polynomial-time cutoff for the writer puts UNSAT in NP. Given a source formula, compute the graph and its cutoff s, then check the exact-size certificate and the strict inequality C(H)>s. Every unsatisfiable input can pass. On a satisfiable input a correct cutoff has C(H)≤s, so a sound certificate cannot pass. Under NP≠coNP the proposed certificate family would rule out the unrestricted cutoff. It can therefore be enough to verify the size with help on the negative side, even if computing it deterministically is difficult. A one-gate shortfall in a negative certificate can matter because a correct writer is allowed to return C(H)−1.

## Equal circuit minima on opposite graph answers

Suppose two admissible same-order graph polynomials obey P_{H'}(X)=P_H(X+c) in the public binary field. Translation complements selected input-coordinate bits and is reversible. In the full binary gate basis their nontrivial scalar tables have exactly the same minimum. If exactly one graph is YES, their correct cutoffs are in strict order, the YES cutoff being larger. A polynomial-time construction encoding the answer bit of a hard complementary promise in NP∩coNP into the orientation of such pairs would decide that promise with two unrestricted cutoff calls. Any hardness conclusion depends on the chosen promise and assumption.

Test graph feasibility first, for example with c=1. The new constant coefficient would be P_H(1), the coordinatewise XOR of the plus-one codes of all old cubic vertices, since each code occurs its degree many times. It must be a legal first neighbor code. The other binomially transformed coefficients must likewise decode to sorted reciprocal rows of a connected double subdivision. Finding even one opposite-answer admissible pair, or an invariant forbidding one, would address this structural question. A polynomial family carrying a hard bit is a further requirement. Neither problem is resolved by the query lower bounds.
