# Exact ordinary gate count of the endpoint-index table

The total endpoint-index table has minimum size
```math
\boxed{C(T_{r_L,r_R})=2r_L+2r_R+3\qquad(r_L,r_R\ge2).}
```
This determines the previously open additive constant. The same total table occurs on the two feasibility sides of the earlier rank-one construction at matching dimensions. The result concerns ordinary Boolean circuits with arbitrary two-input gates, unrestricted fanout, free constants, and free complementation.

## The circuit and its eight-input core

Four indices $`i,j,k,l`$ name endpoints. The first two have width $`r_L`$, the others width $`r_R`$. With arithmetic in $`\mathbb F_2`$, let $`A_t=[i=t]+[j=t]`$ and $`B_t=[k=t]+[l=t]`$. The three-one block gives
```math
T=A_0B_0+A_0B_1+A_1B_0
=(A_0+A_1)(B_0+B_1)+A_1B_1.
```
All binary strings are legal table addresses. At two bits per field let $`h_u,x_u`$ be the high and low bits of endpoint $`u`$. Four gates compute $`z_u=x_u\land\neg h_u=[u=1]`$. Four XORs give $`h_i+h_j=A_0+A_1`$, $`h_k+h_l=B_0+B_1`$, $`z_i+z_j=A_1`$, and $`z_k+z_l=B_1`$. Two ANDs and a final XOR compute $`T`$, for eleven gates. All eight inputs are essential; the replay also verifies this directly.

At a larger width each endpoint contributes through its low bit and the conjunction of the negations of its high bits. Splitting an essential coordinate into the AND of two fresh literals adds exactly one gate. One gate gives the substitution upper bound. Conversely, set one fresh literal to its transmitting value. Its essentiality guarantees a direct reader, which reduces to a unary function or a constant and can be removed for free. This gives the reverse bound. Consequently every increase of one input bit costs exactly one additional gate, so only the two-bit core needs a lower bound.

## Exhausting ten gates

Choose a minimum circuit and keep only the ancestors of its output. Constant gates, effective unary gates and gates reading the same wire twice can be suppressed. Up to a free output complement, the remaining two-input functions are XOR and the four indicators of a single corner of the two-bit cube. Downstream gates can absorb each chosen complement. Every gate has two distinct operands and each of the eight primary inputs is used.

Follow a topological order. The current signals consist of primaries and completed gates with a use still outstanding. Initially there are $`a=8`$. At the next gate, take two of them. Each operand either makes its last use or remains available for a later reader. If $`c\in\{0,1,2\}`$ operands remain, the new list has $`a'=a-1+c`$ signals. At the end there is one output. Thus a circuit of $`g`$ gates spends exactly $`g-8+1`$ such retentions. Every circuit of at most ten gates is covered by a budget of three.

The state records a partial truth table on the current signal list. Its positive and negative rows are exactly the reachable assignments inherited from original positive and negative rows. Given a pair of signals, one of the five operations and a retained subset of its operands, form the new signal list. Replace each old assignment by its values on the new list, including the computed gate. Reject whenever a positive and a negative assignment have the same new values. Any suffix circuit would see identical inputs there. Otherwise carry forward the two images as the next partial table. All other assignments are unspecified. At a single signal the test checks both choices of the free output sign.

These transitions are complete. A minimum circuit chooses one of the pairs and operations at every step and retains exactly the operands it reads again. Its projected table cannot have an opposite-label collision because the suffix computes the required output. Conversely, a successful sequence explicitly computes a matching signed output using at most the stated gate count. The search tracks the uses of intermediate gates as well as those of primaries.

The C# search used no endpoint symmetries and counted repeated states. It gave the following numbers of consistent states.

| Gates placed | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 and beyond |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| States | 1 | 204 | 33,392 | 640,508 | 11,036 | 6,400 | 48 | 0 |

Every one of the 691,589 states failed before reaching a final signal. At the root the 204 states comprise 140 choices retaining both operands, 56 single-retention XOR choices and eight single-retention corner gates. With budget four the same search found the eleven-gate circuit. Its complete gate schedule is replayed on all 256 inputs by the accompanying Python program.

## Two independent checks of projected consistency

The C# implementation forms a graph on the four assignments of a proposed operand pair. Put an edge between two pair values if some common setting of all the other wires has opposite required labels. The new gate value together with retained operands must distinguish both ends of every edge. The program tests this condition and projects the four partial cofactors into the accepted child.

The Python implementation uses packed positive and negative row sets $`P,N`$. For a coordinate $`i`$ compute $`D_i=P\cap(N\mathbin{\mathsf{xor}}2^i)`$, where the XOR translates row indices. For a pair also compute $`D_{ij}=P\cap(N\mathbin{\mathsf{xor}}(2^i+2^j))`$. These record all conflicting pairs that differ only at the proposed coordinates. An XOR distinguishes every single flip and preserves every double flip. A corner $`(a,b)`$ distinguishes an $`i`$-flip only on $`j=b`$ and a $`j`$-flip only on $`i=a`$. It distinguishes a double flip exactly on the diagonal $`i+j=a+b\bmod2`$. Any flipped retained operand already separates that conflict. These rules decide all collisions, after which the code independently constructs both image sets and checks they are disjoint.

The Python run examined all first gates with no endpoint permutation pruning. It visited 250,536 memoized partial-table states, with 199,925 cache hits. It also agreed on all 218 full-support, three-input threshold tests with a separate forward generation of unrestricted circuits, and evaluated the collected eleven-gate schedule against the three-one block directly. The two implementations construct the initial truth table from the factored expression and the raw three entries, respectively.

## Replay

Run **python -B verify_endpoint.py** in this directory. Python's standard library suffices for the complete lower bound, upper witness and small controls. For an independent replay with both implementations, run **python -B run_both.py** on Windows with the .NET Framework C# compiler, or pass **--csc** and optionally **--runner** on another system. The runner builds the C# verifier into a temporary directory and checks the unrestricted state counts and eleven-gate witness. Timing does not enter the checks.
