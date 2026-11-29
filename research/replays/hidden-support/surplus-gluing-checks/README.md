# Exact checks for ternary moment gluing

Run **python -B check_gluing.py** in this directory with Python 3.10 or later. The program uses the standard library and integer arithmetic modulo three. The recorded output is in **verification.md**.

Each array is a sparse map from a physical variable mask to a nonzero coefficient. Its multiplication is disjoint-subset convolution in the square-zero ring. The checker separately implements Hadamard products, deletion of coordinates, coefficient slices and extraction of the constant. It builds a shared expression DAG for the correction, including Cramer's determinants and all unit inverses. Lifting this DAG routes a convolution of layers \(j,k\) to \(j+k\bmod3\), a Hadamard product to \(jk\bmod3\), and the sum of all constant parts to layer zero. The final result is compared coefficient by coefficient to the all-ones subset array for the expected remaining variables.

The following tests are independent of circuit size.

- All 4,374 units of the three-variable square-zero ring satisfy \(a\,[a(\varnothing)a^2]=1\).
- All 6,561 maps from the four subsets of two \(X\)-variables to the nine-point affine plane \(\sum h_j=1\) are tested. There are 9 maps of difference rank zero, 936 of rank one and 5,616 of rank two. Of the rank-one maps, 234 have differences with all three coordinates nonzero. Thus the quotient proof chooses **any two** nonzero coordinates, cyclically ordered with \(k-j=1\bmod3\). The rank-two solver encountered 1,728 overlapping witness pairs under its fixed lexicographic choice.
- A four-variable control uses overlapping anchors 011 and 110, leaves a fourth \(X\) variable available, and attaches two \(Z\) variables and one ignored coordinate. The mask union gets removed only once. Additional controls cover an empty \(Z\) and empty \(X\), rank-one differences with three nonzero coordinates, and nonconstant auxiliary units.
- Twelve abstract three-cut chains start with a rank-two Cramer correction. Two further independent ternary decompositions of every supplied leaf test that the full inner expression lifts through new cuts. The program checks both the layer shapes \(Z^jH_j\) and the projected sum before it applies each correction.

The Boolean controls compute \(c_T\) directly by the multilinear Möbius transform of the truth table and then form \(c_T^2\bmod3\), with \(\mu(\varnothing)=1\). A designated cut block contains two input bits. The program evaluates the declared cofactors, compiles the inner expression, lifts it, and validates the final output on every subset.

- Fourteen nested NAE circuits cover every OR/XOR choice in one, two and three cut blocks. At depth three there are ten physical circuit inputs. The program also adds a genuinely ignored truth-table variable and checks that its full moment vector contributes only zeros off the empty slice.
- Thirty-six deterministic Boolean cofactor chains combine OR selector blocks with arbitrary Boolean \(F_1\) branches having \(F_1(0)=1\), and a read-once OR leaf. These reach all three difference ranks and both types of rank-two witness pair.
- One extra nine-input Boolean chain, seed 60 in the source, forces a rank-one inner correction, a rank-two correction with overlapping anchors at the middle layer, and a rank-one correction with all three differences nonzero at the outer layer. This checks that a genuine Boolean Cramer expression survives a further lift. The extra ignored-variable check also runs on this chain.

This replay is a finite test of the algebraic induction. Its Boolean examples come with the cuts, witness discovery uses the available \(X\) coordinates, and the extra cofactor chains certify the cut identities without a claim about their circuit surplus. Establishing public search time and the bound on how many variables may be discarded requires the independent structural proof.
