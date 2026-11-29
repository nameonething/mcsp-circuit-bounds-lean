# Rank-two certificates across dependent multiplication gates

A circuit uses arbitrary affine combinations of the original inputs and preceding product gates. Only binary ANDs count. For the full budget $`K=\lceil(102n+50)/50\rceil`$, a single rank-two equation can linearize a producer AND and a consumer that uses its value. This improves the multiplicative-complexity obstruction of §6.10 of the supplied monograph from $`2.136736358\ldots n`$ to $`2.302108256\ldots n`$ for the circuit class defined below. A matrix version handles dense connections across a layer cut.

## One equation for two gates

Suppose the previous part of a circuit has affine replacements on the surviving input domain. Let the next product be $`y=A(x)B(x)`$, and suppose one input of the following product has form $`C(x)+y`$. Choose a uniform bit $`\sigma`$, impose the one rank-two equation

```math
A(x)B(x)+C(x)+\sigma=0,
```

and replace $`y`$ by $`C(x)+\sigma`$. The chosen input to the second product is now the constant $`\sigma`$, so its output has an affine replacement too. The other input can itself use $`y`$. Conditional on every preceding successful choice, each given true input survives the new choice with probability exactly $`1/2`$.

More generally, consider a topological block of $`r`$ independent producer products $`y_1,\dots,y_r`$, whose two inputs only use the prefix, followed by $`r`$ consumer products. Suppose one input from each consumer forms the vector $`C(x)+My`$ after substitution of the prefix, with $`M\in\mathbb F_2^{r\times r}`$ nonsingular. These chosen inputs do not use previous consumers. The other consumer inputs may use prefix values, producer outputs, and any earlier consumers. Choose uniform $`\sigma\in\mathbb F_2^r`$, and set $`L=M^{-1}(C+\sigma)`$. Use one equation $`A_jB_j+L_j=0`$ per producer, and substitute $`L_j`$ for $`y_j`$. The $`i`$-th consumer output is $`\sigma_i`$ times its other, now affine, input. The $`r`$ equations therefore linearize $`2r`$ gates, and every given input survives with probability $`2^{-r}`$. The matrix and the block are fixed by the affine-coefficient expressions in the supplied circuit. Rank is checkable by Gaussian elimination.

In a genuine two-layer block with no dependencies among consumers, any nonsingular $`r`$-row, $`r`$-column minor of chosen consumer factors gives this certificate, even if all coefficients are dense. Linearize the other independent producer outputs first. After the selected consumers are linearized, process the other consumers. A previous certificate for a disjoint block can supply the initial affine prefix. A chain in which each AND immediately uses its predecessor admits disjoint two-gate blocks; affine wires may intervene.

## The quantitative bound

Let $`m\ge1`$ denote the number of surviving ANDs in an affine normal form with its last AND used in the affine output. Suppose $`m\le2K-1`$. Let $`\Delta=\max(0,m-K)`$. Choose topologically schedulable disjoint blocks among the first $`m-1`$ gates whose producer counts sum to $`r\le\Delta`$. Let $`j=2(\Delta-r)`$. Mark $`j`$ further single gates and use the following restrictions, all with independent choices.

* Each block with $`u`$ producers gets the $`u`$-bit restriction above.
* At each marked gate, require the first affine input to equal a uniform bit and replace the product accordingly. Collect two such affine equalities $`D_1=D_2=0`$ into one rank-two equation $`(1+D_1)(1+D_2)=1`$.
* At each remaining single gate, exclude a uniform corner of its two affine inputs. A two-input product agrees with an affine function on the remaining three corners. Each fixed input survives with probability $`3/4`$.
* Leave the final AND as a product. Require the resulting product plus the affine part of the true output to equal a uniform bit, costing one rank-two equation.

The last three operations are those of §6.10. The number of unmarked single gates is $`m-1-2r-j=m-1-2\Delta\ge0`$. The number of equations is $`m-r-j/2=m-\Delta\le K`$. Every certificate defines a monochromatic variety for the circuit, and each input belongs to a random such variety with the identical probability

```math
P=2^{-1-r-j}(3/4)^{m-1-2r-j}. \tag{1}
```

For every circuit meeting these hypotheses, the maximum certificate size is at least $`\lceil 2^nP\rceil`$. A deterministic search in time polynomial in the truth-table length can choose a largest retained $`\sigma`$ at each block: evaluate the $`r`$ selected consumer factors on each surviving true input and choose a most frequent observed pattern. Lexical tie-breaking suffices. The final mask choice is a majority.

For $`m\gt K`$, putting $`\lambda=\log_2(4/3)`$ yields the logarithmic size guarantee

```math
n+2(1-\lambda)K-(2-\lambda)m+\lambda-1+r. \tag{2}
```

Each successfully paired dependency in the required range adds exactly one bit to the old guaranteed log-volume. If $`r=\Delta`$, then with $`K=(\kappa+o(1))n`$, every $`m\le(c_{\rm pair}-\delta)n`$ admits an allowed monochromatic variety of entropy $`\Omega_\delta(n)`$, where

```math
c_{\rm pair}=\frac{1+(1-2\lambda)\kappa}{1-\lambda}
           =2.302108256994\ldots\quad(\kappa=102/50).
```

Here the needed blocks cover $`2(m-K)`$ of the first $`m-1`$ gates whenever $`m\gt K`$; circuits with $`m\le K`$ already use §6.10. More generally (2) states the precise benefit for any smaller certified $`r`$. A large absolute number of directed edges does not by itself establish the scheduling or rank condition.

If a target bit gives each color at least a fraction $`\rho`$ on every legal variety with at least $`s`$ points, every circuit in this class has uniform error at least

```math
\rho\max\left(0,1-\frac{s-1}{2^nP}\right).
```

Indeed the expected number of errors on a random certificate is $`2^nP`$ times global error. The expected mass of certificates of size smaller than $`s`$ is at most $`s-1`$, and all other certificates have at least a $`\rho`$ fraction of errors. This also applies to the advised, vanishing-bias extractors of the companion selection result.

These certificates are obtained from the XOR–AND circuit. Membership in the specific minimizing, potential-ranked branching calculus of the monograph would require a separate proof.

## A finite obstruction for independent gates

For the three independent products $`x_0x_1,x_2x_3,x_4x_5`$, every intersection of at most two rank-two equations on the six variables that makes all three products affine has size **at most 12**. The bound is attained by the original packing: one equation fixes one input in each of two products, and the second excludes one corner of the third product. This gives $`4\cdot3=12`$ points. The affine replacements may use all six variables.

The adjacent finite census represents a six-input truth table in a single 64-bit word. The 128 affine functions and one $`128`$-element affine coset for every two-dimensional subspace of the six-dimensional dual exhaust the $`83{,}456`$ rank-two-or-affine equations. The group $`S_4\wr S_3`$ permutes the four assignments in each input pair and the three input pairs. Every one of the four-symbol permutations is affine on that binary pair, and its action changes the pair product by an affine function. It thus preserves both the equation family and the affine-replacement property. There are 70 single-equation orbits. For one representative in each orbit the checker scans all 83,456 second equations, forms their intersection, and tests the exact product restrictions against all 128 affine truth tables. Among ordered pairs there are 179,712 successful pairs with size at least twelve; all have size exactly twelve. This calculation establishes a sharp finite barrier for two equations on three independent formal gates. It does not establish a general independent-gate extremum or optimality for actual circuit inputs that satisfy additional relations.
