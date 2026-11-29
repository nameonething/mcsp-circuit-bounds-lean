# Wider quadratic auxiliary lattices for polynomial masks

For a fixed degree $`h\ge3`$, the translated consecutive-edge families of Chapter 4 have an ordinary Boolean circuit that evaluates their entire polynomial-mask table using $`N^{1-\beta+o(1)}`$ gates, with the block exponent below. The bound concerns worst-case seeds and the labellings that give a constant number of translates. In particular the cubic exponent is $`4/5`$, improving $`41/51`$ from the previous two-relation construction. All asymptotic constants may depend on the fixed degrees.

Let $`R(s)=s(s+1)/2`$. Choose a fixed integer $`q\ge0`$, and put

```math
I=R(2h+q)+R(h+q)+R(q),\qquad J=h+3q+3.
```

An admissible block exponent is

```math
\beta=\min\left\{\frac13,
     \min_{0\le k\le q+1}
     \frac{J-k}{I-\frac32k-\binom k2}\right\}.
```

The minimum with $`1/3`$ pays for a shared table of quadratic-index sums. Taking $`q=1`$ for $`h=3,4`$ gives $`\beta=1/5,\ 8/57`$, and circuit exponents $`4/5,\ 49/57`$, respectively.

## The lattice and its short relations

On one block, the required sum is over the indices $`0\le x\lt B`$ for which $`y=f(x)\bmod p`$ lies in $`[0,K)`$. The polynomial is the local translate for this edge type. Here $`0\le K\le N`$, the prime satisfies $`N^2\lt p\lt 2N^2`$, and we take $`B=\max(1,\lfloor N^\beta/(\log N)^2\rfloor)`$. The last block is truncated. Each retained index contributes $`w^{j_0+x}`$ in the writer's binary field. The local shift $`j_0`$ and the field factor for each edge type are as in Chapter 4.

Write $`H=y-f(x)`$. Use the lattice

```math
G=p^2 C_0(x)+p C_1(x)H+A(x)H^2,
\quad
\deg C_0\le 2h+q,\quad \deg C_1\le h+q,\quad\deg A\le q .
```

In the ordinary $`x^i y^j`$ coefficient basis these are the same three row lengths, by triangularity. Scale each coefficient by $`B^iN^j/p^2`$, and write $`s(G)=\|G(BX,NY)\|_2/p^2`$ for the scaled norm. The unscaled lattice has index $`p^{2(2h+q+1)+(h+q+1)}`$. The sums of the $`x`$- and $`y`$-degrees of its monomials are $`I,J`$. Thus its scaled covolume is

```math
\delta=B^I(N/p)^J\le B^I/N^J .
```

Fixed-dimensional LLL, after clearing the common scaling denominator, computes a basis with product of scaled lengths at most $`c_{h,q}\delta`$. The usual orthogonality-defect bound follows by comparing the basis lengths to their Gram–Schmidt lengths. The product of the latter is the covolume. All basis entries use $`O_{h,q}(\log N)`$ bits before and after reduction. [Lenstra, Lenstra and Lovász](https://doi.org/10.1007/BF01457454)

Let $`m`$ be the number of monomials. Call a returned vector short when its norm is below $`\eta=1/(8m)`$. Every short polynomial vanishes at every accepted integer pair. Its value is divisible by $`p^2`$ there, and its absolute value is at most $`m\eta p^2\lt p^2`$. If $`k`$ basis vectors are short, their product of norms is at most $`c'_{h,q}\delta`$, since every other basis vector has norm at least $`\eta`$. At least one is short for large $`N`$, using the $`k=0`$ term of the formula and the logarithmic slack in $`B`$.

## When the short relations share a quadratic factor

Take any short $`G`$. Roots of its content in $`x`$ are a bounded set of exceptional indices. Test the original predicate there. Use a primitive integral polynomial for the remaining factor. A relation of $`y`$-degree at most one, or a product of such factors, is handled below. The only remaining case has a quadratic factor $`F=A_F(x)y^2+R_1(x)y+R_0(x)`$ irreducible over $`\mathbb Q(x)`$. If some other short relation is not a multiple of $`F`$, their nonzero resultant in $`y`$ gives boundedly many possible $`x`$. Test those directly. This includes a relation independent of $`y`$. It follows that the only unresolved case has every short relation of the form

```math
G_i=U_i(x)F,\qquad U_i\in\mathbb Z[x].
```

Indeed the first primitive factor has no vertical factor and is primitive in $`\mathbb Z[x][y]`$. Gauss's lemma gives integral quotients. Since $`\deg_y G_i=2`$, each quotient is univariate, and $`\deg U_i\le q-\deg A_F\le q`$. Consequently $`k\le q+1`$. This step also covers a nonconstant leading coefficient $`A_F`$.

The factor $`F`$ itself belongs to the coefficientwise congruence lattice with $`p^2\mid F(x,f(x))`$ and $`p\mid F_y(x,f(x))`$ as polynomial congruences. To see this, the $`y^2`$ coefficient of a short $`G_i`$ is nonzero and every coefficient in it has magnitude below $`\eta p^2/N^2\lt p`$. Hence the polynomial $`U_iA_F`$ is nonzero modulo $`p`$, and neither factor vanishes identically modulo $`p`$. The original congruences for $`U_i F`$ then cancel $`U_i`$. For modulus $`p^2`$, cancel first modulo $`p`$, divide the entire vanishing factor by $`p`$, and cancel again. Therefore

```math
D(x)=\frac{R_1(x)^2-4A_F(x)R_0(x)}{p^2}\quad\hbox{lies in }\mathbb Z[x].
```

This follows also by writing $`F=p^2D_0+pD_1H+A_FH^2`$, which gives $`D=D_1^2-4A_FD_0`$. For $`d=\deg D\ge3`$, the coefficient of $`x^d`$ gives

```math
1\le C_{h,q}s(F)^2(p/N)^2 B^{-d},
\qquad s(F)\ge c_{h,q} B^{3/2}/N .
```

Every monomial in the coefficient of the discriminant uses two coefficients of $`F`$ with total $`y`$-degree two and total $`x`$-degree $`d`$. The argument permits variable $`A_F`$.

For fixed degrees, coefficient norms obey $`\|PQ\|_2\ge c\|P\|_2\|Q\|_2`$. After normalizing both factors, their unit spheres are compact, multiplication is continuous, and a product of nonzero real polynomials is nonzero. Apply this to $`U_i(BX)`$ and $`F(BX,NY)`$. The $`k`$ multipliers are linearly independent because the $`G_i`$ are. In ascending degree order their degrees are at least $`0,1,\ldots,k-1`$. Each nonzero leading coefficient is an integer. Thus

```math
\prod_{i=1}^k s(G_i)
      \ge c_{h,q}\, (B^{3/2}/N)^k B^{\binom{k}{2}} .
```

The upper bound on the same product divided by this lower bound is at most a constant times

```math
B^{I-3k/2-\binom{k}{2}}/N^{J-k}.
```

The exponent of $`B`$ is positive for the displayed $`h,q,k`$. The definition of $`\beta`$ and the logarithmic slack make the ratio tend to zero. This contradiction proves that an unresolved quadratic component has $`D=0`$ or $`\deg D\le2`$.

## Computing the contributions

All polynomials below have fixed degree and coefficients of magnitude $`N^{O_{h,q}(1)}`$. Their rational arithmetic, gcds, resultants and isolation of integer roots in bounded intervals take $`\mathrm{poly}_{h,q}(\log N)`$ bit operations. The ordinary circuit is nonuniform. Complete integer factorization at these operand lengths uses $`N^{o(1)}`$ gates through the monograph's common fixed list of amplified random tapes for the bounded-length factoring algorithm. Polynomial root finding over $`\mathbb F_p`$ at fixed degree admits the same nonuniform amplification. The tests validate every returned candidate. [Lenstra and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)

For a rational component $`V(x)y=W(x)`$, reserve roots of the original denominator, reduce the fraction over $`\mathbb Q[x]`$ and clear common integer content. Test $`Vf-W\bmod p`$. If nonzero, its boundedly many field roots suffice since $`B\lt p`$. If zero, $`V`$ is nonzero modulo $`p`$. Reserve its boundedly many roots modulo $`p`$, and the residue test henceforth holds automatically for integral values of $`W/V`$. A nonconstant reduced $`V`$ must take a signed divisor of the nonzero integer $`\mathrm{Res}(V,W)`$ at each integer value of $`W/V`$. Factor, enumerate divisors, solve $`V(x)=v`$, and test. Zero numerators reduce to $`y=0`$. With constant denominator, solve the fixed-degree polynomial congruence and the range inequality. There are $`N^{o(1)}`$ progressions after intersecting prime-power classes, the inequalities and the bounded exceptional set. In the prime-power routine, strip common coefficient factors, branch at roots modulo the prime, translate and strip again. A root of multiplicity $`u`$ leaves degree at most $`u`$ modulo the prime after stripping. Terminal whole classes and the surviving degrees sum to at most the initial degree at a single prime. The number of distinct prime factors of a polynomial-height integer is $`O(\log N/\log\log N)`$. This gives the stated bound after CRT. Constant polynomials and modulus one are immediate. Rational branches overlap only at boundedly many roots unless identical, in which case use one copy. Sum progressions by binary powering and geometric summation.

For an irreducible quadratic, reserve the integer and modular roots of $`A_F(x)`$ and test their indices directly. The modular root set is bounded since $`A_F`$ is nonzero modulo $`p`$ and $`B\lt p`$. Away from the reserved set, an accepted pair yields

```math
Z=(2A_F(x)y+R_1(x))/p\in\mathbb Z,\qquad Z^2=D(x).
```

Conversely every such integer $`Z`$ yielding an integral $`y=(pZ-R_1(x))/(2A_F(x))`$ in $`[0,K)`$ gives an accepted pair. Indeed $`R_1\equiv-2A_F f\pmod p`$. The scalar $`p`$ is odd and $`A_F(x)\not\equiv0\pmod p`$. The range $`K\lt p`$ makes $`y`$, and then $`Z`$, unique at each $`x`$. The box bounds $`Z`$ by $`N^{O_{h,q}(1)}`$.

* If $`D`$ is constant, its integer square roots give at most two rational branches. This includes $`D=0`$.
* If $`D=ax^2+bx+c`$, $`a\ne0`$, then $`(2ax+b)^2-a(2Z)^2=b^2-4ac`$. For nonzero norm the bounded norm routine enumerates all solutions in $`N^{o(1)}`$ gates. For zero norm a positive square $`a`$ gives two rational lines in $`x,Z`$. A negative or nonsquare $`a`$ allows only $`2ax+b=Z=0`$. Substitute and test as above.
* If $`D=ax+b`$, $`a\ne0`$, put $`x=(Z^2-b)/a`$. This expresses $`y=(pZ-R_1(x))/(2A_F(x))`$ as a rational function of $`Z`$, including when $`A_F`$ has positive degree. Reserve the poles and reduce over $`\mathbb Q[Z]`$. With a nonconstant reduced denominator the signed-divisor argument gives $`N^{o(1)}`$ candidate $`Z`$'s, tested for integrality of both coordinates, both ranges and the actual residue. With a constant reduced denominator, integrality of $`x,y`$ imposes two fixed-modulus polynomial congruences. Their intersections, the two range inequalities and the removal of reserved indices give $`N^{o(1)}`$ disjoint progressions in $`Z`$. A reserved $`x`$ removes at most two $`Z`$'s. The modular identity just proved verifies the actual residue on each remaining progression.

For completeness, the bounded norm routine reduces $`d`$ to its signed squarefree part by rescaling the second coordinate in $`u^2-dv^2=b`$, $`b\ne0`$. Enumerate a gcd $`g`$ with $`g^2\mid b`$, divide through and write $`b'=b/g^2`$. In a primitive solution $`v`$ is a unit modulo $`|b'|`$, giving $`u=t v\bmod |b'|`$ for $`t^2=d\bmod |b'|`$. The squarefree assumption allows only exponent one for a prime common to $`d,b'`$, or there is no primitive solution. The other primes have at most two unit roots each, except for at most four at two. For each such root the lattice $`(v,u)`$ has covolume $`|b'|`$. For $`d\gt 0`$ and $`v`$ in a positive dyadic interval $`[L,2L)`$, take $`u,v\gt 0`$ by signs. Rationalizing gives $`|u-\sqrt d\,v|\le |b'|/L`$. The change of coordinates $`(v/L,L(u-tv)/|b'|)`$, now with $`t`$ a rational approximation within $`1/(8L^2)`$ of $`\sqrt d`$, gives covolume one and contains every candidate in a fixed ball. For $`d\lt 0`$ scale both positive coordinates by $`\lfloor\sqrt{b'}\rfloor+1`$ if $`b'\gt 0`$, obtaining the same bounded-ball and bounded-covolume conditions. Gauss reduction either gives boundedly many lattice points in the ball or places all of them on the line of the first basis vector: the distance between neighboring parallel lines is covolume divided by the first-vector length. In the latter case only the signed first vector can be primitive. Verify the candidates directly, together with the zero coordinates, original gcd and rescaling. The dyadic count is logarithmic. Modulus one imposes no condition.

## One table for all quadratic-index progressions

On each progression above, the local index is an integer-valued quadratic $`a_2j^2+a_1j+a_0`$ throughout the selected interval. Split even and odd positions so that its coefficients are integral, using the first three values when there are at least three. This works because integer values at three consecutive integers imply twice the leading coefficient is integral. Treat shorter progressions directly. With $`a_2\ne0`$ and all values in $`[0,B)`$, taking the first two finite differences gives $`|a_2|,|a_1|=O(B)`$. The first differences at both ends give the length $`O(1+B/|a_2|)`$. Write $`a_1=2a_2 t+s`$ with $`0\le s\lt 2|a_2|`$. Translation of $`j`$ by $`t`$ rewrites the sum as a constant field power times an interval sum of $`w^{a_2 j^2+sj}`$, now with $`|j|=O(1+B/|a_2|)`$.

For each edge type and its $`w\ne0`$, construct both signed prefix tables for all $`0\lt |a_2|\le C B`$, all $`s`$, and all the indicated $`j`$. At each magnitude $`a`$, the $`O(a)`$ residues have $`O(1+B/a)`$ positions. This uses $`O(B^2\mathrm{polylog}N)`$ ordinary gates across all blocks. Retrieve each pair of prefix endpoints using a shared sort and scan of entries and queries. The quantities $`w=0,1`$ follow by the zero-exponent test and ordinary field summation, respectively. Negative intermediate powers for nonzero $`w`$ use the field inverse. All other costs are $`N^{o(1)}`$ per block with fixed slot counts, including validity, exceptional cases and sign handling. Since $`\beta\le1/3`$, the $`B^2`$ cost fits $`O(N/B)`$. Summing the constant number of edge types, seam terms and the final field dot product proves the claimed bound.

## High degrees

With $`q=\lfloor(\sqrt5-1)h/2\rfloor`$ as $`h`$ ranges through fixed integers, the achieved exponent satisfies

```math
\lim_{h\to\infty} h\beta=\frac{2}{2+\sqrt5}=2\sqrt5-4 .
```

To see which term of the inner minimum applies, put $`c=(\sqrt5-1)/2`$. At $`k=q+1`$ its ratio tends to $`(1+2c)/(5/2+3c+c^2)`$ after multiplication by $`h`$. This constant times $`c`$ is below one. Hence for large $`h`$, the exponent at $`k=q+1`$ satisfies $`\beta(q+3/2)\lt 1`$, making the successive factors $`B^{k+3/2}/N`$ in the product lower bound less than one. The largest $`k`$ is then the stringent condition. Differentiating $`(1+2c)/(5/2+3c+c^2)`$ gives its positive maximum at this $`c`$. The earlier polynomial-denominator guarantee has leading block constant $`\sqrt2-1`$, and the $`q=0`$ quadratic relation gives $`2/5`$.

There is a strict improvement over both prior families at every integer $`h\ge3`$. To verify it for all sufficiently large degrees without optimization, set $`q=\lfloor h/2\rfloor`$, $`I_0=R(2h)+R(h)`$. At $`k=q+1`$ the reciprocal exponent is

```math
t_h=\frac{I_0+3hq+q^2-q/2-3/2}{h+2q+2}.
```

We have $`t_h\gt q+3/2`$: its numerator is at least $`I_0-3/2`$, whereas $`(q+3/2)(h+2q+2)\le(h/2+3/2)(2h+2)\lt I_0-3/2`$ for $`h\ge3`$. Thus the successive factors argument applies, and the shared-table cap also holds, directly at $`h=3`$, and from $`q\ge2`$ thereafter. Substitution of even and odd $`h`$ gives $`t_h\le17h/8`$. For $`h\ge9`$ this is strictly below both $`(I_0-3/2)/(h+2)`$ from the unshifted quadratic construction and $`(1+\sqrt2)(h-1)`$. The earlier polynomial-denominator reciprocal is at least $`h-1+\sqrt{2h(h-1)}\ge(1+\sqrt2)(h-1)`$ by arithmetic–geometric mean. At degrees three through eight, direct rational substitution in the two prior formulas gives the same strict comparison. The companion code checks these finite cases.

The companion finite calculation checks the actual lattice determinants, polynomial cancellations, variable leading coefficients, integral linear-discriminant parametrizations, shared-factor multipliers and finite-degree exponent arithmetic. The asymptotic statement follows from the proof.
