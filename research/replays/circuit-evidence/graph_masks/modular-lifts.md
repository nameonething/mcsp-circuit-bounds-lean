# Two polynomial relations modulo the square of the mask prime

For fixed $`h\ge2`$, write $`R(j)=j(j+1)/2`$, $`I=R(2h)+R(h)`$, and $`\beta=(h+2)/I`$. The translated consecutive-block families of the monograph's polynomial-mask construction admit ordinary circuits of size $`N^{1-\beta+o(1)}`$. In particular the exponent for cubics is $`22/27`$. This is an upper bound for the specified labelled graph families. It uses the monograph's exact nonuniform factoring and arithmetic routines.

## The auxiliary lattice

On one translated block we have to sum $`w^{j_0+x}`$ over $`0\le x\lt B`$ such that the least residue of $`f(x)\bmod p`$ is below $`k\le N`$. Here $`p`$ is prime, $`N^2\lt p\lt 2N^2`$, $`\deg f\le h`$, and the seed provides the coefficients. For $`k=0`$ the sum is zero. Use $`B=\max(1,\lfloor N^\beta/(\log N)^2\rfloor)`$, truncate the last block, and write $`H=y-f(x)`$. Take polynomials

```math
G(x,y)=P_0(x)+P_1(x)y+A y^2,
\qquad \deg P_0\le2h,\quad\deg P_1\le h,\quad A\in\mathbb Z.
```

Use the lattice of coefficient vectors of $`p^2 C_0(x)+p C_1(x)H+A H^2`$, where $`\deg C_0\le2h`$, $`\deg C_1\le h`$. The indicated integral basis is triangular in powers of $`y`$, so the index is $`p^{2(2h+1)+(h+1)}`$. Every accepted pair $`(x,y)`$ with $`y=f(x)\bmod p`$ satisfies $`p^2\mid G(x,y)`$. Divide the coefficient axis of $`x^i y^j`$ by $`p^2/(B^i N^j)`$. There are $`3h+3`$ axes. Their sums of $`x`$- and $`y`$-degrees are $`I`$ and $`h+3`$, respectively. The scaled lattice determinant equals

```math
B^I(N/p)^{h+3}\le N^{-1}(\log N)^{-2I}.
```

All lattice bases and rescalings have bit length $`O_h(\log N)`$. Fixed-dimensional LLL with rational scales, after clearing denominators, gives vectors $`b_1,b_2`$ of normalized Euclidean lengths at most $`c_h\lambda_1,c_h\lambda_2`$, where $`\lambda_i`$ are the successive minima. The fixed-dimensional second theorem of Minkowski gives $`\prod_i\lambda_i\le c'_h\det\Lambda`$. Consequently $`\|b_1\|=o(1)`$. A vector of normalized length $`o(1)`$ has $`|G(x,y)|\lt p^2`$ throughout the actual box for large $`N`$, because each of the fixed number of monomials contributes $`o(p^2)`$. Every accepted pair is an exact integer zero. [Lenstra, Lenstra and Lovász](https://doi.org/10.1007/BF01457454)

If $`b_1`$ has $`A=0`$, its zero set is rational in $`y`$, with the vertical exceptions treated below. If $`A\ne0`$, its discriminant has the coefficientwise identity

```math
P_1^2-4AP_0=p^2(C_1^2-4AC_0).
```

A zero discriminant gives the single linear equation $`2Ay+P_1=0`$. For a nonzero discriminant, put $`s=\|b_1\|`$. Its normalized discriminant coefficient at $`x^i`$ is bounded in absolute value by $`O_h(s^2(p/N)^2 B^{-i})`$. Some such coefficient is a nonzero integer. Hence $`s\ge c_h''/N`$ and the LLL approximation implies $`\lambda_1\ge c_h'''/N`$. It follows that

```math
\lambda_2^{3h+2}\le(\prod_i\lambda_i)/\lambda_1
\le O_h((\log N)^{-2I}).
```

Thus the second returned vector also vanishes exactly on every accepted pair. The two polynomials are linearly independent over $`\mathbb Q`$. Their greatest common divisor cannot have $`y`$-degree two. A factor of $`y`$-degree two of the first polynomial has constant nonzero leading coefficient in $`y`$, since that coefficient divides $`A`$ in $`\mathbb Q[x]`$. Any common multiple of this factor in the stated support therefore differs by a rational scalar from the first polynomial. The first polynomial also has no nonconstant vertical factor because $`A`$ is constant.

Compute the gcd over $`\mathbb Q[x,y]`$. Its zero set is either empty or rational in $`y`$. Divide each polynomial by the gcd. The remaining common zeros have $`x`$ in the roots of their nonzero resultant in $`y`$, a polynomial of bounded degree. If one residual polynomial depends only on $`x`$, simply test its roots. Constant polynomials and zero-degree resultants are handled directly. Test the original predicate at all these finitely many integral indices in the block; discard duplicates and those already included by the rational component. Fixed-degree gcd, denominator clearing, exact bounded-interval root isolation and resultant computations use $`\mathrm{poly}_h(\log N)`$ bit operations. Heights in all these fixed-degree operations are $`N^{O_h(1)}`$.

## Summing a rational component with the original mask

A polynomial independent of $`y`$ only contributes roots in $`x`$, which are tested directly. Clear constants in a linear equation to write it as $`D(x)y=Q(x)`$ over the integers. If $`D`$ is the zero polynomial, use the previous case. Test the boundedly many exact integer roots of $`D`$ directly against the original predicate and reserve them as exceptions. Cancel the polynomial gcd of $`D,Q`$ over $`\mathbb Q`$, clear rational coefficients, and remove their common integer content. The equations agree away from the reserved indices. If $`Q=0`$, take the reduced equation $`y=0`$.

Form $`F=Df-Q`$ over $`\mathbb F_p[x]`$ using the reduced pair. If it is nonzero, only its boundedly many roots modulo $`p`$ can contribute away from the exceptions. Each has at most one representative in the block since $`B\lt p`$. The fixed-degree root routine of monograph §4.4, with the same nonuniform affine splitting list, finds these roots in $`\mathrm{poly}_h(\log N)`$ gates. Verify both the rational equation at the actual residue and $`y\lt k`$. If $`F\equiv0`$, the reduced $`D`$ cannot vanish identically modulo $`p`$, because that would force $`Q\equiv0\bmod p`$ as well and violate primitivity. Reserve the finitely many roots modulo $`p`$ of $`D`$ as additional directly verified exceptions. At all other indices every integer value of $`Q/D`$ automatically satisfies the original congruence.

For nonconstant reduced $`D`$, the resultant $`L=\mathrm{Res}(D,Q)`$ is a nonzero integer. The integral Bézout identity for the resultant gives $`D(x)\mid L`$ whenever $`D(x)\mid Q(x)`$. Factor $`|L|`$, enumerate its signed divisors $`v`$, isolate the boundedly many integer roots of $`D(x)-v`$, and verify the original range, equation and residue there. The divisor bound and the exact nonuniform factorization routine quoted in monograph §4.6 cost $`N^{o(1)}`$ gates. Different $`v`$'s give distinct index sets.

For constant reduced $`D`$, choose its positive sign. The integer and range conditions are $`D\mid Q(x)`$ and $`0\le Q(x)\lt kD`$. Split the polynomial inequality into boundedly many integer intervals, using exact root isolation. At a prime power divisor of $`D`$, strip common powers from the coefficients, expand at each residue root and recurse. The degree after stripping in a child is bounded by its root multiplicity in the parent; the sum of child multiplicities is bounded by the parent's degree. This produces boundedly many whole terminal classes for each prime power, then $`N^{o(1)}`$ classes by the Chinese remainder theorem. A constant or zero $`Q`$ and $`D=1`$ are immediate. The resulting intersection with an interval is an arithmetic progression. The polynomial congruence argument above verifies the original mask simultaneously on every index of the progression. Remove the finite reserved indices from the progressions before adding them directly. Sum each remaining progression by binary powering and the usual power-sum recursion, valid also for $`w=0,1`$. Hardwire enough bounded slots at every stage to cover every seed. [Lenstra and Pomerance on factoring](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)

There are $`O_h(N/B+1)`$ blocks for each of the constantly many edge types. The seam terms, validity tests and final field operations do not change the $`N^{1-\beta+o(1)}`$ result.

## Comparison and the quadratic case

| $`h`$ | Best exponent from a polynomial denominator $`D(x)`$ | Exponent from the $`p^2`$ proof |
| --- | --- | --- |
| 2 | $`2/3`$ | $`9/13`$ |
| 3 | $`9/11`$ | $`22/27`$ |
| 4 | $`7/8`$ | $`20/23`$ |
| 5 | $`28/31`$ | $`9/10`$ |

For the degree-$`d`$ denominator bound, set $`t=d+1`$ and $`q=h(h-1)/2`$. Its reciprocal block exponent is $`h-1+t+q/t`$. Minimize over the two positive integers on either side of $`\sqrt q`$. The reciprocal of the new block exponent is $`(5h^2+3h)/(2(h+2))`$. Direct integer comparison gives a strict improvement for $`3\le h\le16`$, with the rational bound stronger at $`h=2`$ and for $`17\le h\le25`$. For $`h\ge26`$, choose $`t=\lceil2h/3\rceil\le\sqrt q`$. Then $`t+q/t\le 17h/12-3/4`$. The difference between the new reciprocal and this bound plus $`h-1`$ equals $`h/12-7/4+7/(h+2)\gt 0`$. Taking the better construction covers all fixed degrees.

## Improved quadratic bound

For $`h=2`$ use $`\beta=8/23`$ and $`B=\lfloor N^\beta/(\log N)^2\rfloor`$, for large $`N`$. With direct enumeration of the short progressions below, the exponent is $`61/92`$. Separate fast evaluation of their weights gives $`121/184`$. Sharing the reconstructed leading coefficient across blocks gives **$`15/23`$**. The general $`9/13`$ entry above refers only to the uniform fixed-degree theorem.

If the actual input polynomial is affine, the monograph's affine procedure applies. Otherwise its coefficient $`f_2`$ of $`x^2`$ is nonzero modulo $`p`$. First check whether the two returned relations both have normalized length smaller than a sufficiently small fixed constant; if they do, use the preceding gcd proof. If the shorter relation is linear in $`y`$, handle it directly. In the remaining case its $`y^2`$ coefficient $`A`$ is nonzero. Let $`s_0=\|b_1\|`$. Since the second returned vector failed the length test, $`\lambda_2`$ is bounded below by a fixed positive constant. Minkowski and the LLL guarantee give

```math
s_0=O(B^{13}/N^5),\qquad s_0 B=o(1).
```

In particular $`0\lt |A|\lt p`$. If $`D_*=(P_1^2-4AP_0)/p^2`$ has degree $`r`$ and is nonzero, the coefficient estimate in the first proof gives $`s_0\ge cB^{r/2}/N`$. Our choice of $`B`$ gives $`B^{23/2}/N^4=o(1)`$, so $`r\le2`$. A constant discriminant either splits into at most two rational equations or has no integer points. For the next two cases, every actual pair has integer $`Z=(2Ay+P_1(x))/p`$, since $`P_1\equiv-2Af\bmod p`$, and it satisfies $`Z^2=D_*(x)`$.

### Quadratic discriminant

Write $`D_*(x)=a x^2+b x+c`$ with $`a\ne0`$. Then $`(2ax+b)^2-4aZ^2=b^2-4ac`$. A zero right-hand side gives rational linear branches in $`Z,x`$ if $`a`$ is a positive square, and otherwise only the joint zero of the two sides. Substituting back for $`Z`$ gives the previously handled rational curves in $`y`$. A nonzero right-hand side reduces to bounded norm equations $`U^2-dV^2=m`$ with squarefree nonzero $`d`$ and $`m\ne0`$, after factoring $`4a`$ and absorbing its square part into $`V`$. All coefficients and variable bounds are $`N^{O(1)}`$.

These norm equations admit an elementary $`N^{o(1)}`$ enumeration. When $`d=1`$ use the divisors of $`m`$. Otherwise enumerate every positive $`g`$ such that $`g^2\mid m`$, divide $`U,V`$ by their candidate gcd and write $`m'=m/g^2`$. For a primitive candidate with $`V\ne0`$, $`\gcd(V,m')=1`$, so $`U\equiv tV\pmod{|m'|}`$ for a root $`t^2\equiv d\pmod{|m'|}`$. Squarefreeness of $`d`$ permits only exponent one at primes dividing both $`d`$ and $`m'`$, or there are no roots. Other odd primes have at most two roots; the factor at two is at most four. Thus the number of roots is $`N^{o(1)}`$, and each can be recovered by the same factoring and prime-power procedure. Accept the whole residue class modulo one. Check $`V=0`$ directly.

For completeness, take $`V\gt 0`$ by signs. Put $`U=tV+|m'|W`$. For nonsquare $`d\gt 0`$, one of $`\xi=(\sqrt d-t)/|m'|`$ and $`\xi=(-\sqrt d-t)/|m'|`$ satisfies $`|W/V-\xi|\lt 1/V^2`$: rationalizing leaves denominator $`V|U\pm\sqrt d V|`$, whose larger absolute factor is at least $`\sqrt d V\gt V`$. For $`d\lt 0`$, $`U^2+|d|V^2=m'`$ gives $`|UV|\le |m'|/(2\sqrt{|d|})`$, hence the same bound for $`\xi=-t/|m'|`$. The fraction $`W/V`$ is reduced. Enumerate the continued-fraction convergents of these real quadratic or rational $`\xi`$ up to the given denominator bound, in $`\mathrm{poly}(\log N)`$ operations. For adjacent convergents with $`q_n\le V\lt q_{n+1}`$, the usual error bound gives $`|Wq_n-Vp_n|\lt q_n/V+V/q_{n+1}\lt 2`$. The determinant is zero or $`\pm1`$. In the latter case $`(W,V)=j(p_n,q_n)\pm(p_{n-1},q_{n-1})`$ for some integer $`j`$. Substitution in the norm equation is quadratic in $`j`$, with at most two roots because $`d`$ is nonsquare. Check the convergent itself and the resulting candidates. If $`\xi`$ is rational and $`V`$ exceeds its final denominator, the same error bound forces equality with the final convergent. Standard exact continued fractions of a quadratic irrational use integer arithmetic and square-root comparisons; the number of steps with bounded denominators is $`O(\log N)`$. Filter the norm solutions by the original index ranges, integrality and residue. This also handles singular reductions with repeated roots and signs. Deduplicate a bounded list in a sorting network.

### Linear discriminant

Suppose $`D_*(x)=a x+b`$ with $`a\ne0`$. Write $`P_1(x)=u x^2+v x+w_0`$. As $`u\equiv-2Af_2\bmod p`$, it is nonzero. Express $`u/(2A)=s/t`$ in lowest terms with $`t\gt 0`$. Comparing coefficients at $`x^4,x^3`$ in the discriminant identity shows that $`A s^2/t^2`$ and $`s v/t`$ are integers. Thus $`t^2\mid A`$ and $`t\mid v`$, including for negative $`A`$, while $`p\nmid t`$ and $`t f_2\equiv-s\bmod p`$.

If $`t\gt N/B`$, take the linear lift with denominator $`2A/t`$. Its nonconstant numerator coefficients are $`-u/t,-v/t`$; choose its constant coefficient to be the required least residue. From the bounds for the first vector, the normalized sizes of its denominator, quadratic and linear coefficient on the respective scales $`N,p/B^2,p/B`$ are $`O(s_0N/t)=o(1)`$. Hence the constant-denominator construction needs only $`O(1)`$ lifts. For $`t\le N/B`$ and $`|s|\le p/B^3`$, continued fractions, or Dirichlet approximation, give $`1\le g\le B`$ with $`|gt f_1|_p\le p/B`$, where $`f_1`$ is the local linear coefficient and $`|\cdot|_p`$ is the least absolute residue. The first-power denominator $`gt\le N`$ has quadratic numerator coefficient $`-gs`$ of magnitude at most $`p/B^2`$. This again yields only constantly many lifts and the monograph's constant-denominator evaluation. Both denominators are nonzero modulo $`p`$.

It remains to treat $`|s|\gt p/B^3`$. Put $`E(Z)=Z^2-b`$. Enumerate the integers $`Z`$ for which

```math
x=E(Z)/a,\qquad y=\frac{p a^2 Z-u E(Z)^2-v a E(Z)-w_0 a^2}{2A a^2}
```

are integral and in the ranges $`[0,B)`$ and $`[0,k)`$, truncating the first range to the actual block. The two integrality conditions have fixed degrees and fixed integer moduli for this block. Intersect their $`N^{o(1)}`$ prime-power root classes by the generalized Chinese remainder theorem and then with the boundedly many intervals from the polynomial inequalities. This yields $`N^{o(1)}`$ disjoint progressions $`Z=z_0+q j`$, with $`q\gt 0`$. The actual congruence for $`y`$ holds on every surviving index because $`2A y\equiv -P_1(x)\equiv2A f(x)\bmod p`$ and $`p\nmid2A`$. Different surviving $`Z`$ cannot give the same $`x`$, since $`y\in[0,k)`$ and its residue determine $`y`$ uniquely, and $`2Ay+P_1=pZ`$ then determines $`Z`$. Every retained integer appears since the first auxiliary vanishes on every such pair.

Write the progression length as $`m`$. The polynomial $`x(j)=\alpha j^2+\cdots`$ has $`\alpha=q^2/a\ne0`$. Its values and those of the degree-four polynomial $`y(j)`$ are integers throughout the progression. The coefficient of $`j^4`$ in $`y`$ is $`-(s/t)\alpha^2`$. For $`m\ge5`$, the second and fourth unit-step differences show that $`2\alpha`$ and $`24(s/t)\alpha^2`$ are integers. Therefore $`t\mid6(2\alpha)^2`$, giving absolute quartic coefficient at least $`|s|/24`$. Apply the fourth difference with step $`\lfloor(m-1)/4\rfloor`$. Its magnitude is bounded by $`16N`$ from the range of $`y`$, and equals 24 times the quartic coefficient magnitude times the step to the fourth power. Consequently

```math
m=O(1+(N/|s|)^{1/4})=O(1+(B^3/N)^{1/4}).
```

Direct summation of each such progression already costs only $`N^{(3\beta-1)/4+o(1)}`$ per block. Including all blocks gives exponent $`1-\beta+(3\beta-1)/4=61/92`$.

### Summing the quadratic powers faster

Separate the even and odd progression positions to make the coefficients of the resulting integer-valued quadratic exponent $`a_2j^2+a_1j+a_0`$ integers. Progressions of length at most two are handled directly. For $`w\ne0`$, choose $`L`$ of order the square root of the *uniform upper bound* on the length; this is valid even when the particular length is smaller. Define

```math
Q(T)=\sum_{l=0}^{L-1}w^{a_2l^2+a_1l}T^l.
```

On a full length-$`L`$ group beginning at index $`iL`$, its contribution is $`w^{a_0+a_1iL+a_2i^2L^2}Q(w^{2a_2Li})`$. Evaluate $`Q`$ on all $`O(L)`$ potential arguments together by a product and remainder tree of the linear factors. It works with repeated points. Multiply by the individual weights, select the actual full groups, and handle the last at most $`L`$ positions directly. Negative exponents use the multiplicative inverse of $`w`$. For $`w=0`$ only the possible global exponent zero contributes, available by checking that index directly.

Building all weights takes $`O(L\mathrm{polylog}N)`$ Boolean gates. Fast polynomial arithmetic costs $`L^{1+o(1)}\mathrm{polylog}N`$ gates: represent coefficients in the polynomial basis of $`\mathbb F_{2^r}`$, pack a bivariate integer convolution with slots large enough to avoid carries, then extract parity and reduce by the fixed field polynomial. Newton division by a monic polynomial and the product tree require only logarithmically many levels. Thus each progression of bounded length costs $`N^{(3\beta-1)/8+o(1)}`$, uniformly over all rows. The final exponent is

```math
1-\beta+(3\beta-1)/8=121/184\lt 2/3.
```

### A common leading coefficient removes the per-block overhead

All local translates of the same univariate quadratic have the same leading coefficient $`f_2\bmod p`$. On every remaining linear-discriminant block the fraction $`s/t`$ above is congruent to $`-f_2`$ modulo $`p`$. With $`S_0=C B^{13}/N^5`$ a common upper bound on the normalized first-vector length in this branch, the leading coefficient estimates give

```math
t\le C'\sqrt{S_0}N,\qquad |s|\le C'\sqrt{S_0}p/B^2.
```

The first follows from $`t^2\mid A`$ and $`|A|=O(S_0N^2)`$; the second follows from the nonzero quartic coefficient $`A s^2/t^2`$ of $`P_0`$, bounded by $`O(S_0p^2/B^4)`$. For any two candidate fractions the cross-product difference is a multiple of $`p`$ of magnitude $`O(S_0Np/B^2)=O(p B^{11}/N^4)=o(p)`$. Thus the fractions agree over the rationals on all these blocks. Select one numerator and positive denominator from the first branch that needs the progression method, or use dummy values when it is empty. This choice is made from the computed data for each constant number of edge types.

Split parity and handle progressions shorter than five directly. For any remaining one write $`x(j)=a_2j^2+a_1j+a_0`$ with integer coefficients and $`a_2\ne0`$. Its fourth difference of $`y`$ gives $`t\mid24 a_2^2`$ and, using the unit-step bound on that difference, $`|a_2|\le C\sqrt{Nt/|s|}`$. Factor $`t`$ and form the least positive $`L`$ satisfying $`t\mid24 L^2`$, taking the obvious ceiling of half each residual prime exponent. Then $`L\mid a_2`$ and $`L\ge\sqrt{t/24}`$. Every needed $`a_2`$ is therefore $`\pm mL`$ with $`1\le m\le C'(1+\sqrt{B^3/N})`$, since this branch has $`|s|\gt p/B^3`$. The integer $`L`$ is common to these blocks for this row.

Use the shared prefix table described in the following section only for those possible $`a_2`$, with $`O(B)`$ records at each actual magnitude (discard magnitudes greater than $`CB`$). The circuit can accommodate the row-dependent $`L`$ uniformly: for each permitted multiplier $`m`$ and each dyadic interval $`[2^j,2^{j+1})`$ through $`CB`$, allocate slots for $`O(2^j)`$ possible residues and $`O(1+B/2^j)`$ possible signed indices. Activate the interval containing $`mL`$. Each allocated interval uses $`O(B)`$ slots. Dynamic integer exponents still have $`O(\log N)`$ bits. Build and query all prefixes using the same sort and scan. This costs

```math
O\big(B(1+\sqrt{B^3/N})\mathrm{polylog}N\big)=O((N/B)\mathrm{polylog}N),
```

as $`\beta=8/23\lt 3/7`$. The total circuit size across all blocks and edge types is $`N^{1-8/23+o(1)}=N^{15/23+o(1)}`$.

## Shared quadratic-index sums for every higher degree

For $`h\ge3`$ strengthen the simple uniform theorem to block exponent

```math
\widehat\beta=(h+2)/(I-3/2).
```

Take $`B=N^{\widehat\beta}/(\log N)^2`$ up to integer rounding. If the two returned vectors do not both pass the small-length test, the first has length $`O_h(B^I/N^{h+3})`$. The coefficient of $`x^r`$ in a nonzero normalized discriminant forces length at least $`c_h B^{r/2}/N`$. Since $`B^{I-3/2}/N^{h+2}=o(1)`$, precisely the degree-at-most-two cases remain. The constant and degree-two cases above apply unchanged. In the degree-one case, $`Z^2=ax+b`$ and $`2Ay=pZ-P_1(x)`$ express $`x`$ quadratically and $`y`$ as a polynomial of degree at most $`2h`$ in $`Z`$, each with a fixed integer denominator. Thus the same polynomial-congruence and interval routines give $`N^{o(1)}`$ disjoint progressions in $`Z`$ per block. Split parity to obtain integral coefficients for the quadratic index in the progression position.

The following common table of field sums works for every block of an edge type, since all use the same field element $`w`$. For $`w\ne0`$, a progression with at least three terms has local index $`x(j)=a_2j^2+a_1j+a_0\in[0,B)`$. Here $`a_2\ne0`$, $`|a_2|=O(B)`$, $`|a_1|=O(B)`$, and its length is $`O(B/|a_2|)`$, by finite differences within the bounded interval. Write $`a_1=2a_2 q+s`$, $`0\le s\lt 2|a_2|`$. The progression sum is a single fixed multiplier times an interval sum of $`w^{a_2 t^2+st}`$ for signed $`|t|=O(B/|a_2|)`$. For both signs of $`a_2`$, all possible $`s`$ and all those $`t`$, build the prefix sums at a cost of $`O(B^2\mathrm{polylog}N)`$ gates in total: at magnitude $`a`$ there are $`O(a)`$ residue choices and $`O(B/a)`$ indices per residue. Compute the field powers from their signed exponents and use an ordinary prefix scan. Obtain the two endpoints for each query across all blocks at once by sorting a combined list of table entries and queries, scanning the last available value, then sorting the answers back. The reference indices and all queries have $`O_h(\log N)`$ bits. Process shorter progressions directly and $`w=0`$ by testing the global zero exponent.

For $`h\ge3`$ this choice has $`\widehat\beta\lt 1/3`$, so $`B^2\le N/B`$. The shared table and the individual block algorithms together use $`N^{1-\widehat\beta+o(1)}`$ gates. For $`h=3,4,5`$ the exponents are $`41/51`$, $`77/89`$ and $`123/137`$, respectively. The initial uniform theorem and its comparison table refer to its simpler proof, which does not use these shared prefix sums or bounded Pell enumeration.
