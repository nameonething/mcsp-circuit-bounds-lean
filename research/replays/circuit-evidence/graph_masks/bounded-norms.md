# Bounded norm equations in the quadratic mask proof

For integer inputs of absolute value at most a fixed power of the graph order N, all bounded solutions of

```math
X^2-dY^2=m,\qquad d\ne0,\quad m\ne0,
```

can be listed with $`N^{o(1)}`$ ordinary nonuniform gates, with a zero-validity flag for each unused output slot. The same bound counts the output slots themselves. The coordinate bounds can be any fixed powers of N. The needed arithmetic in logarithmically many bits has polynomial cost in $`\log N`$, apart from divisor generation and the shared nonuniform integer factoring and finite-field root routines in the source monograph. The proof uses only bounded lattice points and has no dependence on the size of a fundamental unit.

Factor $`d=d_0 t^2`$ with signed squarefree $`d_0`$. Replace $`Y`$ by $`tY`$. The gcd $`g`$ of the two new coordinates satisfies $`g^2\mid m`$. Enumerate those divisors and divide out the gcd. The resulting primitive equation is $`u^2-d_0v^2=b`$ with $`b=m/g^2\ne0`$. Treat a zero coordinate directly, and use sign symmetry to assume $`u,v\gt 0`$. Because $`\gcd(u,v)=1`$, $`v`$ is invertible modulo $`|b|`$. Hence $`u=h v\pmod {|b|}`$ for a root $`h^2=d_0\pmod {|b|}`$. Modulus one imposes no condition. At odd primes not dividing $`d_0`$ there are at most two roots per prime power, and at the prime two there are at most four unit roots. A prime common to $`b`$ and the squarefree $`d_0`$ must have valuation exactly one in $`b`$ if there is a solution. Its one residue root is zero. These facts follow by factoring the difference of two squares for units, and by reducing the norm equation modulo the square of a common prime. Factor the modulus, lift roots and recombine them. The number of classes is at most $`4\,2^{\omega(|b|)}=N^{o(1)}`$.

For each root the lattice $`\Gamma=\{(u,v):u\equiv h v\pmod {|b|}\}`$ has determinant $`|b|`$ and known basis $`(|b|,0),(h,1)`$. If $`d_0\gt 0`$, divide the possible positive values of v into dyadic intervals $`Y_0\le v\lt 2Y_0`$. In this band

```math
|u-\sqrt{d_0}v|=\frac{|b|}{u+\sqrt{d_0}v}\le |b|/Y_0.
```

Use a rational r within $`1/(8Y_0^2)`$ of $`\sqrt{d_0}`$, computable by integer square root after scaling. Map a vector to $`(v/Y_0,\,Y_0(u-rv)/|b|)`$. The transformed lattice has covolume one, and all desired points have norm at most four. When $`d_0\lt 0`$, solutions require $`b\gt 0`$ and both coordinates are bounded by $`\sqrt b`$. Dividing them by $`\lfloor\sqrt b\rfloor+1`$ again gives a bounded ball and covolume bounded above and below by positive constants.

Gauss-reduce the two rational basis vectors. The first vector $`b_1`$ has bounded length by the two-dimensional determinant bound. The distance between successive lines parallel to it is $`\delta=\det(\Gamma')/\|b_1\|`$ in the scaled lattice. If $`\delta\gt 4`$, all points in the ball lie on the line through the origin. On that line only the two signed first basis vectors can pull back to primitive integer pairs. If $`\delta\le4`$, both $`\|b_1\|`$ and $`\delta`$ are bounded below by constants. Only constantly many lines meet the ball and each has constantly many points in it. Enumerate their integer coefficients, then test the exact norm equation, gcd, signs, coordinate bounds and the necessary divisibility on undoing both scalings. All reductions and floor comparisons can be performed with logarithmic bit lengths. This completes the algorithm.

For a discriminant equation $`Z^2=ax^2+bx+c`$ with nonzero quadratic coefficient a, set $`X=2ax+b`$, $`Y=2Z`$, and $`m=b^2-4ac`$, $`d=a`$. The images have polynomial magnitude and all inverse changes are checked for exact divisibility. A zero norm with positive square d splits into two linear equations. Other zero-norm cases allow only the origin. Once x,Z are recovered, test the range and original mask. At a given x the true residue y is unique. In fact on the conic parametrization y also determines Z, so two admissible Z at the same x would have to coincide.

The finite replay checks the primitive lattice search, sign restoration, common square factors and bounded filters on 390 norm equations by comparison with a full square grid. It also checks the quadratic power-sum identities against direct field evaluation, including w=0 and w=1. See `check_modular_lifts.py`.
