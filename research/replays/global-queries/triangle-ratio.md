# Certifying the triangle local score by rational intervals

For the standard Gaussian random-hyperplane rounding of the triangle-strengthened cubic MaxCut SDP, a vertex on an inequality triangle has local expected-score to SDP ratio at least **119/125 = 0.952**. The finite inequality is certified for the continuum by interval enclosure. No floating-point calculation enters the certificate. The specific local score used here is the sum of the vertex's allocated initial cut score and its expected potential contribution, with coefficients $1/3$ on two uncut edges and $16/15$ on three uncut edges. The companion note derives the deterministic local-improvement bound for exactly these weights. The nontriangle estimate in the overall approximation uses the published Halperin–Livnat–Zwick bound. [Their algorithm and SDP](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf)

## Dropping the four-sign probability

Let $i,j,k$ be unit vectors at the vertices of an inequality triangle, and $l$ the third neighbor of $i$. Write $`\theta_{ab}=\arccos(a\cdot b)`$, $`\theta=\theta_{il}`$ and $`2t=\theta_{jk}`$. The SDP has

```math
i\cdot j+i\cdot k+j\cdot k=-1.
```

This face is valid for an optimum cut because a monochromatic triangle permits a strictly improving single-vertex flip. The usual metric inequalities on triples include $i\cdot j+i\cdot l+j\cdot l\ge-1$ and the analogous one with $k$. They are valid for all sign cuts and can be imposed explicitly. The local SDP value is

```math
S=2/3+(1-\cos\theta)/4.
```

Let $`p_2,p_3`$ be the probabilities of precisely two or three uncut edges incident to $i$. For a given neighbor pair $a,b$, the probability that both its incident edges are uncut equals $`1-(\theta_{ia}+\theta_{ib}+\theta_{ab})/(2\pi)`$. Indeed three rounded signs either all agree or have exactly two disagreeing pairs. The expected number of pairs of uncut edges at $i$ is $`p_2+3p_3`$. The potential contributes at least one third of this since $16/15\ge1$. The initial hyperplane triangle contribution at $i$ is $`(\theta_{ij}+\theta_{ik}+\theta_{jk})/(3\pi)+\theta/(2\pi)`$. Adding and cancelling terms gives the lower bound

```math
E=1+\frac{2t+\theta-\theta_{jl}-\theta_{kl}}{6\pi}.
```

## Bounding the sum of two angles

Suppose $`a=\cos t\gt 0`$ and let $u=(j+k)/(2a)$. The triangle face gives $i\cdot u=-a$. Thus $\angle(i,-u)=t$. Put $\psi=\angle(-u,l)$, so $\psi\ge|\theta-t|$. The two dots $j\cdot l,k\cdot l$ equal $z\pm d$, where $z=-\cos t\cos\psi$ and $|d|\le\sin t\sin\psi$. If $z\le0$, $\arccos(z+d)+\arccos(z-d)$ increases with $|d|$; if $z\ge0$, it decreases. Differentiate on the interior and extend by continuity at the endpoints. At the maximal spread for $\psi\le\pi/2$, the angles come from a common great circle. This yields the upper envelope

```math
G(t,\psi)=\begin{cases}
2\pi-2\max(t,\psi),&0\le\psi\le\pi/2,\cr
2\arccos(-\cos t\cos\psi),&\pi/2\le\psi\le\pi.
\end{cases}
```

The envelope is nonincreasing in $\psi$. If $t=\pi/2$ then $j=-k$ and the sum of their angles to $l$ equals $\pi$ directly. A further upper estimate follows from the two metric inequalities. Their average gives $z=(j+k)\cdot l/2\ge\cos^2 t-1-\cos\theta$. Wherever this lower bound is nonnegative, the sum of the two angles is at most twice its arccosine.

## Exact coverage

The verifier partitions $`(t/\pi,\theta/\pi)\in[0,1/2]\times[0,1]`$ into closed squares of side $1/L$ at $L=2048$. For cell $(i,j)$ the distance between its coordinate intervals is $d/L$, with $d=\max(0,j-i-1,i-j-1)$. If $d\le L/2$, use the upper bound $(2L-2\max(i,d))\pi/L$ for the angle sum. This remains valid across the two branches by monotonicity in $\psi$. Otherwise lower-bound the argument of arccosine by $\cos((i+1)\pi/L)\cos((L-d)\pi/L)$. For the metric improvement use the lower bound $\cos^2((i+1)\pi/L)-1-\cos(j\pi/L)$. The case $j=-k$ in the vector notation belongs to the final $t$ cells, whose angular upper bound includes $\pi$.

The code encloses the cosine grid in integers scaled by $10^{10}$. The identity $\pi/4=4\arctan(1/5)-\arctan(1/239)$ and alternating series certify both chosen rational bounds for $\pi$. The cosine Taylor series, monotonicity on $`[0,\pi]`$, exact rational inputs, and outward rounding give the grid enclosures. An integer binary search finds an upper angle index for each arccosine. For an angle-sum upper index $A$, the numerator obeys $E\ge(6L+2i+j-A)/(6L)$. The denominator obeys $S\le(11-3\cos((j+1)\pi/L))/12$, using the lower cosine enclosure.

All 2,097,152 cells satisfy $E/S\ge119/125$ by integer cross-multiplication. The weakest interval lower bound in the replay is $62988281250/66160506163$ at $(i,j)=(0,1570)$. The angular local bound and the previously published nontriangle estimate enter separately in the final graph coefficient.
