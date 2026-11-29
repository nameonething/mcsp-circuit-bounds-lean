# A one-bit incidence writer for cubic cores with long odd cycles

Let $`G`$ be a connected simple cubic graph on $`n`$ vertices. Replace each edge by a path with three edges to obtain the monograph's graph $`H`$ on $`N=4n`$ vertices. An independent set $`I`$ in $`G`$ yields a one-bit OR writer with exactly $`\tau(H)-1+\alpha(G)-|I|`$ wide gates. Complement $`I`$ in the core, extend that cover with one internal vertex on each path, and OR the resulting inputs. The equality follows from $`\tau(H)=3n/2+n-\alpha(G)`$.

The table gives attained coefficients $`c`$ in the bound $`\tau(H)-1+cN`$. Odd girth is the length of a shortest odd cycle, with value infinity for bipartite graphs. Short even cycles may occur in arbitrary numbers.

| Condition on the core | Independent density supplied by the radial construction | Attained $`c`$ |
|---|---:|---:|
| Every connected cubic graph | Existing two algorithms with narrower fixed slack | $`1000007/60676744=0.016480894229\ldots`$ |
| Odd girth at least 19 | $`0.4053`$ | $`1766528759/111911880000=0.015784997616\ldots`$ |
| Odd girth at least 43 | $`0.4240`$ | $`20216759/1398898500=0.014451912701\ldots`$ |
| Odd girth at least 203 | $`0.4295`$ | $`104897459/7460792000=0.014059828903\ldots`$ |

The all-core row refines the monograph's explicitly named $`1429/86664`$ using the same published approximation guarantees. The odd-girth rows use a direct independent-set construction proved below. The construction also gives a computable certificate for graphs containing short odd cycles. The optimum coefficient for all connected cubic cores remains open.

## The conversion from independent density to wide gates

Write $`x=\alpha(G)/n\le1/2`$, $`r=6/7-10^{-6}`$, and $`q=0.932599`$. Berman and Fujito give a deterministic independent set of size at least $`rxn`$. Halperin, Livnat and Zwick give a randomized $`0.9326`$ guarantee for cubic MaxCut using an SDP and local improvements. Their four-vector numerical optimization is a published input to the coefficients here. A maximum independent set cuts $`3\alpha(G)`$ edges. From a cut with $`C`$ crossing edges, remove one endpoint of each uncut edge. The surviving larger side has size at least $`(n-(3n/2-C))/2`$. These algorithms consequently give independent density at least $`\max(rx,3qx/2-1/4)`$ with the fixed slack in $`q`$.

For the deterministic cut guarantee, use the monograph's fixed-error hyperplane derandomization. The HLZ improvement lower bound is a sum of bounded scores, each determined by the signs of at most four Gaussian linear forms. Such a score is a sum of at most sixteen constants times indicators of signed orthant patterns. The cited Gaussian pseudorandom generator fools each intersection of at most four halfspaces to any fixed accuracy with logarithmic seed length for fixed accuracy and four halfspaces. Enumerate seeds, run the local improvement, and keep the best actual cut. The resulting additive loss $`O(\varepsilon n)`$, including SDP precision, fits the strict $`10^{-6}`$ ratio slack since $`\mathrm{MaxCut}(G)\ge3n/4`$. The new radial branch below uses a separate elementary derandomization. [Berman–Fujito](https://doi.org/10.1007/s002240000113) · [Halperin–Livnat–Zwick, §§3.1 and 3.2](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf) · [Gaussian pseudorandom generator](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.4)

If a third deterministic branch supplies independent density $`L`$, the attained coefficient is at most
```math
\frac14\max_{0\le x\le1/2}
  \min\{(1-r)x,\ 1/4-(3q/2-1)x,\ x-L\}.
```
Without the third term the maximizer is $`1/[4(3q/2-r)]`$. For all three structural rows in the table it is $`(L+1/4)/(3q/2)`$, giving $`c=((L+1/4)/(3q/2)-L)/4`$. The unrestricted symbolic limit from taking $`r\uparrow6/7,\ q\uparrow0.9326`$ already follows from the monograph's two algorithms.

## Positive profiles on every cubic graph

Fix an integer $`R\ge1`$. Put $`\lambda=1/\sqrt2`$, $`\phi=\pi/(R+2)`$, $`f_t=\sin((t+1)\phi)`$ for $`0\le t\le R`$, and $`f_{R+1}=0`$. Put $`g_t=\lambda^t f_t`$ on this interval and $`g_t=0`$ for $`t\gt R`$. For each vertex $`v`$ define the positive radial profile $`p_v(u)=g_{d(v,u)}`$. Its normalized version is $`\widehat p_v=p_v/\|p_v\|`$.

**Lemma 1.** Every edge $`vw`$ satisfies
```math
\widehat p_v\cdot\widehat p_w\ \ge\ C_R
    =\frac{2\sqrt2}{3}\cos\frac{\pi}{R+2}.
```

**Proof.** Distances to $`v,w`$ differ by at most one. Let $`N_t`$ count vertices at distances $`(t,t+1)`$ or $`(t+1,t)`$. Every vertex strictly closer to $`v`$ has a shortest path to $`v`$ through vertices strictly closer to $`v`$. The same holds for $`w`$. Each nonroot parent has at most two children, and each root has at most two children outside the edge $`vw`$. Hence $`N_0=2`$ and $`N_{t+1}\le2N_t`$. In particular $`a_t=N_t/2^t`$ is nonincreasing. Vertices at equal distances contribute $`2(1-C_R)g_t^2\ge0`$ to
```math
2p_v\cdot p_w-C_R(\|p_v\|^2+\|p_w\|^2).
```
The unequal-distance part is $`\sum_{t=0}^R a_t D_t`$, where
```math
D_t=2\lambda f_tf_{t+1}-C_R(f_t^2+\lambda^2 f_{t+1}^2).
```
The ratios $`z_t=\lambda f_{t+1}/f_t`$ strictly decrease down to zero. This follows from $`\sin^2s-\sin(s-\phi)\sin(s+\phi)=\sin^2\phi`$. Initially $`z_0=2\lambda\cos\phi\in[\lambda,1/\lambda]`$. The function $`2z/(1+z^2)`$ is at least $`2\lambda/(1+\lambda^2)\ge C_R`$ throughout that interval. As $`z`$ declines below $`\lambda`$, the function decreases. Consequently $`D_t`$ changes sign at most once, from positive to negative. The path sine recurrence gives
```math
\sum_{t=0}^R f_tf_{t+1}=\cos\phi\sum_{t=0}^R f_t^2,\qquad
\sum_{t=0}^R f_{t+1}^2=\sum_{t=0}^R f_t^2-f_0^2.
```
Thus $`\sum_tD_t=C_R\lambda^2f_0^2\ge0`$, and every prefix sum of the $`D_t`$ is nonnegative. Summation by parts against the decreasing nonnegative $`a_t`$ proves the desired inequality before normalization. Finally $`\|p_v\|^2+\|p_w\|^2\ge2\|p_v\|\|p_w\|`$. $`\square`$

## Gaussian local maxima and odd girth

Assign the signed unit profile $`a_v(u)=(-1)^{d(v,u)}\widehat p_v(u)`$ to each vertex. Draw independent standard normals $`Z_u`$, and select $`v`$ precisely when $`a_v\cdot Z\gt a_w\cdot Z`$ at all three neighbors. Adjacent vertices cannot both be selected. Each score difference is nonzero as a linear form, since its two terms have opposite signs at coordinate $`v`$.

Call the edge $`vw`$ **clean at radius $`R`$** if there is no $`u`$ satisfying $`d(v,u)=d(w,u)\le R`$. Call $`v`$ clean if each incident edge is clean. An equal-distance witness at distance $`t`$ gives an odd closed walk of length $`2t+1`$, which contains an odd cycle of at most this length. Thus odd girth greater than $`2R+1`$ makes every vertex clean.

**Lemma 2.** At each clean vertex the selection probability is at least
```math
P_R=\frac12-\frac{3}{2\pi}\arcsin\sqrt{\frac{3(1-C_R)}8}.
```

**Proof.** At a clean vertex $`v`$, multiply each ambient coordinate $`u`$ by $`(-1)^{d(v,u)}`$. This orthogonal transformation sends $`a_v`$ to $`\widehat p_v`$ and each neighbor vector $`a_w`$ to $`-\widehat p_w`$. Indeed on the support of $`p_w`$ the two distances have opposite parity. The normalized difference directions $`b_w=(a_v-a_w)/\|a_v-a_w\|`$ become the directions of $`\widehat p_v+\widehat p_w`$. These bisect the angle between the two unit vectors. By Lemma 1 each lies within $`\delta=\tfrac12\arccos C_R`$ of the same unit axis.

For three unit vectors $`b_1,b_2,b_3`$ in this cone,
```math
\sum_{i\lt j}\|b_i-b_j\|^2=9-\|b_1+b_2+b_3\|^2\le9\sin^2\delta.
```
Every squared half-chord is at most $`\sin^2\delta\le1/2`$. The function $`s\mapsto\arcsin\sqrt{s}`$ is concave on this interval. Jensen's inequality and the chord formula bound the mean of the three pairwise angles by $`2\arcsin((\sqrt3/2)\sin\delta)`$.

For any three nonzero centered Gaussian linear forms with normalized directions $`b_i`$, the probability of three positive signs is exactly
```math
\frac12-\frac1{4\pi}\sum_{i\lt j}\angle(b_i,b_j).
```
To verify it, expand the product of the three positive-sign indicators. Odd sign moments vanish by joint negation, and a pair of directions a given angle apart has unequal signs with probability that angle divided by $`\pi`$. This proof includes linearly dependent directions. Substitution of $`\sin^2\delta=(1-C_R)/2`$ proves the claim. $`\square`$

The probability statement also gives a fractional coloring of weight at most $`1/P_R`$ on every all-clean graph, by scaling the distribution on independent sets. The limiting density
```math
P_\infty=\frac12-\frac{3}{4\pi}\arccos\frac{1+2\sqrt2}{4}
          =0.429824515682\ldots
```
was previously obtained by Gaussian local maxima on the cubic tree. Csóka, Gerencsér, Harangi and Virág obtain $`0.4361`$ under large ordinary girth with a more involved selection rule. Harangi and Virág also analyze local maxima of Gaussian eigenvectors in vertex-transitive graphs. The Voronoi-shell proof above gives the tree benchmark at large odd girth with explicit finite radii and without transitivity. Kardoš, Kráľ and Volec's Theorem 8 addresses this odd-girth distinction by a different construction. Their theorem gives $`(3-6/(g+1))/8`$ at odd girth $`g`$. [Csóka–Gerencsér–Harangi–Virág](https://arxiv.org/abs/1305.3977) · [Harangi–Virág](https://arxiv.org/abs/1308.5173) · [Kardoš–Kráľ–Volec, Theorem 8](https://arxiv.org/pdf/1010.3415)

## Deterministic writer and an instance certificate

For any graph, use the actual signed difference directions in the orthant identity. The sum
```math
P(G)=\frac1n\sum_{v\in V}
\left(\frac12-\frac1{4\pi}\sum_{\{i,j\}\subset N(v)}
   \angle\left(\frac{a_v-a_i}{\|a_v-a_i\|},\frac{a_v-a_j}{\|a_v-a_j\|}\right)\right)
```
is the expected independent density. It is computable to arbitrary fixed additive accuracy in polynomial time. If a fraction $`\gamma`$ of vertices are clean, $`P(G)\ge\gamma P_R`$. The exact score also credits the other vertices. For every fixed $`R`$ and $`\eta\gt 0`$, a deterministic polynomial-time algorithm attains density at least $`P(G)-\eta`$. Its runtime constants grow rapidly with $`R`$.

Each local indicator depends on at most $`D=1+3(2^{R+1}-1)`$ normal coordinates in the radius-$`(R+1)`$ ball. Couple the normals with a finite rational grid. Clipping at a fixed integer $`M`$ costs at most $`D/M^2`$ in probability by the variance bound and a union bound. Round coordinate values to a rational grid of mesh $`h`$. Away from clipping this changes each normalized difference score by at most $`h\sqrt D`$ by Cauchy–Schwarz. A standard normal lies within that distance of zero with probability at most $`\sqrt{2/\pi}\,h\sqrt D`$. Three comparisons give three such terms. Approximate the grid probabilities by rationals within total variation $`\eta/(4D)`$ for one coordinate, adding at most $`\eta/4`$ jointly. Taking $`D/M^2\le\eta/4`$ and $`3h\sqrt D\le\eta/4`$ makes the total loss smaller than $`\eta`$ for every local event. The grid parameters are fixed and computable. Gaussian interval probabilities can be approximated by integration to the requested accuracy.

Assign one discrete vertex label at a time to maximize the conditional expected total number of local maxima. Each conditional probability is an exact rational sum over at most $`D`$ positions with fixed finite alphabets. Each comparison involves real algebraic coefficients, since $`\sin((t+1)\pi/(R+2))`$ and all normalizations are algebraic. Exact order and ties are decidable. The final independent set has at least the discretized expectation. The declared densities in the table lie strictly below the proved Gaussian lower bounds, leaving the slack required for the deterministic writer.

For example, $`C_{19}\square K_2`$ is nonbipartite and contains nineteen squares. Its odd girth is 19. At $`R=8`$ its computed $`P(G)`$ is approximately $`0.45578612`$, compared with $`P_8\approx0.40539219`$. The finite checker also splices distinct odd prisms across two removed rungs to obtain an 80-vertex example with many squares and the same odd girth.

## Replay

Run **python check_cubic.py** from this directory. The script certifies the density bounds and allowable coefficients using rational arithmetic. It uses $`333/106\lt \pi\lt 355/113`$, the degree-six lower Taylor bound for cosine, and the bound $`\arcsin z\le z+z^3/[6(1-z^2)]`$ for $`0\le z\lt 1`$. The last inequality follows because every inverse-sine series coefficient beginning with the cubic is at most $`1/6`$.

The script enumerates all 71 labelled connected simple cubic graphs on four or six vertices. Across four radii it checks 2,544 edge cosines and compares every Gaussian expected size with an exact maximum independent set. A separate integer-weight toy distribution exhausts 4,496 label assignments and verifies conditional expectation on every graph. Graph-level floating-point examples illustrate the analytic lemmas. The rational coefficient assertions use the proved inequalities.
