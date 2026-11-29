# Degree-free approximate cover recovery for arbitrary nonlinear encoders

Let $`V`$ contain $`N\ge1`$ vertices, and $`H`$ be any simple graph on $`V`$. A public evaluator $`E:2^V\to\mathcal A`$ takes at most $`M`$ different values. A hidden decoder gives $`F=d\circ E`$ with $`F(\varnothing)=0`$ and $`F(\{u,v\})=1`$ on every edge $`uv`$. Write $`S`$ for the essential variables, $`J=V\setminus S`$ for the ignored variables and $`P=\{v:F(\{v\})=1\}`$. Every neighbor of $`J`$ belongs to $`P`$. Let $`K\le\min(M,N)`$ be the number of distinct singleton addresses $`E(\{v\})`$.

**Theorem.** For fixed $`0\lt \epsilon\le1`$, a deterministic algorithm returns a verified cover of size at most $`|S|+\epsilon N`$ in time
```math
\mathrm{poly}_{\epsilon}(N)\,
2^{O_{\epsilon}((1+\log M)(1+\log K))}
```
times the polynomial cost of evaluating $`E`$. In particular, the algorithm is polynomial-time for arbitrary nonlinear $`E`$ with $`M\le2^{O(\sqrt{\log N})}`$. There is no degree restriction. A sufficient promise involving the hidden ignored variables replaces $`\lfloor\log_2 M\rfloor`$ in the algorithm by a smaller, explicitly defined dimension.

The result uses two properties specific to address evaluators. An equality of two addresses certifies a negative prediction when its auxiliary vertices are ignored. Singleton labels can then be propagated to every vertex sharing that address.

## A one-sided predictor

For $`T\subseteq V`$, define $`h_T(v)=0`$ if $`v\in T`$. Otherwise define
```math
h_T(v)=1 \quad\Longleftrightarrow\quad
\{E(X):X\subseteq T\}\cap\{E(X\cup\{v\}):X\subseteq T\}=\varnothing.
```
Both address sets are obtained by enumerating $`2^{|T|}`$ inputs. If $`T\subseteq J`$, then $`h_T(p)=1`$ for every $`p\in P`$. All addresses in the first family decode to zero and all in the second decode to one when $`v=p`$.

Define $`d_J`$ as the largest $`|A|`$ for which $`A\subseteq J`$ and $`E`$ is injective on the full subcube $`2^A`$. It satisfies $`d_J\le D=\lfloor\log_2 M\rfloor`$. For any $`B\subseteq J`$, at most $`d_J`$ held-out members $`v\in B`$ have $`h_{B\setminus\{v\}}(v)=1`$. Indeed their two $`v`$-faces have disjoint address images. Thus for each such $`v`$, its input bit is a function of the address on $`2^B`$. The address determines all those bits simultaneously, making $`E`$ injective on the subcube supported just on those vertices.

Given any probability distribution $`\nu`$ on $`J`$, take $`m+1`$ independent draws. Condition on their unordered multiset. When the held-out value is repeated, it occurs in the training set and receives label zero. Other erroneous occurrences correspond to distinct recoverable coordinates on the same subcube of distinct draws. Thus
```math
{\mathbb E}_{T}\Pr_{v\sim\nu}[h_T(v)=1]\le\frac{d_J}{m+1}.
```
Here $`T`$ is the set of the first $`m`$ draws. This is a direct recoverability count and needs no learned decoder or two-sided classifier.

One immediate corollary is especially simple. If a supplied upper bound $`d`$ on $`d_J`$ is constant, enumerate all training sets of size at most $`\lceil d/\epsilon\rceil`$ in $`V`$. The uniform distribution on nonempty $`J`$ proves that one of these predicts at most $`\epsilon N`$ ignored coordinates positively and misses no $`p\in P`$. The resulting deterministic runtime is $`N^{O(1+d/\epsilon)}`$, with unrestricted range and degree. For $`J=\varnothing`$, any verified cover has size at most $`|S|=N`$. A public sufficient condition is that $`E`$ has a collision on each zero-anchored $`(d+1)`$-coordinate subcube. This can be tested directly in polynomial time for fixed $`d`$. For example, mapping every pair to one of its singleton addresses enforces $`d\le1`$ even with all singleton addresses distinct and arbitrary outputs on larger sets.

## A pool with one ignored representative for most ignored vertices

Partition the vertices into their $`K`$ singleton-address classes and order each class. Choose $`t=\lceil4/\epsilon\rceil`$ indices $`i_1,\ldots,i_t`$ from $`0,\ldots,N-1`$. In each class of size $`s`$, index $`i`$ selects the vertex at position $`i\bmod s`$ using zero-based positions. This creates a public pool of at most $`tK`$ distinct vertices.

To prove existence of a good index tuple, take the indices independently and uniformly. Every member of a class of size $`s`$ has probability at least $`\lfloor N/s\rfloor/N\ge1/(2s)`$ in each draw. If the class contains $`j`$ ignored vertices, the probability all are missed is at most $`(1-j/(2s))^t`$. The expected ignored mass in missed classes is at most
```math
\sum_{\text{classes}}j(1-j/(2s))^t
\le \sum_{\text{classes}}\frac{2s}{t+1}
\le \frac{\epsilon N}{2}.
```
The middle inequality uses $`x(1-x)^t\le1/(t+1)`$ on $`[0,1]`$. Independence between different classes is unnecessary. The deterministic algorithm enumerates the $`N^t`$ index tuples.

Fix one tuple that attains the mean bound. For every class that has an ignored pool representative, select one such $`w_a`$ in the proof and give it weight $`j_a`$, the number of ignored vertices in the whole class. These vertices and weights are hidden. If their total weight is positive, normalize and apply the one-sided predictor estimate. With $`m=\lceil 2D/\epsilon\rceil`$ there is a set $`T`$ of at most $`m`$ such ignored pool representatives for which the sum of the weights of misclassified $`w_a`$'s is at most $`\epsilon N/2`$. If there is no such weight, $`T=\varnothing`$ suffices.

For every candidate $`T`$ in every pool, classify a class as positive exactly when **all** its pool representatives have $`h_T=1`$. Let $`Q`$ be the union of the positive classes. Under the correct choices, every true positive is in $`Q`$ because every member of its singleton-address class is a true positive. Each hit class incorrectly marked positive must have misclassified its chosen ignored $`w_a`$. The unhit classes cost at most the first half of the error allowance. Consequently $`P\subseteq Q`$ and $`|Q\cap J|\le\epsilon N`$.

Add both ends of every edge uncovered by $`Q`$. Under the correct choices, any such edge has both ends in $`S`$, since every neighbor of $`J`$ is in $`P\subseteq Q`$. This incurs no further ignored vertices and proves the cover bound. The algorithm returns the smallest verified cover over all trials and needs none of the hidden data. For the incidence problem with a supplied trial budget, enumerate all budgets as in the monograph.

There are at most $`(1+tK)^m`$ training subsets per index tuple. Each predictor needs at most $`O(tK\,2^m)`$ address evaluations and polynomial table processing. This yields the stated bound. If an upper bound $`d`$ on $`d_J`$ is supplied, use $`m=\lceil2d/\epsilon\rceil`$ to replace the $`(1+\log M)`$ factor in the exponent by $`1+d`$.

The same predictor also improves the randomized result for **every** polynomial range. One may instead sample $`m`$ vertices uniformly without replacement from all $`V`$, enumerate their possible ignored subsets and use $`h_T`$ on all vertices. Conditional on $`k`$ truly ignored sampled points, the same leave-one-out count bounds the expected mistakes by $`|J|d_J/(k+1)`$. The hypergeometric identity from the earlier nonlinear-encoder note gives an unconditional bound at most $`d_J(N+1)/(m+1)`$. Taking $`m=O((1+D)/\epsilon)`$ and applying Markov gives success probability at least $`2/3`$, with arbitrary graph degrees. If fewer than $`m`$ vertices exist, use the full vertex set.

For $`M=N^{\Theta(1)}`$ and $`K=N^{\Theta(1)}`$ the deterministic bound remains quasipolynomial in general. The proof above gives a subpolynomial-range theorem and a promised-dimension theorem. It does not derive the unrestricted deterministic coefficient.

## Finite replay

Run **python -B check_one_sided.py**. For all 6,561 three-input encoders with ternary addresses and every decoder giving zero at the origin, the checker tests every ignored training subset and every held-out subcube whenever the positive edge graph is nonempty. This gives 15,552 fitted graph/decoder instances. The pool algorithm is tested on 159 additional fitted instances and a specific example in which an essential negative and an ignored coordinate share each of two singleton classes. Treating the two essential negatives as ignored destroys a genuine positive prediction in that example. The correct pool choices retain it. A nonlinear eight-vertex example has all eight singleton addresses distinct and dimension one on the full evaluator.
