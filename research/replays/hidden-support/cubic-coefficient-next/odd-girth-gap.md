# The cubic gap persists at any fixed odd girth

Let the original connected cubic graph G have n vertices and m=3n/2 edges. Fix a positive integer s and insert 2s new vertices along each edge to obtain J. Each old edge has become a path of 2s+1 edges. The number of vertices of J is (1+3s)n.

An independent set of old vertices extends by s internal vertices on each path. Conversely, if the selected old vertices form a set B spanning p old edges, at most sm−p internal vertices can be selected. A path with both ends selected loses one internal place. Delete one endpoint of each old edge spanned by B. This yields an independent set of G with size at least the size of the supplied J-set minus sm. In particular α(J)=α(G)+sm.

Form a cubic graph K from two disjoint copies of J. Along each subdivided path pair its internal positions (1,2),(3,4),…,(2s−1,2s). For each pair add the two cross-copy edges from each first position to the other copy's second position. Thus every internal vertex gains one neighbor, while the old vertices already have degree three. The graph is connected, simple and cubic.

Projection to J is a graph homomorphism, and each copy contains J. Every odd cycle of K projects to an odd closed walk in J and hence contains an odd cycle in its image. Therefore the odd girth of K equals that of J. Uniform subdivision gives odd girth at least 3(2s+1), and bipartite input stays bipartite.

Copying an independent set of J into both layers gives an independent set of K by the projection. Conversely restrict any independent set of K to its larger layer. Thus α(K)=2α(J), and the projected deficit on J is at most half the deficit on K. The preceding path operation transfers that deficit to G.

For the monograph's one-bit writer, a wide gate overhead of cN on double subdivisions of these K produces a K-independent set within 4c|V(K)| of optimum. The inferred G-set is within 4c(1+3s)n of optimum. The published cubic source gap used by the monograph rules out an additive constant smaller than δ₃/2 per core vertex unless P=NP. Consequently the infimum one-bit coefficient on the odd-girth promise at least 3(2s+1) is at least δ₃/[8(1+3s)] under P≠NP. The same lower bound applies to a weaker odd-girth promise. It is positive for every fixed odd-girth threshold. The argument applies to the monograph's one-bit recovery guarantee. Extending that recovery to unrestricted polynomial-range encoders at linear surplus is open. [Chlebík and Chlebíková, proof of Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf)

The companion checker verifies degrees, projection, odd girth and the independent-set identities on finite test cases.
