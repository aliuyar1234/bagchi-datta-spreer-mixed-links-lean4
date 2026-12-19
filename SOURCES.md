# Bagchi's link question and related results

**The question is about recognizing a manifold.** The starting complex need not be a manifold, a pseudomanifold or even pure. A single example in dimension three suffices to refute the universal statement. The construction in [the paper](PAPER.pdf) works even with purity, normality and a global orientation.

## Original statement and definitions

Bhaskar Bagchi, Basudeb Datta and Jonathan Spreer, [*Tight triangulations of closed 3-manifolds*](https://doi.org/10.1016/j.ejc.2015.12.006), European J. Combin. **54** (2016), 103–120. In [arXiv:1412.0412v2, p. 4](https://arxiv.org/pdf/1412.0412v2#page=4):

> **Problem 1.13 (Bagchi).** Let $X$ be an $F$-tight simplicial complex such that the link in $X$ of some vertex is an $F$-homology $(d-1)$-sphere. Then prove or disprove: $X$ must be a triangulation of a closed $F$-homology $d$-manifold.

The first paragraph of §1 fixes finite abstract complexes, simplicial homology over a field and $X[W]=\{s\in X:s\subseteq W\}$. [Definition 1.1](https://arxiv.org/pdf/1412.0412v2#page=2) requires connectedness and injectivity of the inclusion on ordinary homology for every induced subcomplex. Notation 2.1 gives the vertex link. The remark after the problem records the positive cases $d=1,2$ (Theorem 3.5 for $d=2$).

Bagchi's [Oberwolfach problem, p. 361, item 3](https://ems.press/content/serial-article-files/46551#page=77) in *Geometric and Algebraic Combinatorics*, [OWR 5/2015](https://doi.org/10.4171/OWR/2015/5), says “Open for $d\ge 3$.” This dates the question. It does not establish its subsequent status.

For the local convention see Datta and Murai, [*On stacked triangulated manifolds*, §2](https://arxiv.org/pdf/1407.6767v3#page=2). An $F$-homology $r$-sphere has the homology of a sphere in the link of **every** face, including the empty one, with dimension $r-|s|$ at $s$. In a closed $F$-homology $r$-manifold every vertex link is such an $(r-1)$-sphere. Equivalently the link tests hold for all nonempty faces, since taking links successively at $v$ and $s\setminus\{v\}$ gives the link at $s$. The good link here is even a triangulated 2-sphere. At the bad vertex the cone neighbourhood gives nonzero local homology in degree 2, which also rules out the topological interpretation.

## What earlier examples and later work establish

| Source | Distinction |
|---|---|
| [Bagchi–Datta–Spreer, Examples 6.5 and 6.6](https://arxiv.org/pdf/1412.0412v2#page=20) | Emch's example is tight over every field, but **all** eight links are tori. Example 6.6 uses a projective plane in a link to test a proposed extension of Theorem 3.5. A projective plane is not an $F$-homology 2-sphere over any field. |
| [Datta–Nilakantan, Example 4](https://arxiv.org/pdf/math/0701038v2#page=7) | Under the relabelling $0,\ldots,7\mapsto 1,2,3,6,4,7,8,5$, the 28 tetrahedra of the starting chain $P$ are exactly $N_1$. The paper gives direct checks of this chain's properties. No printed list of group generators is needed. |
| [Bagchi–Datta–Spreer, Theorem 1.2](https://arxiv.org/pdf/1601.00065v2#page=2) | This settles **Conjecture 1.12**. Its hypothesis already says that the input triangulates a closed 3-manifold. |
| [Iriye–Kishimoto, Theorem 1.2](https://arxiv.org/pdf/2302.02532v2#page=2) | Tightness implies Golodness. The converse in Corollary 1.3 uses a closed connected orientable manifold. |
| [Kishimoto–Stanley–Valenzuela Ruiz, Theorem 3.2](https://arxiv.org/pdf/2604.16739#page=2) (2026) | The equality criterion for moment-angle complexes assumes a triangulated closed $F$-orientable manifold. |
| [Ferudun, OWR-13490-013](https://doi.org/10.5281/zenodo.23477149) (2026, preprint) | Component symmetry in dimension at most two. The four-vertex disk addresses the [conjecture on p. 299](https://ems.press/content/serial-article-files/46551#page=15) and fails tightness. The problem here is on p. 361. |
| [Seamons, *A Counterexample to the Kühnel–Lutz Strong Minimality Conjecture*](https://doi.org/10.5281/zenodo.25072887) (2026, preprint) | Compares face counts of triangulations of the same manifold. This concerns strong minimality, not recognition. |

## Search boundary, 19 December 2026

I found no earlier resolution or overlapping assignment in the material checked. The search included the original wording, the authors' names with “Problem 1.13”, tight pseudomanifolds with spherical vertex links, [the 11 citing records returned by OpenAlex](https://api.openalex.org/works?filter=cites:W2220704490&per_page=50), arXiv, DataCite/Zenodo and EulerSolve. The two tracker branches and the visible research assignments showed no duplicate beyond this reservation. Index coverage, unpublished work and private branches limit that conclusion. I found no recent explicit statement confirming continued openness. No priority claim depends on the search.
