# A tight complex with spherical and toroidal vertex links

**Bagchi–Datta–Spreer, [Problem 1.13](https://arxiv.org/pdf/1412.0412v2#page=4): no, in dimension three over every field.** [DOI 10.5281/zenodo.25418358](https://doi.org/10.5281/zenodo.25418358) · [Web page](https://aliuyar.dev/math/bagchi-tight-complex-mixed-links/)

[Proof (PDF)](PAPER.pdf) · [TeX](PAPER.tex) · [Signed facets](Bagchi/Example.lean) · [Lean theorems](Bagchi.lean) · [Verification](VERIFICATION.md) · [Sources](SOURCES.md)

One complex $X$ on vertices $0,\ldots,12$ works for all fields $F$. It is a connected normal 3-pseudomanifold with face vector $(13,78,146,73)$. The links at $8,\ldots,12$ are stacked 2-spheres. Those at $0,\ldots,7$ are tori. In particular the link at 12 meets the hypothesis, whereas $\widetilde H_1(\operatorname{lk}_X(0);F)\cong F^2$ rules out a closed homology 3-manifold.

## Why every induced inclusion is injective

Four chains of simplex boundaries join Emch's eight-vertex example to the boundary of a 4-simplex. Their labels make each vertex link change by triangle subdivisions alone. The graph of $X$ is complete. In every link graph we can remove vertices one at a time so the remaining neighbours of each removed vertex form a clique. Each three-clique in that graph spans a triangle **in $X$**, even if the link itself lacks the triangle.

Suppose a cycle supported on $W$ has a filling in $X$. Remove one vertex outside $W$ from the filling at a time. For a 1-cycle the part of the filling through this vertex gives a cycle of link edges. The clique order writes it as a sum of triangle boundaries without introducing any vertices. For a 2-cycle the corresponding link chain is a multiple of the oriented surface cycle. A nonzero multiple needs every other vertex, so the entire global orientation cycle is still available to subtract. The complete graph handles $H_0$, and no boundaries enter degrees $i\ge 3$.

## Reproduce the result

Run from this directory with [Elan](https://github.com/leanprover/elan), Git and Python 3. The first command after `export` fetches the relevant Mathlib cache. `lake build` checks the proof without Python.

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=1
lake exe cache get Mathlib.LinearAlgebra.Finsupp.LinearCombination \
  Mathlib.LinearAlgebra.Quotient.Basic Mathlib.Data.List.Sublists Mathlib.Tactic.Eval
lake build
python3 -B verify.py
```

Start with [`Bagchi.counterexample`](Bagchi.lean) for the named example and [`Bagchi.explicit_witness`](Bagchi/Interface.lean) for a statement using only Lean and Mathlib constants. The latter quantifies the complex **before** the field. The [verification notes](VERIFICATION.md) match the definitions to the source and give the replay commands. The [literature comparison](SOURCES.md) separates the recognition problem from the classification of tight manifolds.
