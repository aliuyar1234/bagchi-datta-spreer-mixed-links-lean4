# Verification of the counterexample

**Lean checks the negation of [Problem 1.13](https://arxiv.org/pdf/1412.0412v2#page=4) by the simplicial link criterion.** No computation outside Lean enters the proof. The classification of all thirteen links up to homeomorphism and the translation to local homology of the geometric realization are additional arguments in the [paper](PAPER.pdf).

## Which statement to inspect

In [`Bagchi.lean`](Bagchi.lean), `counterexample F` exhibits a fixed complex for an arbitrary `F : Type*` with `[Field F]`. It proves the complex is simplicial, pure of dimension three, has exactly the vertices 0 through 12, is $F$-tight, has an $F$-homology 2-sphere at 12 and has nonzero reduced first link homology at 0. It deduces that the complex fails the closed homology 3-manifold condition.

`negative_over_every_field F` refutes the universal implication in $d\ge1$ and $X$ for each field, without assuming purity in the implication. `problem_1_13` spells out connectedness and the induced maps and negates the entire assertion, specializing the universal field quantifier to the rationals. Neither conclusion asserts failure in every dimension.

[`explicit_witness`](Bagchi/Interface.lean) has a type containing **zero project constants**. It quantifies one finite list of faces before the arbitrary coefficient field. It uses indexed deletion (`List.eraseIdx`, `alternatingSum`) and states tightness via

$$C_i(X[W];F)\cap B_i(X;F)=B_i(X[W];F).$$

Indeed the quotient of the left side by the right side is the kernel of the inclusion on $H_i$. The formal proof derives this equality from injectivity. The main theorem uses the actual map on quotients.

## Reading the definitions

| Source condition | [Lean definition](Bagchi/Homology.lean) |
|---|---|
| Finite abstract complex | A face is a strictly increasing list of natural numbers. `Simplicial` requires the empty face and closure under all sublists. Chains use membership, so repeating a face in a list introduces no extra generators. `Pure K m` means every face lies in a face of size $m$. |
| Connected, induced, link | `Connected` requires a vertex and paths in the graph of pairs in common faces. `induced K W` keeps exactly the faces contained in `W : Set ℕ`; labels outside the vertex set have no effect. `link K s` takes all cofaces of $s$ and removes $s$. |
| Simplicial chains | `chains F K n` is the subspace of finitely supported functions supported on faces of size $n$. `d` alternates signs starting with $+1$ at deletion index zero. `d_squared` and [`boundaries_le_cycles`](Bagchi/Pivots.lean) justify the quotients. |
| Ordinary homology | `H F K i` uses size $i+1$ and disables the augmentation at size 1. `inclusion` sends each representative to the identical chain in the larger complex. `Tight` requires connectedness and injectivity for every $W$ and every natural $i$, including zero. |
| Reduced homology | `Hred F K n` uses degree $n-1$, including degree $-1$ at size zero. The empty simplex is the augmentation generator. `SphereGroups F K m` requires an $F$-linear isomorphism with $F$ at size $m$ and zero at all other sizes. |
| Local tests | `HomologySphere F K r` requires purity of dimension $r$ and sphere groups at size $r+1-\#s$ for the link of each face $s$, including the empty face. `ClosedHomologyManifold` omits only the empty-face test. Purity prevents subtraction below zero. For $r=3$ the link of a vertex must have zero `Hred` at size 2. |

## How the checks imply the theorem

1. [`Example`](Bagchi/Example.lean) specifies the 73 signed tetrahedra. `closure_X` certifies that `X` is their full subface complex. [`Orientation`](Bagchi/Orientation.lean) interprets integral incidence sums over any field.
2. [`Tight`](Bagchi/Tight.lean) proves `tight_of_pruning`. It removes vertices outside $W$ one at a time from an arbitrary filling. For edges and triangles it subtracts a simplex boundary supported on available faces, without requiring the simplex itself to belong to $X$. For tetrahedra it uses a global cycle. If a nonzero multiple is needed, `all_reached` proves that all vertices are still available. [`CheckTight`](Bagchi/CheckTight.lean) certifies the orders for all 13 vertices. Pivots are $\pm1$.
3. [`Local`](Bagchi/Local.lean) and [`CheckSphere`](Bagchi/CheckSphere.lean) check the sphere condition for all faces of the link at 12: the empty face, 12 vertices, 30 edges and 20 triangles. Each tested link has a single top homology generator; the lower groups vanish by elimination, and above the top there are no chains.
4. [`Singular`](Bagchi/Singular.lean) gives a 1-cocycle on the link at 0. It pairs to $-1$ with $\partial[1,2,4]$, whose three edges lie in that link. This proves nonvanishing even in characteristic two. The proof needs no surface classification.

`eval%` computes candidate data, such as the cached faces and the orders proposed in [`Orders`](Bagchi/Orders.lean). `decide +kernel` checks the relevant identities and certificates. There is no native decision axiom or assumed correctness of a search procedure.

## Reproduce the checks

The 19 December 2026 run used Lean 4.37.0 on Linux x86-64 with [Mathlib at `b19a33db`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The [manifest](lake-manifest.json) pins all nine dependencies. The package rebuild compiled 12 modules (1,198 lines, warnings as errors). Use the [README](README.md) for initial setup. From this directory:

```sh
export LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1
lake clean bagchi
lake build
lake env leanchecker -v Bagchi
lake env leanchecker --fresh -v Bagchi.Interface
python3 -B verify.py
```

The clean build completed 2,547 jobs. Both replays passed. The four `#print axioms` reports were:

```text
'Bagchi.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bagchi.negative_over_every_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bagchi.problem_1_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bagchi.explicit_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent [Python check](verify.py) reconstructs the signed formula in the paper, compares the ordered list with `Z`, checks its integral boundary and inspects the links. It also enumerates all 8,192 subsets over $\mathbb F_2$. For degrees 0, 1 and 2, the full boundary ranks were 12, 63 and 72. In each case the full rank minus the rank projected onto rows outside the subset equalled the induced boundary rank for every subset. This finite test is separate from the proof over arbitrary fields.

## Optional export and independent replay

[`audit.lean`](audit.lean) examines dependencies of all 316 project declarations, including private ones, and checks the type of `explicit_witness`. Eight compiler-generated `._unsafe_rec` executable helpers are marked partial. They are absent from the logical export, which contains all 308 remaining project declarations and their dependencies. The only exported axioms are the three above. To repeat the export with the Lean 4.37.0 Linux tools, use Bash:

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1
lake env lean -DwarningAsError=true audit.lean | LC_ALL=C sort > .lake/build/roots.txt
mapfile -t roots < .lake/build/roots.txt
lake env leanexport Bagchi.Interface -- "${roots[@]}" > .lake/build/proof.ndjson
lake env leanchecker-paranoid --from-export .lake/build/proof.ndjson
lake env lean4lean --import .lake/build/proof.ndjson
cat > .lake/build/nanoda.json <<'JSON'
{
  "export_file_path": ".lake/build/proof.ndjson",
  "num_threads": 1, "stack_size_bytes": 134217728,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": ["Bagchi.counterexample", "Bagchi.negative_over_every_field",
                 "Bagchi.problem_1_13", "Bagchi.explicit_witness"],
  "print_success_message": true
}
JSON
lake env nanoda_bin .lake/build/nanoda.json
```

The 34,518,809-byte export had SHA-256 `29b8e0333deaa697062fd51b41165252f4f42cf87ce59a66346243d177296b8d`. `leanchecker-paranoid` accepted it. Nanoda reported 8,516 declarations with no errors and Lean4Lean checked 7,726 declarations. These tools count imported declarations differently. Independent human review of the argument and its correspondence with the source is pending.
