# Sharp local conformal embedding dimensions in dimensions three and four

Read the [manuscript (PDF)](paper.pdf) or its [LaTeX source](paper.tex). The formal proofs in this repository cover source dimensions three and four. The manuscript also explains how these results combine with the results in the other dimensions.

Every smooth Riemannian three-metric admits a smooth local conformal embedding in Euclidean five-space around each prescribed point. Every smooth four-metric admits one in Euclidean nine-space. In each case the Euclidean target dimension is the least one that works for every metric.

```lean
import ConformalEmbeddings

open ConformalEmbeddings

example : IsOptimalDimension 3 5 ∧ IsOptimalDimension 4 9 :=
  sharp_dimensions

example {n : ℕ} (hn : n = 3 ∨ n = 4) :
    IsOptimalDimension n (n * (n + 1) / 2 - 1) :=
  optimal_dimension hn
```

`IsOptimalDimension n N` says that `N` is the least natural number for which the local conformal embedding statement holds in source dimension `n`. The latter quantifies over every smooth positive definite metric on an open coordinate domain and every point of that domain. It supplies a neighborhood of that point, a smooth topological embedding, and a positive smooth function relating the pullback of the Euclidean metric to the given metric.

## Build and verify

From the root of this repository, run

```sh
lake build
```

The project pins Lean 4.19.0 and its matching mathlib revision. With Elan and Git installed, the first build can obtain the dependencies over the network. Running `lake exe cache get` first downloads the available mathlib build cache.

The default build checks both proofs and their axiom audits. The audit fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The build transcript and a separate import of the public theorems are in `verification/`.

## The proof

| Source dimension | Local existence | Obstruction in smaller dimension |
| --- | --- | --- |
| Three | `Schlafli.verified_local_conformal35` | `Schlafli.Sharpness.analytic_germ_no_conformal_four` |
| Four | `Conformal49.verified_local_conformal49` | `Conformal49.Sharpness.polynomial_germ_lower_bound` |

The two upper bounds produce smooth embeddings for arbitrary input metrics. The lower bounds exhibit metric germs for which a conformal immersion in a smaller target is impossible. Adding zero Euclidean coordinates preserves an embedding, so the four-dimensional obstruction for a three-metric excludes every smaller target as well. The file `ConformalEmbeddings.lean` assembles these results into the two least-dimension statements.
