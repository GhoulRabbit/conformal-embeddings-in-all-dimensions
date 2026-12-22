# Conformal Embeddings in All Dimensions

[Public paper page, abstract and citation](https://ghoulrabbit.github.io/conformal-embeddings-in-all-dimensions/)

Read the [manuscript (PDF)](paper.pdf) or its [LaTeX source](paper.tex). The formal proofs in this repository cover source dimensions three and four. The manuscript also explains how these results combine with the results in the other dimensions.

**What are the optimal dimensions for smooth local conformal embeddings of three- and four-dimensional Riemannian metrics into Euclidean space?** The sharp target dimensions are **5 and 9**, respectively. Around any prescribed point, every smooth three-metric admits a conformal embedding into Euclidean five-space and every smooth four-metric admits one into Euclidean nine-space. In each source dimension there are smooth metric germs for which one fewer target coordinate fails.

**三维、四维光滑黎曼度量局部共形嵌入欧氏空间的最佳维数是多少？** 三维是 **5**，四维是 **9**。对任意光滑黎曼度量和任意指定点，都可以在该点的某个邻域上实现这样的嵌入。两个数都是最优的。论文 *Conformal Embeddings in All Dimensions* 及随附的 Lean 4 证明给出了这两个低维结论。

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

## Compilation and verification

From the root of this repository, run

```sh
lake build
```

The project pins Lean 4.19.0 and its matching mathlib revision. With Elan and Git installed, the first build can obtain the dependencies over the network. Running `lake exe cache get` first downloads the available mathlib build cache.

The default build checks both proofs and their axiom audits. The audit fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The build transcript and a separate import of the public theorems are in `verification/`.

## Structure of the proof

| Source dimension | Local existence | Obstruction in smaller dimension |
| --- | --- | --- |
| Three | `Schlafli.verified_local_conformal35` | `Schlafli.Sharpness.analytic_germ_no_conformal_four` |
| Four | `Conformal49.verified_local_conformal49` | `Conformal49.Sharpness.polynomial_germ_lower_bound` |

The two upper bounds produce smooth embeddings for arbitrary input metrics. The lower bounds exhibit metric germs for which a conformal immersion in a smaller target is impossible. Adding zero Euclidean coordinates preserves an embedding, so the four-dimensional obstruction for a three-metric excludes every smaller target as well. The file `ConformalEmbeddings.lean` assembles these results into the two least-dimension statements.

## Acknowledgment

I chose the questions, suggested the comparison with Long, and asked for formal verification. Astra, an AI assistant from OpenAI, developed the polynomial and Gram constructions, the analytic arguments, and the Lean implementations, and drafted this text under my direction. I take responsibility for how the claims are presented here.
