# A counterexample to a sharp threshold conjecture for random convex hulls

A Lean 4 formalization of a family of symmetric convex bodies for which the expected measure of the convex
hull of random points has no sharp threshold. This disproves a conjecture of S. Brazitikos and G. Chasapis.

## Result

For `n ≥ 1` let `K_n` be the set of all `x ∈ ℝ^n` with `∑ |x_i| + (∑ x_i²) / n ≤ n`, let `μ_n` be the
uniform distribution on `K_n`, and let `P_N` be the convex hull of `N` independent random points with
distribution `μ_n`. Let `I_n` be the Cramér transform of `μ_n`, that is, the Legendre transform of the
logarithm of the moment generating function.

- `RandPoly.body_symmetric_convex`: `K_n` is a symmetric convex body, and `μ_n` is a log-concave probability
  measure.
- `RandPoly.expected_missing_volume`: there are absolute constants `c, C > 0` with
  `c N^(-2/(n+1)) ≤ 1 - E μ_n(P_N) ≤ C N^(-2/(n+1))` for all `n ≥ 2` and `N ≥ 1`.
- `RandPoly.not_hasSharpThreshold`: the family `μ_n` has no sharp threshold around any sequence `T_n`.
- `RandPoly.sharp_threshold_conjecture_false`: it is false that every family of log-concave probability
  measures has a sharp threshold around the mean of its Cramér transform, even for symmetric measures.
- `RandPoly.cramer_moments`: the mean of `I_n` under `μ_n` has order `n`, and the variance has order `n²`,
  with absolute constants.

## Method

*Upper bound for the missing volume.* If a set `S` is symmetric about `x`, then `N` random points in `S` miss
`x` with their convex hull with probability at most the one obtained from random signs, by reflecting the
points in `x`. For `x ∈ K_n` such a set is built inside a thin cap of `K_n`: a box whose width in the `i`-th
direction is comparable to `√s min(1, |x_i|)`, where `s = n - ∑ |x_i| - (∑ x_i²) / n`, intersected with a slab.
Integration over `x` uses polar coordinates and a negative moment of the product of the numbers `|x_i|`.

*Lower bound.* The point `x` is missed if all `N` points lie outside a cap that contains `x`. Because of the
quadratic term, the cap given by the gradient at `x` lies in a ball of radius of order `√(n s)`, up to a
direction, so its measure is at most `C^n s^((n+1)/2)`.

*Cramér transform.* The same two estimates bound the Cramér transform from below and from above by
`(n+1)/2 · log(1/s)` up to an error that is of order `n` in the mean square. The variable `s` is spread over the scale `1`, which gives
the variance of order `n²`.

## Relation to earlier work

- S. Brazitikos and G. Chasapis, *Sharp estimates for the Cramér transform of log-concave measures and
  geometric applications*, Adv. Math. 478 (2025), 110407, [arXiv:2405.07253](https://arxiv.org/abs/2405.07253),
  Definition 2.1 and Conjecture 1. The conjecture is the statement that is disproved here.
- S. Brazitikos, A. Giannopoulos and M. Pafis, *Threshold for the expected measure of random polytopes*,
  Math. Ann. 388 (2024), 2991–3024, [arXiv:2208.04177](https://arxiv.org/abs/2208.04177), introduced the
  quotient of the variance and the squared mean of the Cramér transform as a criterion for sharp thresholds.
  By `cramer_moments` it does not tend to zero for the family above.

In the definition of a sharp threshold here, the sequence `δ_n → 0` may depend on `ε`. This is a weaker
property than the one in the literature, so its negation is a stronger statement.

A limited search in December 2026 found no earlier counterexample for log-concave measures on `ℝ^n`.
Priority is not claimed.

Not formalized: the results of the informal manuscript on the densities proportional to
`n - ∑ |x_i| - (∑ x_i²) / n`, on the moments of the Cramér transform of a general log-concave measure, and on
the equivalence of the sharp threshold with the criterion above.

## Files

- `Challenge.lean`: the definitions and statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `RandPoly/`: the full development, using only Mathlib. It repeats the definitions of `Challenge.lean`.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The statements, an informal proof and a note were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) checked them, wrote the Lean code, and prepared this repository. No human expert has reviewed the
work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
