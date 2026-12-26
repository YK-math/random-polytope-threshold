module

public import Mathlib

@[expose] public section

/-!
# A convex body without a sharp threshold for the measure of random convex hulls

For `n ≥ 1` let `body n` be the set of all `x ∈ ℝⁿ` with `∑ |xᵢ| + (∑ xᵢ²) / n ≤ n`. This is a
symmetric convex body. Let `μ` be the uniform distribution on it, and let `P_N` be the convex hull of
`N` independent random points with distribution `μ`.

The statements below say that `1 - E μ(P_N)` has order `N ^ (-2 / (n + 1))`, uniformly in `n` and `N`,
and that the family has no sharp threshold in the sense of Brazitikos and Chasapis around any sequence.
In particular their conjecture, that every family of log-concave probability measures has a sharp
threshold around the mean of the Cramér transform, is false.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace RandPoly

section Definitions

variable {n : ℕ}

/-- The convex body. -/
def body (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| + (∑ i, x i ^ 2) / n ≤ n}

/-- The uniform distribution on a set. -/
noncomputable def unif (s : Set (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (volume s)⁻¹ • volume.restrict s

/-- The expected measure of the convex hull of `N` independent points. -/
noncomputable def hullMass (μ : Measure (Fin n → ℝ)) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω : Fin N → Fin n → ℝ, μ (convexHull ℝ (range ω)) ∂(Measure.pi fun _ => μ)

/-- The largest `r` for which all hulls of at most `exp r` points have expected measure at most
`δ`. -/
noncomputable def rhoLower (μ : Measure (Fin n → ℝ)) (δ : ℝ) : EReal :=
  ⨆ r ∈ {r : ℝ | 0 < r ∧ ∀ N : ℕ, (N : ℝ) ≤ Real.exp r → hullMass μ N ≤ ENNReal.ofReal δ}, (r : EReal)

/-- The smallest `r` for which all hulls of at least `exp r` points have expected measure at least
`1 - δ`. -/
noncomputable def rhoUpper (μ : Measure (Fin n → ℝ)) (δ : ℝ) : EReal :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧ ∀ N : ℕ, Real.exp r ≤ N → ENNReal.ofReal (1 - δ) ≤ hullMass μ N}, (r : EReal)

/-- A sharp threshold around the sequence `T`. The sequence `δ` may depend on `ε`. This is weaker than
the usual requirement that one sequence `δ` works for all `ε`, so its negation is stronger. -/
def HasSharpThreshold (μ : ∀ n : ℕ, Measure (Fin n → ℝ)) (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (((1 - ε) * T n : ℝ) : EReal) ≤ rhoLower (μ n) (δ n) ∧
      rhoUpper (μ n) (δ n) ≤ (((1 + ε) * T n : ℝ) : EReal)

/-- The Cramér transform of a measure. (The junk value `0` of a divergent integral does not occur for
the compactly supported measures `unif (body n)`.) -/
noncomputable def cramer (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) : EReal :=
  ⨆ ξ : Fin n → ℝ, ((∑ i, ξ i * x i - Real.log (∫ y, Real.exp (∑ i, ξ i * y i) ∂μ) : ℝ) : EReal)

/-- A log-concave measure: it has a nonnegative log-concave density. -/
def IsLogConcave (μ : Measure (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x y : Fin n → ℝ, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y)) ∧
    μ = volume.withDensity fun x => ENNReal.ofReal (f x)

end Definitions

/-- The body is a symmetric convex body, and its uniform distribution is a log-concave
probability measure. -/
theorem body_symmetric_convex {n : ℕ} (hn : 1 ≤ n) : IsCompact (body n) ∧ Convex ℝ (body n) ∧
    (interior (body n)).Nonempty ∧ (∀ x ∈ body n, -x ∈ body n) ∧
    IsProbabilityMeasure (unif (body n)) ∧ IsLogConcave (unif (body n)) := by
  sorry

/-- **Expected missing volume.** The constants do not depend on the dimension `n` or on the number
`N` of points. -/
theorem expected_missing_volume : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n N : ℕ, 2 ≤ n → 1 ≤ N →
    c * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) ≤ 1 - (hullMass (unif (body n)) N).toReal ∧
      1 - (hullMass (unif (body n)) N).toReal ≤ C * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) := by
  sorry

/-- **There is no sharp threshold**, around any sequence. -/
theorem not_hasSharpThreshold (T : ℕ → ℝ) : ¬HasSharpThreshold (fun n => unif (body n)) T := by
  sorry

/-- **The conjecture of Brazitikos and Chasapis is false**, even for families of symmetric measures. -/
theorem sharp_threshold_conjecture_false : ¬∀ μ : ∀ n : ℕ, Measure (Fin n → ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) → (∀ n, IsLogConcave (μ n)) →
      (∀ n, (μ n).map (fun x => -x) = μ n) →
        HasSharpThreshold μ fun n => ∫ x, (cramer (μ n) x).toReal ∂μ n := by
  sorry

/-- **Mean and variance of the Cramér transform**: the mean has order `n` and the variance has order
`n ^ 2`. -/
theorem cramer_moments : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    MemLp (fun x => (cramer (unif (body n)) x).toReal) 2 (unif (body n)) ∧
    c * n ≤ ∫ x, (cramer (unif (body n)) x).toReal ∂unif (body n) ∧
    ∫ x, (cramer (unif (body n)) x).toReal ∂unif (body n) ≤ C * n ∧
    c * n ^ 2 ≤ Var[fun x => (cramer (unif (body n)) x).toReal; unif (body n)] ∧
    Var[fun x => (cramer (unif (body n)) x).toReal; unif (body n)] ≤ C * n ^ 2 := by
  sorry

end RandPoly
