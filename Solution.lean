module

public import RandPoly

public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions and the full development are in `RandPoly`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace RandPoly

theorem body_symmetric_convex {n : ℕ} (hn : 1 ≤ n) : IsCompact (body n) ∧ Convex ℝ (body n) ∧
    (interior (body n)).Nonempty ∧ (∀ x ∈ body n, -x ∈ body n) ∧
    IsProbabilityMeasure (unif (body n)) ∧ IsLogConcave (unif (body n)) := by
  exact body_spec hn

theorem expected_missing_volume : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n N : ℕ, 2 ≤ n → 1 ≤ N →
    c * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) ≤ 1 - (hullMass (unif (body n)) N).toReal ∧
      1 - (hullMass (unif (body n)) N).toReal ≤ C * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) := by
  exact missing_volume

theorem not_hasSharpThreshold (T : ℕ → ℝ) : ¬HasSharpThreshold (fun n => unif (body n)) T := by
  exact no_sharp_threshold T

theorem sharp_threshold_conjecture_false : ¬∀ μ : ∀ n : ℕ, Measure (Fin n → ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) → (∀ n, IsLogConcave (μ n)) →
      (∀ n, (μ n).map (fun x => -x) = μ n) →
        HasSharpThreshold μ fun n => ∫ x, (cramer (μ n) x).toReal ∂μ n := by
  exact conjecture_false

theorem cramer_moments : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    MemLp (fun x => (cramer (unif (body n)) x).toReal) 2 (unif (body n)) ∧
    c * n ≤ ∫ x, (cramer (unif (body n)) x).toReal ∂unif (body n) ∧
    ∫ x, (cramer (unif (body n)) x).toReal ∂unif (body n) ≤ C * n ∧
    c * n ^ 2 ≤ Var[fun x => (cramer (unif (body n)) x).toReal; unif (body n)] ∧
    Var[fun x => (cramer (unif (body n)) x).toReal; unif (body n)] ≤ C * n ^ 2 := by
  exact cramer_mean_variance

end RandPoly
