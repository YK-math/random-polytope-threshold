module

public import RandPoly.Threshold
public import RandPoly.Cramer

@[expose] public section

/-! # The counterexample -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal

namespace RandPoly

variable {n : ℕ}

/-- A log-concave measure: it has a nonnegative log-concave density. -/
def IsLogConcave (μ : Measure (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x y : Fin n → ℝ, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y)) ∧
    μ = volume.withDensity fun x => ENNReal.ofReal (f x)

theorem isLogConcave_unif : IsLogConcave (unif (body n)) := by
  have hmB := (isClosed_body (n := n)).measurableSet
  set v := (volume (body n))⁻¹.toReal with hv
  have hvfin : (volume (body n))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 volume_body_ne_zero
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  refine ⟨(body n).indicator fun _ => v, measurable_const.indicator hmB,
    fun x => indicator_nonneg (fun _ _ => hv0) x, fun x y a b ha hb hab => ?_, ?_⟩
  · by_cases hx : x ∈ body n
    · by_cases hy : y ∈ body n
      · rw [indicator_of_mem hx, indicator_of_mem hy,
          indicator_of_mem (convex_body hx hy ha.le hb.le hab)]
        rw [← Real.rpow_add_of_nonneg hv0 ha.le hb.le, hab, Real.rpow_one]
      · rw [indicator_of_notMem hy, Real.zero_rpow hb.ne', mul_zero]
        exact indicator_nonneg (fun _ _ => hv0) _
    · rw [indicator_of_notMem hx, Real.zero_rpow ha.ne', zero_mul]
      exact indicator_nonneg (fun _ _ => hv0) _
  · have e : (fun x : Fin n → ℝ => ENNReal.ofReal ((body n).indicator (fun _ => v) x)) =
        (body n).indicator fun _ => (volume (body n))⁻¹ := by
      ext x
      by_cases hx : x ∈ body n
      · simp only [indicator_of_mem hx, hv, ENNReal.ofReal_toReal hvfin]
      · simp only [indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [e, withDensity_indicator hmB, withDensity_const, unif]

theorem interior_body_nonempty (hn : 1 ≤ n) : (interior (body n)).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨{x | F x < n}, fun x (hx : F x < n) => (le_of_lt hx : F x ≤ n),
    isOpen_lt continuous_F continuous_const, ?_⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simpa [F] using hn'

theorem map_neg_unif : (unif (body n)).map (fun x => -x) = unif (body n) := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).restrict_preimage
    (isCompact_body (n := n)).isClosed.measurableSet
  have e : Neg.neg ⁻¹' body n = body n := by
    ext x
    exact ⟨fun hx => by simpa using neg_mem_body hx, fun hx => neg_mem_body hx⟩
  rw [e] at h
  rw [unif, Measure.map_smul]
  · exact congrArg _ h.map_eq
  · exact measurable_neg.aemeasurable

/-- The body is a symmetric convex body, and its uniform distribution is a log-concave
probability measure. -/
theorem body_spec (hn : 1 ≤ n) : IsCompact (body n) ∧ Convex ℝ (body n) ∧
    (interior (body n)).Nonempty ∧ (∀ x ∈ body n, -x ∈ body n) ∧
    IsProbabilityMeasure (unif (body n)) ∧ IsLogConcave (unif (body n)) :=
  ⟨isCompact_body, convex_body, interior_body_nonempty hn, fun _ => neg_mem_body, inferInstance,
    isLogConcave_unif⟩

/-- **The sharp threshold conjecture is false.** -/
theorem conjecture_false : ¬∀ μ : ∀ n : ℕ, Measure (Fin n → ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) → (∀ n, IsLogConcave (μ n)) →
      (∀ n, (μ n).map (fun x => -x) = μ n) →
        HasSharpThreshold μ fun n => ∫ x, (cramer (μ n) x).toReal ∂μ n := fun h =>
  no_sharp_threshold _ (h (fun n => unif (body n)) (fun _ => inferInstance)
    (fun _ => isLogConcave_unif) fun _ => map_neg_unif)

end RandPoly
