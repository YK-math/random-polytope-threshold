module

public import RandPoly.Body

@[expose] public section

/-! # Integration along rays -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal

namespace RandPoly

/-- The one-dimensional estimate behind the exponent `1 / k`. -/
theorem integral_exp_pow_le {k Q : ℝ} (hk : 1 ≤ k) (hQ : 0 < Q) :
    ∫ v in (0 : ℝ)..1, Real.exp (-(Q * (v * (1 - v) ^ k))) ≤ 6 * Q ^ (-(1 / k)) := by
  have hk0 : 0 < k := by linarith
  set τ := Q ^ (-(1 / k)) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hQ _
  have hQτ : Q * τ ^ k = 1 := by
    rw [hτ, ← Real.rpow_mul hQ.le]
    have : -(1 / k) * k = -1 := by field_simp
    rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hQ.ne']
  have hc : Continuous fun v : ℝ => Real.exp (-(Q * (v * (1 - v) ^ k))) := by
    have : Continuous fun v : ℝ => (1 - v) ^ k :=
      (continuous_const.sub continuous_id).rpow_const fun _ => .inr hk0.le
    fun_prop
  rcases le_or_gt (1 / 2) τ with h | h
  · calc ∫ v in (0 : ℝ)..1, Real.exp (-(Q * (v * (1 - v) ^ k))) ≤ ∫ v in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
            (by simp) fun v hv => ?_
          apply Real.exp_le_one_iff.2
          have := Real.rpow_nonneg (sub_nonneg.2 hv.2) k
          have := hv.1
          have : 0 ≤ Q * (v * (1 - v) ^ k) := by positivity
          linarith
      _ ≤ _ := by simp; linarith
  set a := Q * (1 / 2) ^ k with ha
  have ha0 : 0 < a := by positivity
  have haτ : a⁻¹ ≤ 2 * τ := by
    have h1 : a * (2 * τ) ^ k = 1 := by
      have : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      rw [ha, Real.mul_rpow (by norm_num) hτ0.le]
      calc Q * (1 / 2) ^ k * (2 ^ k * τ ^ k) = (Q * τ ^ k) * ((1 / 2) ^ k * 2 ^ k) := by ring
        _ = 1 := by rw [this, hQτ, one_mul]
    have h2 : (2 * τ) ^ k ≤ 2 * τ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hk
    rw [inv_le_iff_one_le_mul₀ ha0, ← h1, mul_comm]
    gcongr
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, Real.exp (-(Q * (v * (1 - v) ^ k))) ≤
      Real.exp (-a * v) + Real.exp (1 / 2) * Real.exp (-((1 - v) / (2 * τ))) := by
    intro v hv
    rcases le_or_gt v (1 / 2) with hv2 | hv2
    · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (by positivity))
      have : ((1 : ℝ) / 2) ^ k ≤ (1 - v) ^ k :=
        Real.rpow_le_rpow (by norm_num) (by linarith) hk0.le
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hv.1) hQ.le
      rw [ha]; linarith
    · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      set w := (1 - v) / τ with hw
      have hw0 : 0 ≤ w := div_nonneg (by linarith [hv.2]) hτ0.le
      have e1 : Q * (1 - v) ^ k = w ^ k := by
        rw [hw, Real.div_rpow (by linarith [hv.2]) hτ0.le, eq_div_iff (by positivity)]
        linear_combination (1 - v) ^ k * hQτ
      have e2 : (1 - v) / (2 * τ) = w / 2 := by rw [hw]; field_simp
      have e3 : Q * (v * (1 - v) ^ k) = v * w ^ k := by rw [← e1]; ring
      rw [e2, e3]
      have hwk : 0 ≤ w ^ k := by positivity
      rcases le_or_gt w 1 with h1 | h1
      · nlinarith
      · have : w ≤ w ^ k := by simpa using Real.rpow_le_rpow_of_exponent_le h1.le hk
        nlinarith
  have hi1 : ∫ v in (0 : ℝ)..1, Real.exp (-a * v) ≤ a⁻¹ := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.2 ha0.ne'),
      integral_exp, smul_eq_mul, mul_zero, Real.exp_zero, mul_one, inv_neg]
    have := Real.exp_pos (-a)
    have := inv_pos.2 ha0
    nlinarith
  have hi2 : ∫ v in (0 : ℝ)..1, Real.exp (-((1 - v) / (2 * τ))) ≤ 2 * τ := by
    have : (fun v : ℝ => Real.exp (-((1 - v) / (2 * τ)))) =
        fun v => Real.exp (-(2 * τ)⁻¹) * Real.exp ((2 * τ)⁻¹ * v) := by
      ext v; rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by positivity),
      integral_exp, smul_eq_mul, mul_zero, Real.exp_zero, mul_one, inv_inv, Real.exp_neg]
    have h3 := Real.exp_pos (2 * τ)⁻¹
    have : (Real.exp (2 * τ)⁻¹)⁻¹ * (2 * τ * (Real.exp (2 * τ)⁻¹ - 1)) =
        2 * τ - 2 * τ * (Real.exp (2 * τ)⁻¹)⁻¹ := by field_simp
    rw [this]
    have : 0 < 2 * τ * (Real.exp (2 * τ)⁻¹)⁻¹ := by positivity
    linarith
  have hc1 : Continuous fun v : ℝ => Real.exp (-a * v) := by fun_prop
  have hc2 : Continuous fun v : ℝ => Real.exp (1 / 2) * Real.exp (-((1 - v) / (2 * τ))) := by fun_prop
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc _ ≤ ∫ v in (0 : ℝ)..1, (Real.exp (-a * v) +
          Real.exp (1 / 2) * Real.exp (-((1 - v) / (2 * τ)))) :=
        intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
          ((hc1.add hc2).intervalIntegrable _ _) hpt
    _ ≤ 2 * τ + 2 * (2 * τ) := by
        rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
        exact add_le_add (hi1.trans haτ) (mul_le_mul he hi2
          (intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le)
          (by norm_num))
    _ = _ := by ring

/-- Comparison of integrals ray by ray. -/
theorem lintegral_le_of_rays {n : ℕ} (hn : 1 ≤ n) {f g : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g)
    (h : ∀ θ : Fin n → ℝ, θ ≠ 0 →
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * f (r • θ) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g (r • θ)) :
    ∫⁻ x, f x ≤ ∫⁻ x, g x := by
  have : Nontrivial (Fin n → ℝ) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hz : volume ({0} : Set (Fin n → ℝ)) = 0 := by
    have : ({0} : Set (Fin n → ℝ)) = Set.pi univ fun _ => {0} := by
      ext x; simp [funext_iff]
    rw [this, volume_pi_pi]
    simp; omega
  have key : ∀ f : (Fin n → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ x, f x =
      ∫⁻ θ : Metric.sphere (0 : Fin n → ℝ) 1, (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * f (r • (θ : Fin n → ℝ))) ∂(volume.toSphere) := by
    intro f hf
    have hmp := (volume : Measure (Fin n → ℝ)).measurePreserving_homeomorphUnitSphereProd
    have h0 : ∫⁻ x, f x = ∫⁻ x : ({0}ᶜ : Set (Fin n → ℝ)), f (x : Fin n → ℝ)
        ∂(volume.comap (Subtype.val : ({0}ᶜ : Set (Fin n → ℝ)) → Fin n → ℝ)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
        ← lintegral_add_compl f (measurableSet_singleton (0 : Fin n → ℝ)),
        setLIntegral_measure_zero _ _ hz, zero_add]
    have hsm : Measurable fun p : Metric.sphere (0 : Fin n → ℝ) 1 × Ioi (0 : ℝ) =>
        f ((p.2 : ℝ) • (p.1 : Fin n → ℝ)) := by
      refine hf.comp ?_
      exact (measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst)
    have h1 : ∫⁻ x : ({0}ᶜ : Set (Fin n → ℝ)), f (x : Fin n → ℝ)
        ∂(volume.comap (Subtype.val : ({0}ᶜ : Set (Fin n → ℝ)) → Fin n → ℝ)) =
        ∫⁻ p : Metric.sphere (0 : Fin n → ℝ) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : Fin n → ℝ))
          ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Fin n → ℝ) - 1))) := by
      rw [← hmp.lintegral_comp hsm]
      refine lintegral_congr fun x => ?_
      congr 1
      have hx : ‖(x : Fin n → ℝ)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
      simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
      rw [smul_inv_smul₀ hx]
    rw [h0, h1, lintegral_prod _ hsm.aemeasurable]
    refine lintegral_congr fun θ => ?_
    have hsm' : Measurable fun r : Ioi (0 : ℝ) => f ((r : ℝ) • (θ : Fin n → ℝ)) :=
      hf.comp (measurable_subtype_coe.smul_const _)
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hsm']
    simp only [Pi.mul_apply, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * f (r • (θ : Fin n → ℝ)))
  rw [key f hf, key g hg]
  refine lintegral_mono fun θ => h θ ?_
  intro h0
  have := θ.2
  rw [mem_sphere_zero_iff_norm, h0] at this
  simp at this

end RandPoly
