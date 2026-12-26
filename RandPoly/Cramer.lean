module

public import RandPoly.Upper

@[expose] public section

/-! # The Cramér transform: size of its mean and variance -/

set_option linter.deprecated false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace RandPoly

variable {n : ℕ}

/-- The Cramér transform of a measure. -/
noncomputable def cramer (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) : EReal :=
  ⨆ ξ : Fin n → ℝ, ((∑ i, ξ i * x i - Real.log (∫ y, Real.exp (∑ i, ξ i * y i) ∂μ) : ℝ) : EReal)

theorem measurable_cramer (μ : Measure (Fin n → ℝ)) : Measurable (cramer μ) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun ξ => Continuous.lowerSemicontinuous ?_
  exact continuous_coe_real_ereal.comp (by fun_prop)

theorem integrable_unif {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) : Integrable f (unif (body n)) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 volume_body_ne_zero)
  exact hf.continuousOn.integrableOn_compact isCompact_body

theorem ofReal_mgf (ξ : Fin n → ℝ) :
    ENNReal.ofReal (∫ y, Real.exp (∑ i, ξ i * y i) ∂unif (body n)) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (∑ i, ξ i * y i)) ∂unif (body n) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_unif (by fun_prop))
    (.of_forall fun _ => (Real.exp_pos _).le)

theorem mgf_ge {x : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : SymPart (unif (body n)) x S)
    (ξ : Fin n → ℝ) : Real.exp (∑ i, ξ i * x i) * (unif (body n)).real S ≤
      ∫ y, Real.exp (∑ i, ξ i * y i) ∂unif (body n) := by
  set ν := unif (body n)
  set G : (Fin n → ℝ) → ℝ≥0∞ :=
    S.indicator fun y => ENNReal.ofReal (Real.exp (∑ i, ξ i * (y i - x i))) with hG
  have hGm : Measurable G := Measurable.indicator (by fun_prop) hS.meas
  have h1 : ∫⁻ y, G (flip x S false y) ∂ν = ∫⁻ y, G y ∂ν := (hS.mp false).lintegral_comp hGm
  have h2 : 2 * ν S ≤ ∫⁻ y, G y ∂ν + ∫⁻ y, G (flip x S false y) ∂ν := by
    rw [← lintegral_add_left hGm, ← setLIntegral_const]
    rw [← lintegral_indicator hS.meas]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ S
    · have h3 : flip x S false y = 2 • x - y := by simp [flip, hy]
      simp only [hG, indicator_of_mem hy, h3, indicator_of_mem (hS.symm y hy)]
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2]
      apply ENNReal.ofReal_le_ofReal
      have e : ∑ i, ξ i * ((2 • x - y) i - x i) = -∑ i, ξ i * (y i - x i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.sub_apply, two_smul, Pi.add_apply]; ring
      rw [e]
      have h4 := Real.add_one_le_exp (∑ i, ξ i * (y i - x i))
      have h5 := Real.add_one_le_exp (-∑ i, ξ i * (y i - x i))
      linarith
    · simp [indicator_of_notMem hy]
  rw [h1, ← two_mul] at h2
  have h3 : ν S ≤ ∫⁻ y, G y ∂ν := (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2
  have h4 : ∫⁻ y, G y ∂ν ≤ ENNReal.ofReal (Real.exp (-∑ i, ξ i * x i)) *
      ENNReal.ofReal (∫ y, Real.exp (∑ i, ξ i * y i) ∂ν) := by
    rw [ofReal_mgf, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y => ?_
    refine (indicator_le_self _ _ y).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply le_of_eq; congr 2
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hM : 0 ≤ ∫ y, Real.exp (∑ i, ξ i * y i) ∂ν := integral_nonneg fun _ => (Real.exp_pos _).le
  have h5 := ENNReal.toReal_mono (by finiteness) (h3.trans h4)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hM] at h5
  change ν.real S ≤ _ at h5
  calc _ ≤ Real.exp (∑ i, ξ i * x i) * (Real.exp (-∑ i, ξ i * x i) *
        ∫ y, Real.exp (∑ i, ξ i * y i) ∂ν) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem cramer_nonneg (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (x : Fin n → ℝ) :
    0 ≤ cramer μ x := by
  refine le_trans (le_of_eq ?_) (le_iSup _ (0 : Fin n → ℝ))
  simp

/-- Pointwise upper bound for the Cramér transform. -/
theorem cramer_le (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ body n) (hp : 0 < pr x) (hs : 0 < sl x) :
    cramer (unif (body n)) x ≤
      ((4 * n - Real.log (pr x) - ((n : ℝ) + 1) / 2 * Real.log (sl x) : ℝ) : EReal) := by
  refine iSup_le fun ξ => EReal.coe_le_coe_iff.2 ?_
  have h1 := mgf_ge (symPart_sset hn hx) ξ
  have h2 := unif_sset_ge hn hx hs
  set p := (unif (body n)).real (sset x)
  have hpos : 0 < pr x * sl x ^ (((n : ℝ) + 1) / 2) := by positivity
  have hp0 : 0 < p := by
    by_contra h
    have : 48 ^ n * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  have h3 := Real.log_le_log (by positivity) h1
  have h4 := Real.log_le_log hpos h2
  rw [Real.log_mul (Real.exp_pos _).ne' hp0.ne', Real.log_exp] at h3
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) hp0.ne', Real.log_pow,
    Real.log_rpow hs] at h4
  have h5 : Real.log 48 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h6 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [h6]
    calc (48 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- Pointwise lower bound for the Cramér transform near the boundary. -/
theorem cramer_ge (hn : 1 ≤ n) {x : Fin n → ℝ} (hs : 0 < n - F x) :
    ((-((n : ℝ) / 2 * (1 + Real.log (2 * Real.pi * (n - F x)))) : ℝ) : EReal) ≤
      cramer (unif (body n)) x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := n - F x with hsdef
  set t := n / (2 * s) with ht
  have ht0 : 0 < t := by positivity
  unfold cramer
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_iSup (fun ξ : Fin n → ℝ =>
    ((∑ i, ξ i * x i - Real.log (∫ y, Real.exp (∑ i, ξ i * y i) ∂unif (body n)) : ℝ) : EReal))
    fun i => t * grad x i)
  set M := ∫ y, Real.exp (∑ i, t * grad x i * y i) ∂unif (body n) with hM
  have hM0 : 0 < M := integral_exp_pos (integrable_unif (by fun_prop))
  set b := t * ∑ i, grad x i * x i with hb
  have hbx : ∑ i, t * grad x i * x i = b := by
    rw [hb, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ENNReal.ofReal M ≤ ENNReal.ofReal (Real.exp (b + n / 2) * √(Real.pi * (2 * s)) ^ n) := by
    rw [hM, ofReal_mgf, unif, lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_of_le_one_left' (ENNReal.inv_le_one.2 one_le_volume_body)).trans ?_
    calc ∫⁻ y in body n, ENNReal.ofReal (Real.exp (∑ i, t * grad x i * y i))
        ≤ ∫⁻ y in body n, ENNReal.ofReal (Real.exp (b + n / 2)) *
            ENNReal.ofReal (Real.exp (-(∑ i, (y + -x) i ^ 2) / (2 * s))) := by
          refine setLIntegral_mono' isClosed_body.measurableSet fun y hy => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.2
          have h2 := F_add_ge x (y + -x)
          have e1 : x + (y + -x) = y := by abel
          rw [e1] at h2
          have h3 := mem_body.1 hy
          have e2 : ∑ i, t * grad x i * y i = b + t * ∑ i, grad x i * (y + -x) i := by
            rw [hb, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.add_apply, Pi.neg_apply]; ring
          have h4 : ∑ i, grad x i * (y + -x) i ≤ s - (∑ i, (y + -x) i ^ 2) / n := by linarith
          have h5 := mul_le_mul_of_nonneg_left h4 ht0.le
          have e3 : t * (s - (∑ i, (y + -x) i ^ 2) / n) =
              n / 2 + -(∑ i, (y + -x) i ^ 2) / (2 * s) := by
            rw [ht]; field_simp; ring
          rw [e2]; linarith
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (b + n / 2)) *
            ENNReal.ofReal (Real.exp (-(∑ i, (y + -x) i ^ 2) / (2 * s))) :=
          setLIntegral_le_lintegral _ _
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right_eq_self
            (fun y : Fin n → ℝ => ENNReal.ofReal (Real.exp (-(∑ i, y i ^ 2) / (2 * s)))) (-x),
            lintegral_gauss n (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 := Real.log_le_log hM0 h2
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_sqrt (by positivity)] at h3
  rw [hbx]
  have e : Real.pi * (2 * s) = 2 * Real.pi * s := by ring
  rw [e] at h3
  linarith

/-- The real-valued Cramér transform. -/
noncomputable def cr (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ := (cramer μ x).toReal

theorem measurable_cr (μ : Measure (Fin n → ℝ)) : Measurable (cr μ) :=
  measurable_ereal_toReal.comp (measurable_cramer μ)

theorem ae_sl_pos (hn : 1 ≤ n) : ∀ᵐ x ∂unif (body n), 0 < n - F x := by
  have h := layer_le hn le_rfl
  have h1 : (unif (body n)).real {x | (n : ℝ) - 0 ≤ F x} = 0 := le_antisymm h measureReal_nonneg
  rw [measureReal_eq_zero_iff] at h1
  rw [ae_iff]
  convert h1 using 3
  simp

theorem ae_good (hn : 1 ≤ n) : ∀ᵐ x ∂unif (body n), x ∈ body n ∧ 0 < pr x ∧ 0 < n - F x := by
  have h1 : ∀ᵐ x ∂unif (body n), 0 < pr x :=
    Measure.ae_smul_measure (ae_restrict_of_ae ae_pr_pos) _
  filter_upwards [ae_mem_body, h1, ae_sl_pos hn] with x h1 h2 h3 using ⟨h1, h2, h3⟩

theorem lintegral_sl (hn : 1 ≤ n) :
    ∫⁻ x, ENNReal.ofReal (sl x ^ (-(1 / 2) : ℝ)) ∂unif (body n) ≤ 2 := by
  set ν := unif (body n)
  have hm : Measurable fun x : Fin n → ℝ => sl x ^ (-(1 / 2) : ℝ) :=
    continuous_sl.measurable.pow_const _
  have hnn : 0 ≤ᵐ[ν] fun x => sl x ^ (-(1 / 2) : ℝ) :=
    ae_mem_body.mono fun x hx => Real.rpow_nonneg (sl_nonneg hx) _
  rw [lintegral_eq_lintegral_meas_le ν hnn hm.aemeasurable, ← Ioc_union_Ioi_eq_Ioi (zero_le_one)]
  refine (lintegral_union_le _ _ _).trans ?_
  have h1 : ∫⁻ t in Ioc (0 : ℝ) 1, ν {a | t ≤ sl a ^ (-(1 / 2) : ℝ)} ≤ 1 := by
    calc _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun t => prob_le_one
      _ = 1 := by simp
  have h2 : ∫⁻ t in Ioi (1 : ℝ), ν {a | t ≤ sl a ^ (-(1 / 2) : ℝ)} ≤ 1 := by
    calc _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have ht1 : 1 < t := ht
          have ht0 : 0 < t := by linarith
          have hlt : t ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (by norm_num)
          have hsub : {a : Fin n → ℝ | t ≤ sl a ^ (-(1 / 2) : ℝ)} ⊆ {x | n - t ^ (-2 : ℝ) ≤ F x} := by
            intro a ha
            simp only [mem_setOf_eq] at ha ⊢
            have h3 : sl a ≤ t ^ (-2 : ℝ) := by
              rcases le_or_gt (sl a) 0 with h | h
              · exact h.trans (by positivity)
              · have := Real.rpow_le_rpow_of_nonpos ht0 ha (show (-2 : ℝ) ≤ 0 by norm_num)
                rw [← Real.rpow_mul h.le] at this
                norm_num at this
                simpa using this
            have h4 : n - F a ≤ t ^ (-2 : ℝ) := by
              rcases min_le_iff.1 h3 with h | h
              · linarith
              · exact h
            linarith
          refine (measure_mono hsub).trans ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (layer_le hn (by positivity))
      _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
          · exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
          · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
              Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
  calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add h1 h2
    _ = 2 := one_add_one_eq_two

theorem log_sq_le {z : ℝ} (hz : 1 ≤ z) : Real.log z ^ 2 ≤ 4 * z := by
  have h0 := Real.log_nonneg hz
  have h1 : Real.log z = 2 * Real.log √z := by rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log √z ≤ √z := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h3 : √z ^ 2 = z := Real.sq_sqrt (by linarith)
  have h4 : 0 ≤ Real.log √z := by linarith
  rw [h1]; nlinarith

theorem log_pr_sq_le (hn : 1 ≤ n) {x : Fin n → ℝ} (hp : 0 < pr x) :
    Real.log (pr x) ^ 2 ≤ 9 * n ^ 2 * C1 * (1 + pr x ^ (-(2 / 3) : ℝ) / C1 ^ n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := pr x ^ (-(2 / 3) : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (pr_le_one x) (by norm_num)
  have hz1 : 1 ≤ y ^ (1 / (n : ℝ)) := Real.one_le_rpow hy1 (by positivity)
  have h1 := log_sq_le hz1
  have h2 := rpow_le_C1 (n := n) (y := y) (b := 1 / n) (m := 1) (by linarith) (by positivity)
    ((div_le_one (by linarith)).2 hn') (by field_simp; exact le_rfl)
  rw [Real.rpow_one] at h2
  have h3 : Real.log (pr x) = -(3 / 2 * n) * Real.log (y ^ (1 / (n : ℝ))) := by
    rw [Real.log_rpow (by linarith), hy, Real.log_rpow hp]; field_simp
  rw [h3, mul_pow]
  calc (-(3 / 2 * (n : ℝ))) ^ 2 * Real.log (y ^ (1 / (n : ℝ))) ^ 2
      ≤ (-(3 / 2 * (n : ℝ))) ^ 2 * (4 * (C1 * (1 + y / C1 ^ n))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

theorem log_sl_sq_le {x : Fin n → ℝ} (hs : 0 < sl x) :
    Real.log (sl x) ^ 2 ≤ 16 * sl x ^ (-(1 / 2) : ℝ) := by
  have h1 := log_sq_le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (sl_le_one x)
    (show (-(1 / 2) : ℝ) ≤ 0 by norm_num))
  rw [Real.log_rpow hs] at h1
  linarith

/-- The constant in the second-moment bound. -/
noncomputable def A2 : ℝ := 3 * (48 + 18 * C1)

theorem one_le_A2 : 1 ≤ A2 := by unfold A2; linarith [one_le_C1]

theorem cr_nonneg (x : Fin n → ℝ) : 0 ≤ cr (unif (body n)) x :=
  EReal.toReal_nonneg (cramer_nonneg _ x)

theorem sl_pos {x : Fin n → ℝ} (h : 0 < n - F x) : 0 < sl x := lt_min zero_lt_one h

theorem lintegral_cr_sq (hn : 1 ≤ n) :
    ∫⁻ x, ENNReal.ofReal (cr (unif (body n)) x ^ 2) ∂unif (body n) ≤
      ENNReal.ofReal (A2 * n ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC := one_le_C1
  set ν := unif (body n)
  have hmp : Measurable fun x : Fin n → ℝ => ENNReal.ofReal (Real.log (pr x) ^ 2) :=
    ((Real.measurable_log.comp continuous_pr.measurable).pow_const 2).ennreal_ofReal
  have hms : Measurable fun x : Fin n → ℝ => ENNReal.ofReal (sl x ^ (-(1 / 2) : ℝ)) :=
    (continuous_sl.measurable.pow_const _).ennreal_ofReal
  have h1 : ∫⁻ x, ENNReal.ofReal (cr ν x ^ 2) ∂ν ≤ ∫⁻ x, (ENNReal.ofReal (48 * n ^ 2) +
      (ENNReal.ofReal 3 * ENNReal.ofReal (Real.log (pr x) ^ 2) +
        ENNReal.ofReal (48 * n ^ 2) * ENNReal.ofReal (sl x ^ (-(1 / 2) : ℝ)))) ∂ν := by
    refine lintegral_mono_ae ((ae_good hn).mono fun x ⟨hx, hp, hs⟩ => ?_)
    have hs' := sl_pos hs
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : cr ν x ≤ 4 * n - Real.log (pr x) - ((n : ℝ) + 1) / 2 * Real.log (sl x) := by
      have h := EReal.toReal_le_toReal (cramer_le hn hx hp hs')
        ((EReal.bot_lt_coe 0).trans_le (cramer_nonneg _ x)).ne' (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h
    have h3 := Real.log_nonpos hp.le (pr_le_one x)
    have h4 := Real.log_nonpos hs'.le (sl_le_one x)
    have h5 : cr ν x ≤ 4 * n + -Real.log (pr x) + n * -Real.log (sl x) := by nlinarith
    have h6 := pow_le_pow_left₀ (cr_nonneg x) h5 2
    have h7 := log_sl_sq_le hs'
    have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (n : ℝ))
    refine h6.trans ?_
    nlinarith [sq_nonneg (4 * n - -Real.log (pr x)), sq_nonneg (4 * n - n * -Real.log (sl x)),
      sq_nonneg (-Real.log (pr x) - n * -Real.log (sl x))]
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.log (pr x) ^ 2) ∂ν ≤ ENNReal.ofReal (2 * (9 * n ^ 2 * C1)) :=
    lintegral_unif_le (by positivity) fun x _ hp => ENNReal.ofReal_le_ofReal (log_pr_sq_le hn hp)
  refine h1.trans ?_
  rw [lintegral_add_left measurable_const, lintegral_add_left (by fun_prop),
    lintegral_const_mul _ hmp, lintegral_const_mul _ hms, lintegral_const, measure_univ, mul_one]
  calc _ ≤ ENNReal.ofReal (48 * n ^ 2) + (ENNReal.ofReal 3 * ENNReal.ofReal (2 * (9 * n ^ 2 * C1)) +
        ENNReal.ofReal (48 * n ^ 2) * ENNReal.ofReal 2) := by
        gcongr
        simpa using lintegral_sl hn
    _ = ENNReal.ofReal (48 * n ^ 2 + (3 * (2 * (9 * n ^ 2 * C1)) + 48 * n ^ 2 * 2)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = _ := by congr 1; unfold A2; ring

theorem cr_moments (hn : 1 ≤ n) :
    Integrable (fun x => cr (unif (body n)) x ^ 2) (unif (body n)) ∧
      ∫ x, cr (unif (body n)) x ^ 2 ∂unif (body n) ≤ A2 * n ^ 2 := by
  have hA := one_le_A2
  have h1 := lintegral_cr_sq hn
  have hm : AEStronglyMeasurable (fun x => cr (unif (body n)) x ^ 2) (unif (body n)) :=
    ((measurable_cr _).pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun x => cr (unif (body n)) x ^ 2) (unif (body n)) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **Mean and variance of the Cramér transform.** -/
theorem cramer_mean_variance : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    MemLp (fun x => (cramer (unif (body n)) x).toReal) 2 (unif (body n)) ∧
    c * n ≤ ∫ x, (cramer (unif (body n)) x).toReal ∂unif (body n) ∧
    ∫ x, (cramer (unif (body n)) x).toReal ∂unif (body n) ≤ C * n ∧
    c * n ^ 2 ≤ Var[fun x => (cramer (unif (body n)) x).toReal; unif (body n)] ∧
    Var[fun x => (cramer (unif (body n)) x).toReal; unif (body n)] ≤ C * n ^ 2 := by
  have hA := one_le_A2
  set d := Real.exp (-(2 * A2 + 3)) / (2 * Real.pi) with hd
  have hpi := Real.pi_gt_three
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := by
    rw [hd, div_le_one (by positivity)]
    have : Real.exp (-(2 * A2 + 3)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  refine ⟨d / 4, A2, by positivity, by linarith, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ν := unif (body n)
  change MemLp (cr ν) 2 ν ∧ _ ≤ ∫ x, cr ν x ∂ν ∧ ∫ x, cr ν x ∂ν ≤ _ ∧ _ ≤ Var[cr ν; ν] ∧
    Var[cr ν; ν] ≤ _
  obtain ⟨hi2, hle⟩ := cr_moments hn
  have hm := measurable_cr ν
  have hL : MemLp (cr ν) 2 ν := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi2
  have hi : Integrable (cr ν) ν := hL.integrable one_le_two
  set E := {x : Fin n → ℝ | n - d ≤ F x} with hE
  have hmE : MeasurableSet E := (isClosed_le continuous_const continuous_F).measurableSet
  have hEν : d / 4 ≤ ν.real E := layer_ge hn hd0.le hd1
  have hlow : ∀ᵐ x ∂ν, x ∈ E → (A2 + 1) * n ≤ cr ν x := by
    filter_upwards [ae_good hn] with x ⟨hx, hp, hs⟩ hxE
    have hs' := sl_pos hs
    have h1 := cramer_ge hn hs
    have h2 := cramer_le hn hx hp hs'
    have hfin : cramer ν x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    have hbot : cramer ν x ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le h1).ne'
    rw [← EReal.coe_toReal hfin hbot, EReal.coe_le_coe_iff] at h1
    have h3 : Real.log (2 * Real.pi * (n - F x)) ≤ -(2 * A2 + 3) := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h4 : n - F x ≤ d := by linarith [mem_setOf_eq ▸ hxE]
      calc 2 * Real.pi * (n - F x) ≤ 2 * Real.pi * d := by gcongr
        _ = _ := by rw [hd]; field_simp
    refine le_trans ?_ h1
    nlinarith
  have hmean : ∫ x, cr ν x ∂ν ≤ A2 * n := by
    have h1 : ∫ x, cr ν x ∂ν ≤ ∫ x, (n / 2 + cr ν x ^ 2 * (1 / (2 * n))) ∂ν := by
      refine integral_mono hi ((integrable_const _).add (hi2.mul_const _)) fun x => ?_
      have : cr ν x ^ 2 * (1 / (2 * n)) = (cr ν x ^ 2 / n) / 2 := by field_simp
      have h2 : 2 * cr ν x ≤ n + cr ν x ^ 2 / n := by
        have : (n : ℝ) + cr ν x ^ 2 / n = (n ^ 2 + cr ν x ^ 2) / n := by field_simp
        rw [this, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (n - cr ν x)]
      dsimp only
      linarith
    rw [integral_add (integrable_const _) (hi2.mul_const _), integral_mul_const, integral_const,
      probReal_univ, one_smul] at h1
    have h2 : (∫ x, cr ν x ^ 2 ∂ν) * (1 / (2 * n)) ≤ A2 * n ^ 2 * (1 / (2 * n)) := by gcongr
    have h3 : A2 * (n : ℝ) ^ 2 * (1 / (2 * n)) = A2 * n / 2 := by field_simp
    nlinarith
  refine ⟨hL, ?_, hmean, ?_, ?_⟩
  · have h1 : ∫ x, E.indicator (fun _ => (A2 + 1) * n) x ∂ν ≤ ∫ x, cr ν x ∂ν := by
      refine integral_mono_ae ((integrable_const _).indicator hmE) hi ?_
      filter_upwards [hlow] with x hx
      by_cases h : x ∈ E
      · simpa [h] using hx h
      · simpa [h] using cr_nonneg x
    rw [integral_indicator hmE, setIntegral_const, smul_eq_mul] at h1
    refine le_trans ?_ h1
    gcongr
    nlinarith
  · rw [variance_eq_integral hm.aemeasurable]
    have hi3 : Integrable (fun x => (cr ν x - ∫ y, cr ν y ∂ν) ^ 2) ν :=
      (hL.sub (memLp_const _)).integrable_sq
    have h1 : ∫ x, E.indicator (fun _ => (n : ℝ) ^ 2) x ∂ν ≤
        ∫ x, (cr ν x - ∫ y, cr ν y ∂ν) ^ 2 ∂ν := by
      refine integral_mono_ae ((integrable_const _).indicator hmE) hi3 ?_
      filter_upwards [hlow] with x hx
      by_cases h : x ∈ E
      · have h2 := hx h
        have h3 : (n : ℝ) ≤ cr ν x - ∫ y, cr ν y ∂ν := by linarith
        simpa [h] using pow_le_pow_left₀ (by positivity) h3 2
      · simpa [h] using sq_nonneg _
    rw [integral_indicator hmE, setIntegral_const, smul_eq_mul] at h1
    refine le_trans ?_ h1
    gcongr
  · exact (variance_le_expectation_sq hm.aestronglyMeasurable).trans hle

end RandPoly
