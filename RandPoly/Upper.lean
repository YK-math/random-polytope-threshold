module

public import RandPoly.Radial
public import RandPoly.Box

@[expose] public section

/-! # The integral of the missing probability -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal

namespace RandPoly

variable {n : ℕ}

@[fun_prop]
theorem continuous_pr : Continuous (pr : (Fin n → ℝ) → ℝ) := by unfold pr; fun_prop

@[fun_prop]
theorem continuous_sl : Continuous (sl : (Fin n → ℝ) → ℝ) := by unfold sl; fun_prop

theorem pr_smul_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : Fin n → ℝ) : pr (r • x) ≤ pr x := by
  unfold pr
  refine Finset.prod_le_prod₀ (fun i _ => le_min zero_le_one (abs_nonneg _)) fun i _ => ?_
  refine min_le_min le_rfl ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem pr_smul_ge {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : Fin n → ℝ) :
    r ^ n * pr x ≤ pr (r • x) := by
  have : r ^ n * pr x = ∏ i, (r * min 1 |x i|) := by
    rw [Finset.prod_mul_distrib, pr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this]
  unfold pr
  refine Finset.prod_le_prod₀
    (fun i _ => mul_nonneg h0 (le_min zero_le_one (abs_nonneg _))) fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0]
  refine le_min ?_ ?_
  · have := min_le_left 1 |x i|
    have : 0 ≤ min 1 |x i| := le_min zero_le_one (abs_nonneg _)
    nlinarith
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) h0

/-- The boundary point on each ray. -/
theorem exists_radius (hn : 1 ≤ n) {θ : Fin n → ℝ} (hθ : θ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ F (ρ • θ) = n ∧ ∀ r, 0 < r → (r • θ ∈ body n ↔ r ≤ ρ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 < ∑ i, |θ i| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hθ
    exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.2 hi⟩
  have hc : Continuous fun r : ℝ => F (r • θ) := by fun_prop
  have hR : 0 ≤ n / ∑ i, |θ i| := by positivity
  have h1 : (n : ℝ) ∈ Icc (F ((0 : ℝ) • θ)) (F ((n / ∑ i, |θ i|) • θ)) := by
    constructor
    · simp [F]
    · refine le_trans (le_of_eq ?_) (sum_abs_le_F _)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hR, ← Finset.mul_sum]
      field_simp
  obtain ⟨ρ, hρ, hρn⟩ := intermediate_value_Icc hR hc.continuousOn h1
  have hρ0 : 0 < ρ := by
    refine hρ.1.lt_of_ne ?_
    rintro rfl
    have h0 : F ((0 : ℝ) • θ) = 0 := by simp [F]
    simp only [h0] at hρn
    linarith
  refine ⟨ρ, hρ0, hρn, fun r hr => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h2 := F_smul_le (r := ρ / r) (by positivity) ((div_le_one hr).2 hlt.le) (r • θ)
    rw [smul_smul, div_mul_cancel₀ _ hr.ne'] at h2
    simp only [hρn] at h2
    have h3 : ρ / r < 1 := (div_lt_one hr).2 hlt
    have h4 : ρ / r * F (r • θ) ≤ ρ / r * n := mul_le_mul_of_nonneg_left h (by positivity)
    nlinarith
  · have h2 := F_smul_le (r := r / ρ) (by positivity) ((div_le_one hρ0).2 h) (ρ • θ)
    rw [smul_smul, div_mul_cancel₀ _ hρ0.ne'] at h2
    simp only [hρn] at h2
    have h3 : r / ρ ≤ 1 := (div_le_one hρ0).2 h
    rw [mem_body]
    nlinarith

theorem lintegral_pow_Ioc (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ r in Ioc 0 ρ, ENNReal.ofReal (r ^ (n - 1)) = ENNReal.ofReal (ρ ^ n / n) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hρ.le, integral_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp
  · exact (((continuous_id.pow _).intervalIntegrable 0 ρ).1)
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => pow_nonneg hr.1.le _

theorem subst_pow (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ r in (0 : ℝ)..ρ, r ^ (n - 1) * g ((r / ρ) ^ n) = ρ ^ n / n * ∫ v in (0 : ℝ)..1, g v := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := ρ) (g := g)
    (f := fun r => (r / ρ) ^ n) (f' := fun r => n * (r / ρ) ^ (n - 1) * (1 / ρ))
    (fun r _ => by simpa using ((hasDerivAt_id r).div_const ρ).fun_pow n) (by fun_prop) hg
  simp only [zero_div, zero_pow (show n ≠ 0 by omega), div_self hρ.ne', one_pow] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have e : ρ ^ n = ρ ^ (n - 1) * ρ := by rw [← pow_succ]; congr 1; omega
  simp only [Function.comp, div_pow, e]
  field_simp

/-- The integral over the body is controlled by a negative moment of the product. -/
theorem lintegral_exp_le (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x in body n, ENNReal.ofReal (Real.exp (-(q * (pr x * sl x ^ (((n : ℝ) + 1) / 2))))) ≤
      ENNReal.ofReal (6 * q ^ (-(2 / ((n : ℝ) + 1)))) *
        ∫⁻ x in body n, ENNReal.ofReal (pr x) ^ (-(2 / ((n : ℝ) + 1))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set k := ((n : ℝ) + 1) / 2 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith
  have hkα : 2 / ((n : ℝ) + 1) = 1 / k := by rw [hk]; field_simp
  rw [hkα]
  have hα : 0 < 1 / k := by positivity
  have hslk : Continuous fun x : Fin n → ℝ => sl x ^ k :=
    continuous_sl.rpow_const fun _ => .inr (by linarith)
  have hmB := (isClosed_body (n := n)).measurableSet
  have hmf : Measurable fun x : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-(q * (pr x * sl x ^ k)))) := by fun_prop
  have hmg : Measurable fun x : Fin n → ℝ => ENNReal.ofReal (6 * q ^ (-(1 / k))) *
      ENNReal.ofReal (pr x) ^ (-(1 / k)) := by fun_prop
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator hmB, ← lintegral_indicator hmB]
  refine lintegral_le_of_rays hn (hmf.indicator hmB) (hmg.indicator hmB) fun θ hθ => ?_
  obtain ⟨ρ, hρ, hρn, hρK⟩ := exists_radius hn hθ
  set M := pr (ρ • θ) with hM
  have hM0 : 0 ≤ M := pr_nonneg _
  have hray : ∀ φ : (Fin n → ℝ) → ℝ≥0∞, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
      (body n).indicator φ (r • θ) = ∫⁻ r in Ioc 0 ρ, ENNReal.ofReal (r ^ (n - 1)) * φ (r • θ) := by
    intro φ
    rw [← Ioi_inter_Iic, inter_comm, ← setLIntegral_indicator measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    by_cases h : r ≤ ρ
    · simp only [indicator_of_mem ((hρK r hr).2 h), indicator_of_mem (mem_Iic.2 h)]
    · simp only [indicator_of_notMem (fun h' => h ((hρK r hr).1 h')),
        indicator_of_notMem (fun h' => h (mem_Iic.1 h')), mul_zero]
  rw [hray, hray]
  have hratio : ∀ r ∈ Ioc 0 ρ, 0 ≤ r / ρ ∧ r / ρ ≤ 1 ∧ r • θ = (r / ρ) • (ρ • θ) := fun r hr =>
    ⟨div_nonneg hr.1.le hρ.le, (div_le_one hρ).2 hr.2,
      by rw [smul_smul, div_mul_cancel₀ _ hρ.ne']⟩
  -- lower bound for the right-hand side
  have hR : ENNReal.ofReal (ρ ^ n / n) *
      (ENNReal.ofReal (6 * q ^ (-(1 / k))) * ENNReal.ofReal M ^ (-(1 / k))) ≤
      ∫⁻ r in Ioc 0 ρ, ENNReal.ofReal (r ^ (n - 1)) *
        (ENNReal.ofReal (6 * q ^ (-(1 / k))) * ENNReal.ofReal (pr (r • θ)) ^ (-(1 / k))) := by
    rw [← lintegral_pow_Ioc hn hρ, ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    obtain ⟨h0, h1, h2⟩ := hratio r hr
    gcongr _ * (_ * ?_)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hα.le
    rw [h2]; exact pr_smul_le h0 h1 _
  refine le_trans ?_ hR
  rcases hM0.eq_or_lt with hMz | hMpos
  · rw [← hMz, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
    rw [ENNReal.mul_top (by simp; positivity), ENNReal.mul_top (by simp; positivity)]
    exact le_top
  have hgc : Continuous fun v : ℝ => Real.exp (-((q * M) * (v * (1 - v) ^ k))) := by
    have : Continuous fun v : ℝ => (1 - v) ^ k :=
      (continuous_const.sub continuous_id).rpow_const fun _ => .inr (by linarith)
    fun_prop
  calc ∫⁻ r in Ioc 0 ρ, ENNReal.ofReal (r ^ (n - 1)) *
        ENNReal.ofReal (Real.exp (-(q * (pr (r • θ) * sl (r • θ) ^ k))))
      ≤ ∫⁻ r in Ioc 0 ρ, ENNReal.ofReal (r ^ (n - 1) *
        Real.exp (-((q * M) * ((r / ρ) ^ n * (1 - (r / ρ) ^ n) ^ k)))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
        obtain ⟨h0, h1, h2⟩ := hratio r hr
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hr.1.le _)
        have h3 : (r / ρ) ^ n * M ≤ pr (r • θ) := by rw [h2]; exact pr_smul_ge h0 h1 _
        have h4 : (r / ρ) ^ n ≤ 1 := pow_le_one₀ h0 h1
        have h5 : 1 - (r / ρ) ^ n ≤ sl (r • θ) := by
          refine le_min (by linarith [pow_nonneg h0 n]) ?_
          have h6 := F_smul_le h0 h1 (ρ • θ)
          rw [← h2, hρn] at h6
          have h7 := one_add_mul_le_pow (a := r / ρ - 1) (by linarith) n
          rw [add_sub_cancel] at h7
          nlinarith
        have h6 : (1 - (r / ρ) ^ n) ^ k ≤ sl (r • θ) ^ k :=
          Real.rpow_le_rpow (by linarith) h5 (by linarith)
        have h7 : 0 ≤ (1 - (r / ρ) ^ n) ^ k := Real.rpow_nonneg (by linarith) _
        have h8 := mul_le_mul h3 h6 h7 (pr_nonneg _)
        have h9 := mul_le_mul_of_nonneg_left h8 hq.le
        linarith
    _ = ENNReal.ofReal (ρ ^ n / n * ∫ v in (0 : ℝ)..1,
          Real.exp (-((q * M) * (v * (1 - v) ^ k)))) := by
        rw [← subst_pow hn hρ hgc, intervalIntegral.integral_of_le hρ.le,
          ofReal_integral_eq_lintegral_ofReal]
        · have hcc : Continuous fun r : ℝ => r ^ (n - 1) *
              Real.exp (-((q * M) * ((r / ρ) ^ n * (1 - (r / ρ) ^ n) ^ k))) :=
            (continuous_id.pow _).mul (hgc.comp (by fun_prop : Continuous fun r : ℝ => (r / ρ) ^ n))
          exact (hcc.intervalIntegrable 0 ρ).1
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
            mul_nonneg (pow_nonneg hr.1.le _) (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (ρ ^ n / n * (6 * (q * M) ^ (-(1 / k)))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (integral_exp_pow_le hk1 (by positivity)) (by positivity)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_pos hMpos, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hq.le hM0]
        congr 1; ring

/-- One-dimensional factor in the negative moment. -/
noncomputable def f1 (t : ℝ) : ℝ := (min 1 |t|) ^ (-(2 / 3) : ℝ)

theorem f1_nonneg (t : ℝ) : 0 ≤ f1 t := Real.rpow_nonneg (le_min zero_le_one (abs_nonneg _)) _

theorem integrable_f1 : Integrable fun t : ℝ => Real.exp (1 - |t|) * f1 t := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (1 - t) * (min 1 t) ^ (-(2 / 3) : ℝ)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun t : ℝ => t ^ (-(2 / 3) : ℝ)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num) (a := 0) (b := 1)).1
      have h2 : IntegrableOn (fun t : ℝ => Real.exp (1 - t) * t ^ (-(2 / 3) : ℝ)) (Ioc 0 1) := by
        have := (intervalIntegral.intervalIntegrable_rpow' (r := -(2 / 3)) (by norm_num)
          (a := 0) (b := 1)).continuousOn_mul (g := fun t : ℝ => Real.exp (1 - t)) (by fun_prop)
        exact this.1
      exact h2.congr_fun (fun t ht => by simp only [min_eq_right ht.2]) measurableSet_Ioc
    · have h1 : IntegrableOn (fun t : ℝ => Real.exp 1 * Real.exp (-t)) (Ioi 1) :=
        (integrableOn_exp_neg_Ioi 1).const_mul _
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp only [min_eq_left (mem_Ioi.1 ht).le, Real.one_rpow, mul_one, sub_eq_add_neg, Real.exp_add]
  exact integrable_abs h

theorem prod_f1 (x : Fin n → ℝ) : ∏ i, f1 (x i) = pr x ^ (-(2 / 3) : ℝ) := by
  unfold f1 pr
  exact Real.finsetProd_rpow _ _ (fun i _ => le_min zero_le_one (abs_nonneg _)) _

theorem ae_pr_pos : ∀ᵐ x : Fin n → ℝ, 0 < pr x := by
  have : ∀ i : Fin n, ∀ᵐ x : Fin n → ℝ, x i ≠ 0 := fun i => by
    have h := Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i 0
    rw [← volume_pi] at h
    rw [ae_iff]
    simpa using h
  filter_upwards [ae_all_iff.2 this] with x hx
  exact Finset.prod_pos fun i _ => lt_min zero_lt_one (abs_pos.2 (hx i))

/-- The constant of the negative moment. -/
noncomputable def C1 : ℝ := max 1 (∫ t : ℝ, Real.exp (1 - |t|) * f1 t)

theorem one_le_C1 : 1 ≤ C1 := le_max_left _ _

theorem lintegral_pr_neg : ∫⁻ x in body n, ENNReal.ofReal (pr x ^ (-(2 / 3) : ℝ)) ≤
    ENNReal.ofReal (C1 ^ n) := by
  simp only [← prod_f1]
  refine (lintegral_body_le f1 f1_nonneg integrable_f1).trans (ENNReal.ofReal_le_ofReal ?_)
  exact pow_le_pow_left₀ (integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le (f1_nonneg t))
    (le_max_right _ _) n

/-- A weighted power inequality, used in place of Jensen's inequality. -/
theorem rpow_le_C1 {y b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b) (hb1 : b ≤ 1) {m : ℝ} (hm : n * b ≤ m) :
    y ^ b ≤ C1 ^ m * (1 + y / C1 ^ n) := by
  have hC := one_le_C1
  have hM : 0 < C1 ^ n := by positivity
  have h1 : (y / C1 ^ n) ^ b ≤ 1 + y / C1 ^ n := by
    have hz : 0 ≤ y / C1 ^ n := by positivity
    rcases le_or_gt (y / C1 ^ n) 1 with h | h
    · exact (Real.rpow_le_one hz h hb).trans (by linarith)
    · have : (y / C1 ^ n) ^ b ≤ y / C1 ^ n := by
        simpa using Real.rpow_le_rpow_of_exponent_le h.le hb1
      linarith
  have h2 : (C1 ^ n) ^ b ≤ C1 ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hC hm
  calc y ^ b = (C1 ^ n) ^ b * (y / C1 ^ n) ^ b := by
        rw [← Real.mul_rpow hM.le (by positivity), mul_div_cancel₀ _ hM.ne']
    _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by positivity)

/-- A bound for averages of functions controlled by the negative moment. -/
theorem lintegral_unif_le {φ : (Fin n → ℝ) → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ body n, 0 < pr x → φ x ≤
      ENNReal.ofReal (c * (1 + pr x ^ (-(2 / 3) : ℝ) / C1 ^ n))) :
    ∫⁻ x, φ x ∂unif (body n) ≤ ENNReal.ofReal (2 * c) := by
  have hC := one_le_C1
  have hM : 0 < C1 ^ n := by positivity
  set V := volume (body n)
  have h1 : ∫⁻ x in body n, φ x ≤ ENNReal.ofReal c * (V + 1) := by
    have h2 : ∫⁻ x in body n, φ x ≤ ∫⁻ x in body n, ENNReal.ofReal c *
        (1 + ENNReal.ofReal ((C1 ^ n)⁻¹) * ENNReal.ofReal (pr x ^ (-(2 / 3) : ℝ))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem isClosed_body.measurableSet, ae_restrict_of_ae ae_pr_pos]
        with x hx hp
      refine (h x hx hp).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
    refine h2.trans ?_
    have hm : Measurable fun x : Fin n → ℝ => pr x ^ (-(2 / 3) : ℝ) :=
      continuous_pr.measurable.pow_const _
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left measurable_const,
      lintegral_const_mul _ (by fun_prop), lintegral_const, Measure.restrict_apply_univ, one_mul]
    gcongr
    calc ENNReal.ofReal ((C1 ^ n)⁻¹) * ∫⁻ x in body n, ENNReal.ofReal (pr x ^ (-(2 / 3) : ℝ))
        ≤ ENNReal.ofReal ((C1 ^ n)⁻¹) * ENNReal.ofReal (C1 ^ n) := by
          gcongr; exact lintegral_pr_neg
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]
  rw [unif, lintegral_smul_measure, smul_eq_mul]
  calc V⁻¹ * ∫⁻ x in body n, φ x ≤ V⁻¹ * (ENNReal.ofReal c * (V + V)) := by
        gcongr
        refine h1.trans ?_
        gcongr
        exact one_le_volume_body
    _ = ENNReal.ofReal c * 2 * (V⁻¹ * V) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel volume_body_ne_zero volume_body_ne_top, mul_one, mul_comm 2 c,
          ENNReal.ofReal_mul hc]
        simp

theorem lintegral_pr_unif (hn : 2 ≤ n) :
    ∫⁻ x, ENNReal.ofReal (pr x) ^ (-(2 / ((n : ℝ) + 1))) ∂unif (body n) ≤
      ENNReal.ofReal (2 * C1 ^ (3 : ℝ)) := by
  have hC := one_le_C1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine lintegral_unif_le (by positivity) fun x hx hp => ?_
  rw [ENNReal.ofReal_rpow_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  have e : pr x ^ (-(2 / ((n : ℝ) + 1))) = (pr x ^ (-(2 / 3) : ℝ)) ^ (3 / ((n : ℝ) + 1)) := by
    rw [← Real.rpow_mul hp.le]; congr 1; field_simp
  rw [e]
  refine rpow_le_C1 (by positivity) (by positivity) ?_ ?_
  · rw [div_le_one (by positivity)]; linarith
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith

/-- The average missing probability is at most a constant times `N ^ (-2 / (n + 1))`. -/
theorem lintegral_miss_le (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ x, miss (unif (body n)) (Fin N) x ∂unif (body n) ≤
      ENNReal.ofReal (36 * 3456 ^ 2 * C1 ^ (3 : ℝ) * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1)))) := by
  have hC := one_le_C1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set q : ℝ := N / 3456 ^ n with hq
  have hq0 : 0 < q := by positivity
  set α := 2 / ((n : ℝ) + 1) with hα
  have h1 : ∫⁻ x, miss (unif (body n)) (Fin N) x ∂unif (body n) ≤
      ENNReal.ofReal 3 * ∫⁻ x, ENNReal.ofReal
        (Real.exp (-(q * (pr x * sl x ^ (((n : ℝ) + 1) / 2))))) ∂unif (body n) := by
    have hslk : Continuous fun x : Fin n → ℝ => sl x ^ (((n : ℝ) + 1) / 2) :=
      continuous_sl.rpow_const fun _ => .inr (by positivity)
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono_ae (ae_mem_body.mono fun x hx => ?_)
    have hfin : miss (unif (body n)) (Fin N) x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (miss_le_one _ x)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (miss_body_le (by omega) hx N)
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(q * (pr x * sl x ^ (((n : ℝ) + 1) / 2)))))
      ∂unif (body n) ≤ ENNReal.ofReal (6 * q ^ (-α)) *
        ∫⁻ x, ENNReal.ofReal (pr x) ^ (-α) ∂unif (body n) := by
    rw [unif, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
    gcongr
    exact lintegral_exp_le (by omega) hq0
  have h3 : q ^ (-α) ≤ 3456 ^ 2 * (N : ℝ) ^ (-α) := by
    rw [hq, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, mul_comm]
    gcongr
    rw [Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hα, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast; linarith
  calc _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (6 * q ^ (-α)) *
        ENNReal.ofReal (2 * C1 ^ (3 : ℝ))) := by
        refine h1.trans ?_
        gcongr
        refine h2.trans ?_
        gcongr
        exact lintegral_pr_unif hn
    _ = ENNReal.ofReal (3 * (6 * q ^ (-α) * (2 * C1 ^ (3 : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc 3 * (6 * q ^ (-α) * (2 * C1 ^ (3 : ℝ))) = 36 * C1 ^ (3 : ℝ) * q ^ (-α) := by ring
          _ ≤ 36 * C1 ^ (3 : ℝ) * (3456 ^ 2 * (N : ℝ) ^ (-α)) := by gcongr
          _ = _ := by ring

end RandPoly
