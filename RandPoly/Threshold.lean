module

public import RandPoly.Upper

@[expose] public section

/-! # Expected missing volume, and the failure of sharp thresholds -/

set_option linter.deprecated false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RandPoly

variable {n : ℕ}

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

/-- A sharp threshold around the sequence `T`. -/
def HasSharpThreshold (μ : ∀ n : ℕ, Measure (Fin n → ℝ)) (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (((1 - ε) * T n : ℝ) : EReal) ≤ rhoLower (μ n) (δ n) ∧
      rhoUpper (μ n) (δ n) ≤ (((1 + ε) * T n : ℝ) : EReal)

theorem hullMass_add_miss (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (N : ℕ) :
    hullMass μ N + ∫⁻ x, miss μ (Fin N) x ∂μ = 1 := by
  set P := Measure.pi (fun _ : Fin N => μ)
  set A : Set ((Fin N → Fin n → ℝ) × (Fin n → ℝ)) := {p | p.2 ∈ convexHull ℝ (range p.1)}
  have hA : MeasurableSet A := measurableSet_hull
  have h1 : (P.prod μ) A = hullMass μ N := Measure.prod_apply hA
  have h2 : (P.prod μ) Aᶜ = ∫⁻ x, miss μ (Fin N) x ∂μ := Measure.prod_apply_symm hA.compl
  rw [← h1, ← h2, measure_add_measure_compl hA, measure_univ]

theorem one_sub_hullMass (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (N : ℕ) :
    1 - (hullMass μ N).toReal = (∫⁻ x, miss μ (Fin N) x ∂μ).toReal := by
  have h := hullMass_add_miss μ N
  have h1 : hullMass μ N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_self_add)
  have h2 : ∫⁻ x, miss μ (Fin N) x ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at h3
  linarith

theorem missing_le (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) : 1 - (hullMass (unif (body n)) N).toReal ≤
    36 * 3456 ^ 2 * C1 ^ (3 : ℝ) * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) := by
  have := one_le_C1
  rw [one_sub_hullMass]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_miss_le hn hN)

theorem missing_ge (hn : 1 ≤ n) {N : ℕ} (hN : 1 ≤ N) :
    1 / 2304 * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) ≤ 1 - (hullMass (unif (body n)) N).toReal := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set α := 2 / ((n : ℝ) + 1) with hα
  set k := ((n : ℝ) + 1) / 2 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith
  have hkα : -α * k = -1 := by rw [hk, hα]; field_simp
  set d := 1 / 288 * (N : ℝ) ^ (-α) with hd
  have hNα : (N : ℝ) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN' (by rw [hα, neg_nonpos]; positivity)
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have hdk : N * (12 ^ n * d ^ k) ≤ 1 / 2 := by
    have h1 : d ^ k = (1 / 288) ^ k * (N : ℝ)⁻¹ := by
      rw [hd, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity), hkα,
        Real.rpow_neg_one]
    have h2 : ((1 : ℝ) / 288) ^ k = (1 / 2) ^ k * (12 ^ (n + 1))⁻¹ := by
      have : (1 : ℝ) / 288 = (1 / 2) * (12 ^ (2 : ℝ))⁻¹ := by norm_num
      rw [this, Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      congr 3; rw [hk]; push_cast; ring
    have h3 : ((1 : ℝ) / 2) ^ k ≤ 1 / 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk1
    rw [h1, h2, pow_succ]
    have : (N : ℝ) * (12 ^ n * ((1 / 2) ^ k * (12 ^ n * 12)⁻¹ * (N : ℝ)⁻¹)) = (1 / 2) ^ k / 12 := by
      field_simp
    rw [this]; linarith
  rw [one_sub_hullMass]
  have hmF : MeasurableSet {x : Fin n → ℝ | n - d ≤ F x} :=
    (isClosed_le continuous_const continuous_F).measurableSet
  have hfin : ∫⁻ x, miss (unif (body n)) (Fin N) x ∂unif (body n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hullMass_add_miss (unif (body n)) N) ▸ le_add_self)
  have h1 : ENNReal.ofReal (1 / 2) * unif (body n) {x | n - d ≤ F x} ≤
      ∫⁻ x, miss (unif (body n)) (Fin N) x ∂unif (body n) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hmF fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    have h2 := miss_ge hn hd0 hx N
    exact ENNReal.ofReal_le_of_le_toReal (by linarith)
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h2
  have h3 := layer_ge hn hd0.le hd1
  change _ * (unif (body n)).real _ ≤ _ at h2
  refine le_trans ?_ h2
  calc 1 / 2304 * (N : ℝ) ^ (-α) = 1 / 2 * (d / 4) := by rw [hd]; ring
    _ ≤ _ := by gcongr

/-- **Expected missing volume.** -/
theorem missing_volume : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n N : ℕ, 2 ≤ n → 1 ≤ N →
    c * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) ≤ 1 - (hullMass (unif (body n)) N).toReal ∧
      1 - (hullMass (unif (body n)) N).toReal ≤ C * (N : ℝ) ^ (-(2 / ((n : ℝ) + 1))) := by
  have := one_le_C1
  exact ⟨1 / 2304, 36 * 3456 ^ 2 * C1 ^ (3 : ℝ), by norm_num, by positivity,
    fun n N hn hN => ⟨missing_ge (by omega) hN, missing_le hn hN⟩⟩

/-- **No sharp threshold**, around any sequence. -/
theorem no_sharp_threshold (T : ℕ → ℝ) : ¬HasSharpThreshold (fun n => unif (body n)) T := by
  intro hT
  obtain ⟨c, C, hc, hC, hcC⟩ := missing_volume
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  set a := Real.log (4 * C') with ha
  have ha0 : 0 < a := Real.log_pos (by linarith)
  have hea : Real.exp a = 4 * C' := Real.exp_log (by linarith)
  obtain ⟨δ, hδ, hev⟩ := hT (1 / 2) (by norm_num) (by norm_num)
  have hη : 0 < min (1 / 2) (c / 2 * Real.exp (-(8 * a))) := by positivity
  obtain ⟨n, ⟨h1, h2⟩, hδn, hn⟩ := (hev.and ((hδ.eventually_lt_const hη).and
    (eventually_ge_atTop 2))).exists
  have hδ1 := hδn.trans_le (min_le_left _ _)
  have hδ2 := hδn.trans_le (min_le_right _ _)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set α := 2 / ((n : ℝ) + 1) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one (by positivity)]; linarith
  have hαn : α * (n + 1) = 2 := by rw [hα]; field_simp
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two) hα1
  have hexpα : ∀ r : ℝ, Real.exp r ^ α = Real.exp (α * r) := fun r => by
    rw [← Real.exp_mul, mul_comm]
  have hlow : rhoLower (unif (body n)) (δ n) ≤ ((a * n : ℝ) : EReal) := by
    refine iSup₂_le fun r hr => EReal.coe_le_coe_iff.2 ?_
    obtain ⟨hr0, hr⟩ := hr
    have he1 : 1 ≤ Real.exp r := Real.one_le_exp hr0.le
    set N := ⌊Real.exp r⌋₊ with hN
    have hN1 : 1 ≤ N := (Nat.one_le_floor_iff _).2 he1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN2 : Real.exp r ≤ 2 * N := by linarith [Nat.lt_floor_add_one (Real.exp r)]
    have h3 := ENNReal.toReal_mono (by finiteness) (hr N (Nat.floor_le (Real.exp_pos r).le))
    have h4 : (ENNReal.ofReal (δ n)).toReal ≤ 1 / 2 := by
      rw [ENNReal.toReal_ofReal']; exact max_le hδ1.le (by norm_num)
    have h5 := (hcC n N hn hN1).2
    have h6 : (1 : ℝ) / 2 ≤ C' * (N : ℝ) ^ (-α) := by
      have : C * (N : ℝ) ^ (-α) ≤ C' * (N : ℝ) ^ (-α) := by gcongr; exact le_max_left _ _
      linarith
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h6
    have h7 : Real.exp (α * r) ≤ Real.exp a := by
      rw [hea, ← hexpα]
      calc Real.exp r ^ α ≤ (2 * N) ^ α := by gcongr
        _ = 2 ^ α * N ^ α := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (N : ℝ) ^ α := by gcongr
        _ ≤ _ := by linarith
    have h8 := Real.exp_le_exp.1 h7
    have h9 : 2 * r ≤ a * (n + 1) := by
      calc 2 * r = α * r * (n + 1) := by rw [← hαn]; ring
        _ ≤ _ := by gcongr
    nlinarith
  have hup : ((4 * a * n : ℝ) : EReal) ≤ rhoUpper (unif (body n)) (δ n) := by
    refine le_iInf₂ fun r hr => EReal.coe_le_coe_iff.2 ?_
    obtain ⟨hr0, hr⟩ := hr
    by_contra hlt
    rw [not_le] at hlt
    have he1 : 1 ≤ Real.exp r := Real.one_le_exp hr0.le
    set N := ⌈Real.exp r⌉₊ with hN
    have hN0 := Nat.le_ceil (Real.exp r)
    have hN1' : (1 : ℝ) ≤ N := he1.trans hN0
    have hN1 : 1 ≤ N := by exact_mod_cast hN1'
    have hN2 : (N : ℝ) ≤ 2 * Real.exp r := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos r).le]
    have hfin : hullMass (unif (body n)) N ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((hullMass_add_miss (unif (body n)) N) ▸ le_self_add)
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 (hr N hN0)
    have h5 := (hcC n N hn hN1).1
    have h6 : (N : ℝ) ^ α ≤ 2 * Real.exp (8 * a) := by
      calc (N : ℝ) ^ α ≤ (2 * Real.exp r) ^ α :=
          Real.rpow_le_rpow (by positivity) hN2 hα0.le
        _ = 2 ^ α * Real.exp (α * r) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos r).le, hexpα]
        _ ≤ 2 * Real.exp (8 * a) := by
          refine mul_le_mul h2α (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
          have : α * r ≤ α * (4 * a * (n + 1)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hα0.le
          have e : α * (4 * a * (n + 1)) = 4 * a * (α * (n + 1)) := by ring
          rw [e, hαn] at this
          linarith
    have h7 : (2 * Real.exp (8 * a))⁻¹ ≤ (N : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) h6
    have h8 : c / 2 * Real.exp (-(8 * a)) = c * (2 * Real.exp (8 * a))⁻¹ := by
      rw [Real.exp_neg, mul_inv]; ring
    have h9 := mul_le_mul_of_nonneg_left h7 hc.le
    linarith
  have h3 := EReal.coe_le_coe_iff.1 (h1.trans hlow)
  have h4 := EReal.coe_le_coe_iff.1 (hup.trans h2)
  have : 0 < a * n := by positivity
  linarith

end RandPoly
