module

public import RandPoly.Hull
public import RandPoly.Body

@[expose] public section

/-! # Caps, and the lower bound for the missing volume -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal

namespace RandPoly

variable {n : ℕ}

/-- The sign of a real number, with value `1` at the origin. -/
noncomputable def sg (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- A subgradient of `F` at `x`. -/
noncomputable def grad (x : Fin n → ℝ) (i : Fin n) : ℝ := sg (x i) * (1 + 2 * |x i| / n)

theorem abs_sg (t : ℝ) : |sg t| = 1 := by unfold sg; split_ifs <;> simp

theorem sg_mul_abs (t : ℝ) : sg t * |t| = t := by
  unfold sg; split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

theorem abs_grad (x : Fin n → ℝ) (i : Fin n) : |grad x i| = 1 + 2 * |x i| / n := by
  rw [grad, abs_mul, abs_sg, one_mul, abs_of_nonneg (by positivity)]

theorem F_add_eq (x h : Fin n → ℝ) : F (x + h) - F x - ∑ i, grad x i * h i - (∑ i, h i ^ 2) / n =
    ∑ i, (|x i + h i| - |x i| - sg (x i) * h i) := by
  have : ∀ i, grad x i * h i = sg (x i) * h i + 2 * x i * h i / n := by
    intro i
    rw [grad]
    linear_combination (2 * h i / n) * sg_mul_abs (x i)
  simp only [F, Pi.add_apply, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_sq,
    ← Finset.sum_div]
  ring

theorem F_add_ge (x h : Fin n → ℝ) :
    F x + ∑ i, grad x i * h i + (∑ i, h i ^ 2) / n ≤ F (x + h) := by
  have h1 := F_add_eq x h
  have h2 : 0 ≤ ∑ i, (|x i + h i| - |x i| - sg (x i) * h i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    unfold sg; split_ifs with h0
    · rw [abs_of_nonneg h0]; linarith [le_abs_self (x i + h i)]
    · rw [abs_of_neg (not_le.1 h0)]; linarith [neg_le_abs (x i + h i)]
  linarith

theorem F_add_eq_of_le {x h : Fin n → ℝ} (hh : ∀ i, |h i| ≤ |x i|) :
    F (x + h) = F x + ∑ i, grad x i * h i + (∑ i, h i ^ 2) / n := by
  have h1 := F_add_eq x h
  have h2 : ∑ i, (|x i + h i| - |x i| - sg (x i) * h i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 := abs_le.1 (hh i)
    unfold sg; split_ifs with h0
    · rw [abs_of_nonneg h0] at h3 ⊢; rw [abs_of_nonneg (by linarith)]; ring
    · have h0' := not_le.1 h0
      rw [abs_of_neg h0'] at h3 ⊢; rw [abs_of_nonpos (by linarith)]; ring
  linarith

/-- The cap in coordinates centred at `x`. -/
def cap (x : Fin n → ℝ) (d : ℝ) : Set (Fin n → ℝ) :=
  {h | 0 ≤ ∑ i, grad x i * h i ∧ ∑ i, grad x i * h i + (∑ i, h i ^ 2) / n ≤ d}

theorem volume_slab_le {a c d : ℝ} (ha : 1 ≤ |a|) (hd : 0 ≤ d) :
    volume {t : ℝ | 0 ≤ a * t + c ∧ a * t + c ≤ d} ≤ ENNReal.ofReal d := by
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have : {t : ℝ | 0 ≤ a * t + c ∧ a * t + c ≤ d} = (a * ·) ⁻¹' Icc (-c) (d - c) := by
    ext t; simp only [mem_setOf_eq, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [this, Real.volume_preimage_mul_left ha0, Real.volume_Icc, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_inv]
  apply ENNReal.ofReal_le_ofReal
  have : |a|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  nlinarith

theorem lintegral_gauss (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (Real.exp (-(∑ i, y i ^ 2) / d)) =
      ENNReal.ofReal (√(Real.pi * d) ^ m) := by
  have e : ∀ y : Fin m → ℝ, Real.exp (-(∑ i, y i ^ 2) / d) = ∏ i, Real.exp (-d⁻¹ * y i ^ 2) := by
    intro y; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_volume_eq_pow fun t : ℝ => Real.exp (-d⁻¹ * t ^ 2), integral_gaussian,
      Fintype.card_fin, div_inv_eq_mul]
  · exact Integrable.fintype_prod (f := fun _ t => Real.exp (-d⁻¹ * t ^ 2)) fun _ =>
      integrable_exp_neg_mul_sq (inv_pos.2 hd)
  · exact .of_forall fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le

theorem measurableSet_cap (x : Fin n → ℝ) (d : ℝ) : MeasurableSet (cap x d) := by
  have h1 : Continuous fun h : Fin n → ℝ => ∑ i, grad x i * h i := by fun_prop
  have h2 : Continuous fun h : Fin n → ℝ => ∑ i, grad x i * h i + (∑ i, h i ^ 2) / n := by fun_prop
  exact ((isClosed_le continuous_const h1).inter (isClosed_le h2 continuous_const)).measurableSet

theorem volume_cap_le {m : ℕ} (x : Fin (m + 1) → ℝ) {d : ℝ} (hd : 0 < d) :
    volume (cap x d) ≤ ENNReal.ofReal (d * (Real.exp (m + 1) * √(Real.pi * d) ^ m)) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  rw [← hmp.measure_preimage (measurableSet_cap x d).nullMeasurableSet]
  have hmS := (measurableSet_cap x d).preimage hmp.measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmS]
  have key : ∀ y : Fin m → ℝ, volume ((fun t : ℝ => (t, y)) ⁻¹'
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹' cap x d)) ≤
      ENNReal.ofReal (d * Real.exp (m + 1)) *
        ENNReal.ofReal (Real.exp (-(∑ i, y i ^ 2) / d)) := by
    intro y
    set c := ∑ i : Fin m, grad x i.succ * y i with hc
    have hsub : (fun t : ℝ => (t, y)) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹' cap x d) ⊆
        {t : ℝ | (0 ≤ grad x 0 * t + c ∧ grad x 0 * t + c ≤ d) ∧
          ∑ i, y i ^ 2 ≤ d * (m + 1)} := by
      intro t ht
      simp only [mem_preimage, cap, mem_setOf_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ] at ht
      obtain ⟨h1, h2⟩ := ht
      have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h3 : 0 ≤ (t ^ 2 + ∑ i, y i ^ 2) / ((m + 1 : ℕ) : ℝ) := by positivity
      refine ⟨⟨h1, by linarith⟩, ?_⟩
      have h4 : (t ^ 2 + ∑ i, y i ^ 2) / ((m + 1 : ℕ) : ℝ) ≤ d := by linarith
      rw [div_le_iff₀ hm] at h4
      push_cast at h4
      nlinarith [sq_nonneg t]
    refine (measure_mono hsub).trans ?_
    by_cases hy : ∑ i, y i ^ 2 ≤ d * (m + 1)
    · simp only [hy, and_true]
      have ha : 1 ≤ |grad x 0| := by
        rw [abs_grad]; linarith [show 0 ≤ 2 * |x 0| / ((m + 1 : ℕ) : ℝ) by positivity]
      refine (volume_slab_le ha hd.le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right hd.le (Real.one_le_exp ?_)
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hd]
      linarith
    · simp [hy]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_gauss m hd, ← ENNReal.ofReal_mul (by positivity),
    mul_assoc]

/-- The half-space bound for the mass near the boundary. -/
theorem unif_halfspace_le (hn : 1 ≤ n) {x : Fin n → ℝ} {d : ℝ} (hd : 0 < d) (hx : n - d ≤ F x) :
    (unif (body n)).real {y | 0 ≤ ∑ i, grad x i * (y i - x i)} ≤
      12 ^ n * d ^ (((n : ℝ) + 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmeas : MeasurableSet {y : Fin (m + 1) → ℝ | 0 ≤ ∑ i, grad x i * (y i - x i)} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h1 : volume ({y : Fin (m + 1) → ℝ | 0 ≤ ∑ i, grad x i * (y i - x i)} ∩ body (m + 1)) ≤
      volume (cap x d) := by
    rw [← measure_preimage_add_right volume x]
    refine measure_mono fun h hh => ?_
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, Pi.add_apply, add_sub_cancel_right] at hh
    refine ⟨hh.1, ?_⟩
    have h2 := F_add_ge x h
    have h3 := mem_body.1 hh.2
    rw [add_comm h x] at h3
    linarith
  have h2 := ENNReal.toReal_mono (by finiteness)
    (((unif_apply_le hmeas).trans h1).trans (volume_cap_le x hd))
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  refine h2.trans ?_
  have e1 : √(Real.pi * d) ^ m = √Real.pi ^ m * √d ^ m := by
    rw [Real.sqrt_mul Real.pi_pos.le, mul_pow]
  have e2 : d * √d ^ m = d ^ (((m + 1 : ℕ) + 1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    nth_rw 1 [← Real.rpow_one d]
    rw [← Real.rpow_add hd]; congr 1; push_cast; ring
  have e3 : Real.exp (m + 1) ≤ 3 ^ (m + 1) := by
    have : Real.exp ((m : ℝ) + 1) = Real.exp 1 ^ (m + 1) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have e4 : √Real.pi ^ m ≤ 4 ^ (m + 1) := by
    have h1 : √Real.pi ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 m).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
  calc d * (Real.exp (m + 1) * √(Real.pi * d) ^ m)
      = (Real.exp (m + 1) * √Real.pi ^ m) * (d * √d ^ m) := by rw [e1]; ring
    _ ≤ (3 ^ (m + 1) * 4 ^ (m + 1)) * (d * √d ^ m) := by gcongr
    _ = _ := by rw [e2, ← mul_pow]; norm_num

theorem exists_halfspace {ι : Type*} [Fintype ι] {x : Fin n → ℝ} {ω : ι → Fin n → ℝ}
    (h : x ∈ convexHull ℝ (range ω)) (g : Fin n → ℝ) : ∃ i, 0 ≤ ∑ j, g j * (ω i j - x j) := by
  by_contra! hc
  have hconv : Convex ℝ {y : Fin n → ℝ | ∑ j, g j * (y j - x j) < 0} := by
    intro y hy z hz a b ha hb hab
    simp only [mem_setOf_eq] at hy hz ⊢
    have : ∑ j, g j * ((a • y + b • z) j - x j) =
        a * ∑ j, g j * (y j - x j) + b * ∑ j, g j * (z j - x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (g j * x j) * hab
    rw [this]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hz
    · nlinarith [mul_neg_of_pos_of_neg ha' hy, mul_nonpos_of_nonneg_of_nonpos hb hz.le]
  have := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hc i) hconv h
  simp at this

theorem miss_ge (hn : 1 ≤ n) {x : Fin n → ℝ} {d : ℝ} (hd : 0 < d) (hx : n - d ≤ F x) (N : ℕ) :
    1 - N * (12 ^ n * d ^ (((n : ℝ) + 1) / 2)) ≤ (miss (unif (body n)) (Fin N) x).toReal := by
  set μ := unif (body n)
  set P := Measure.pi (fun _ : Fin N => μ)
  have h4 : P.real {ω | x ∉ convexHull ℝ (range ω)} = 1 - P.real {ω | x ∈ convexHull ℝ (range ω)} :=
    probReal_compl_eq_one_sub (measurableSet_hull_left x)
  change _ ≤ P.real _
  rw [h4]
  have hsub : {ω : Fin N → Fin n → ℝ | x ∈ convexHull ℝ (range ω)} ⊆
      ⋃ i, (fun ω => ω i) ⁻¹' {y | 0 ≤ ∑ j, grad x j * (y j - x j)} := fun ω hω =>
    mem_iUnion.2 (exists_halfspace hω (grad x))
  have hmeas : MeasurableSet {y : Fin n → ℝ | 0 ≤ ∑ i, grad x i * (y i - x i)} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have h5 : P.real {ω | x ∈ convexHull ℝ (range ω)} ≤
      ∑ _i : Fin N, μ.real {y | 0 ≤ ∑ j, grad x j * (y j - x j)} := by
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    exact (measurePreserving_eval (fun _ : Fin N => μ) i).measureReal_preimage hmeas.nullMeasurableSet
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 := mul_le_mul_of_nonneg_left (unif_halfspace_le hn hd hx) (Nat.cast_nonneg (α := ℝ) N)
  linarith

end RandPoly
