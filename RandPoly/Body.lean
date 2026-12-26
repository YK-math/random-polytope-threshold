module

public import Mathlib

@[expose] public section

/-! # The convex body, its volume, and its thin boundary layer -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace RandPoly

variable {n : ℕ}

/-- The function whose sublevel set is the body. -/
noncomputable def F (x : Fin n → ℝ) : ℝ := ∑ i, |x i| + (∑ i, x i ^ 2) / n

/-- The convex body. -/
def body (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| + (∑ i, x i ^ 2) / n ≤ n}

theorem mem_body {x : Fin n → ℝ} : x ∈ body n ↔ F x ≤ n := Iff.rfl

@[fun_prop]
theorem continuous_F : Continuous (F : (Fin n → ℝ) → ℝ) := by unfold F; fun_prop

theorem F_nonneg (x : Fin n → ℝ) : 0 ≤ F x := by unfold F; positivity

theorem F_neg (x : Fin n → ℝ) : F (-x) = F x := by simp [F]

theorem isClosed_body : IsClosed (body n) := isClosed_le continuous_F continuous_const

theorem neg_mem_body {x : Fin n → ℝ} (h : x ∈ body n) : -x ∈ body n := by
  rw [mem_body, F_neg]; exact h

theorem sum_abs_le_F (x : Fin n → ℝ) : ∑ i, |x i| ≤ F x := by
  unfold F; linarith [show 0 ≤ (∑ i, x i ^ 2) / (n : ℝ) by positivity]

theorem abs_le_of_mem {x : Fin n → ℝ} (h : x ∈ body n) (i : Fin n) : |x i| ≤ n :=
  (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    ((sum_abs_le_F x).trans h)

theorem isCompact_body : IsCompact (body n) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_body ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := n)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  exact fun i => abs_le_of_mem hx i

theorem convexOn_F : ConvexOn ℝ univ (F : (Fin n → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold F
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ i, |a * x i + b * y i| ≤ a * ∑ i, |x i| + b * ∑ i, |y i| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : ∑ i, (a * x i + b * y i) ^ 2 ≤ a * ∑ i, x i ^ 2 + b * ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div, mul_div_assoc, mul_div_assoc] at h3
  linarith

theorem convex_body : Convex ℝ (body n) := by
  simpa [body, F] using (convexOn_F (n := n)).convex_le n

theorem F_smul_ge {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : Fin n → ℝ) : r ^ 2 * F x ≤ F (r • x) := by
  unfold F
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0, mul_pow, ← Finset.mul_sum]
  have : 0 ≤ ∑ i, |x i| := by positivity
  have h2 : r ^ 2 ≤ r := by nlinarith
  rw [mul_add, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right h2 this]

theorem F_smul_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : Fin n → ℝ) : F (r • x) ≤ r * F x := by
  unfold F
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h0, mul_pow, ← Finset.mul_sum]
  have : 0 ≤ (∑ i, x i ^ 2) / (n : ℝ) := by positivity
  have h2 : r ^ 2 ≤ r := by nlinarith
  rw [mul_add, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right h2 this]

theorem one_le_volume_body : 1 ≤ volume (body n) := by
  have h : (Set.pi univ fun _ : Fin n => Icc (-(1 / 2) : ℝ) (1 / 2)) ⊆ body n := by
    intro x hx
    have hx' : ∀ i, |x i| ≤ 1 / 2 := fun i => abs_le.2 (hx i trivial)
    have h1 : ∑ i, |x i| ≤ n * (1 / 2) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx' i
    have h2 : ∑ i, x i ^ 2 ≤ n * (1 / 4) := by
      have : ∀ i, x i ^ 2 ≤ 1 / 4 := fun i => by
        rw [← sq_abs]; nlinarith [hx' i, abs_nonneg (x i)]
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
    rw [mem_body, F]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (∑ i, x i ^ 2) / (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  calc (1 : ℝ≥0∞) = volume (Set.pi univ fun _ : Fin n => Icc (-(1 / 2) : ℝ) (1 / 2)) := by
        rw [volume_pi_pi]; simp; norm_num
    _ ≤ _ := measure_mono h

theorem volume_body_ne_top : volume (body n) ≠ ⊤ := isCompact_body.measure_lt_top.ne

theorem volume_body_ne_zero : volume (body n) ≠ 0 :=
  (zero_lt_one.trans_le one_le_volume_body).ne'

theorem integrable_abs {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) : Integrable fun t => f |t| := by
  have h1 : IntegrableOn (fun t => f |t|) (Ioi 0) :=
    hf.congr_fun (fun t ht => by simp [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t => f |t|) (Iio 0) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 h1
    have e : (Neg.neg ⁻¹' Ioi 0 : Set ℝ) = Iio 0 := by ext; simp
    rw [e] at h
    exact h.congr_fun (fun t _ => by simp) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio (by simp)).2 h2).union h1

/-- An integral over the body is at most the integral of a product. -/
theorem lintegral_body_le (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t)
    (hf : Integrable fun t => Real.exp (1 - |t|) * f t) :
    ∫⁻ x in body n, ENNReal.ofReal (∏ i, f (x i)) ≤
      ENNReal.ofReal ((∫ t : ℝ, Real.exp (1 - |t|) * f t) ^ n) := by
  have h1 : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i, (Real.exp (1 - |x i|) * f (x i))) =
      ENNReal.ofReal ((∫ t : ℝ, Real.exp (1 - |t|) * f t) ^ n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_fintype_prod_volume_eq_pow fun t : ℝ => Real.exp (1 - |t|) * f t,
        Fintype.card_fin]
    · exact Integrable.fintype_prod (f := fun _ t => Real.exp (1 - |t|) * f t) fun _ => hf
    · exact .of_forall fun x => Finset.prod_nonneg fun i _ =>
        mul_nonneg (Real.exp_pos _).le (hf0 _)
  rw [← h1]
  refine (setLIntegral_mono' isClosed_body.measurableSet fun x hx => ?_).trans
    (setLIntegral_le_lintegral _ _)
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hf0 _) ?_
  apply Real.one_le_exp
  have := (sum_abs_le_F x).trans hx
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  linarith

theorem integrable_exp_abs : Integrable fun t : ℝ => Real.exp (1 - |t|) := by
  have h := (integrable_abs (f := fun t => Real.exp (-t)) (integrableOn_exp_neg_Ioi 0)).const_mul
    (Real.exp 1)
  simpa only [sub_eq_add_neg, Real.exp_add] using h

theorem integral_exp_abs : ∫ t : ℝ, Real.exp (1 - |t|) = 2 * Real.exp 1 := by
  simp only [sub_eq_add_neg, Real.exp_add]
  rw [integral_const_mul, integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero]
  ring

theorem volume_body_le : volume (body n) ≤ ENNReal.ofReal ((2 * Real.exp 1) ^ n) := by
  have := lintegral_body_le (n := n) (fun _ => 1) (fun _ => zero_le_one)
    (by simpa using integrable_exp_abs)
  simpa [integral_exp_abs] using this

/-- The uniform distribution on a set. -/
noncomputable def unif (s : Set (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (volume s)⁻¹ • volume.restrict s

instance : IsProbabilityMeasure (unif (body n)) := by
  constructor
  simp [unif, ENNReal.inv_mul_cancel volume_body_ne_zero volume_body_ne_top]

theorem unif_apply_le {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    unif (body n) A ≤ volume (A ∩ body n) := by
  rw [unif, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  exact mul_le_of_le_one_left' (ENNReal.inv_le_one.2 one_le_volume_body)

theorem ae_mem_body : ∀ᵐ x ∂unif (body n), x ∈ body n :=
  Measure.ae_smul_measure (ae_restrict_mem isClosed_body.measurableSet) _

theorem unif_smul_body {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    unif (body n) (r • body n) = ENNReal.ofReal (r ^ n) := by
  have hsub : r • body n ⊆ body n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_body]
    have := F_nonneg x
    exact (F_smul_le h0 h1 x).trans (by nlinarith [mem_body.1 hx])
  rw [unif, Measure.smul_apply, Measure.restrict_apply' isClosed_body.measurableSet,
    inter_eq_left.2 hsub, Measure.addHaar_smul_of_nonneg _ h0]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  rw [mul_left_comm, ENNReal.inv_mul_cancel volume_body_ne_zero volume_body_ne_top, mul_one]

/-- The thin layer has mass at least a constant times its thickness. -/
theorem layer_ge (hn : 1 ≤ n) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    d / 4 ≤ (unif (body n)).real {x | n - d ≤ F x} := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set r := 1 - d / (2 * n) with hr
  have hdn : d / (2 * n) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd0 : 0 ≤ d / (2 * n) := by positivity
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hsub : (r • body n)ᶜ ⊆ {x | n - d ≤ F x} := by
    intro x hx
    rw [mem_compl_iff, mem_smul_set_iff_inv_smul_mem₀ hr0.ne', mem_body, not_le] at hx
    have h := F_smul_ge hr0.le hr1 (r⁻¹ • x)
    rw [smul_inv_smul₀ hr0.ne'] at h
    have h2 : (n : ℝ) - d ≤ r ^ 2 * n := by
      have : d / (2 * n) * n = d / 2 := by field_simp
      nlinarith [sq_nonneg (d / (2 * n))]
    have : r ^ 2 * n ≤ r ^ 2 * F (r⁻¹ • x) := by gcongr
    exact h2.trans (this.trans h)
  have hm : MeasurableSet (r • body n) := (isCompact_body.smul r).isClosed.measurableSet
  refine le_trans ?_ (measureReal_mono hsub)
  rw [probReal_compl_eq_one_sub hm, Measure.real, unif_smul_body hr0.le hr1,
    ENNReal.toReal_ofReal (by positivity)]
  have h2 : r ^ n ≤ Real.exp (-(d / 2)) := by
    calc r ^ n ≤ Real.exp (-(d / (2 * n))) ^ n :=
          pow_le_pow_left₀ hr0.le (by linarith [Real.add_one_le_exp (-(d / (2 * n)))]) _
      _ = _ := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : Real.exp (-(d / 2)) ≤ 1 - d / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp (d / 2))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

/-- The thin layer has mass at most its thickness. -/
theorem layer_le (hn : 1 ≤ n) {d : ℝ} (h0 : 0 ≤ d) :
    (unif (body n)).real {x | n - d ≤ F x} ≤ d := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt d 1 with h1 | h1
  swap
  · exact measureReal_le_one.trans h1.le
  refine le_of_forall_gt_imp_ge_of_dense fun d' hd' => ?_
  rcases le_or_gt d' 1 with h1' | h1'
  swap
  · exact measureReal_le_one.trans h1'.le
  have hpos : 0 < d' := h0.trans_lt hd'
  set r := 1 - d' / n with hr
  have hdn : d' / n ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith [show 0 ≤ d' / n by positivity]
  have hsub : {x | n - d ≤ F x} ⊆ (r • body n)ᶜ := by
    rintro x hx ⟨y, hy, rfl⟩
    have h := F_smul_le hr0 hr1 y
    have h2 : r * F y ≤ r * n := mul_le_mul_of_nonneg_left hy hr0
    have h3 : r * n = n - d' := by rw [hr]; field_simp
    simp only [mem_setOf_eq] at hx
    linarith
  have hm : MeasurableSet (r • body n) := (isCompact_body.smul r).isClosed.measurableSet
  refine (measureReal_mono hsub).trans ?_
  rw [probReal_compl_eq_one_sub hm, Measure.real, unif_smul_body hr0 hr1,
    ENNReal.toReal_ofReal (by positivity)]
  have h := one_add_mul_le_pow (a := -(d' / n)) (by linarith) n
  have h3 : (n : ℝ) * -(d' / n) = -d' := by field_simp
  rw [h3, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  linarith

end RandPoly
