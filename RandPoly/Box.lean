module

public import RandPoly.Cap

@[expose] public section

/-! # A symmetric set around an interior point, and the upper bound for the missing volume -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal

namespace RandPoly

variable {n : ℕ}

/-- The truncated product of coordinates. -/
noncomputable def pr (x : Fin n → ℝ) : ℝ := ∏ i, min 1 |x i|

/-- The truncated slack. -/
noncomputable def sl (x : Fin n → ℝ) : ℝ := min 1 (n - F x)

theorem pr_nonneg (x : Fin n → ℝ) : 0 ≤ pr x :=
  Finset.prod_nonneg fun i _ => le_min zero_le_one (abs_nonneg _)

theorem pr_le_one (x : Fin n → ℝ) : pr x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => le_min zero_le_one (abs_nonneg _)) fun i _ => min_le_left _ _

theorem sl_le_one (x : Fin n → ℝ) : sl x ≤ 1 := min_le_left _ _

theorem sl_nonneg {x : Fin n → ℝ} (hx : x ∈ body n) : 0 ≤ sl x :=
  le_min zero_le_one (sub_nonneg.2 hx)

/-- The symmetric box cut by a slab. -/
def box (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {h | (∀ i, |h i| ≤ √(sl x) / 2 * min 1 |x i|) ∧ |∑ i, grad x i * h i| ≤ sl x / 2}

theorem isClosed_box (x : Fin n → ℝ) : IsClosed (box x) := by
  have : box x = (⋂ i, {h | |h i| ≤ √(sl x) / 2 * min 1 |x i|}) ∩
      {h | |∑ i, grad x i * h i| ≤ sl x / 2} := by ext; simp [box]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem add_mem_body (hn : 1 ≤ n) {x h : Fin n → ℝ} (hx : x ∈ body n) (hh : h ∈ box x) :
    x + h ∈ body n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 := sl_nonneg hx
  have hu1 := sl_le_one x
  have hs1 : √(sl x) ≤ 1 := Real.sqrt_le_one.2 hu1
  have hs0 := Real.sqrt_nonneg (sl x)
  have h1 : ∀ i, |h i| ≤ |x i| := fun i => (hh.1 i).trans (by
    have h2 := min_le_right 1 |x i|
    have h3 : 0 ≤ min 1 |x i| := le_min zero_le_one (abs_nonneg _)
    nlinarith)
  have h2 : ∀ i, h i ^ 2 ≤ sl x / 4 := fun i => by
    have h3 : |h i| ≤ √(sl x) / 2 := (hh.1 i).trans
      (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    have h4 := Real.sq_sqrt hu0
    rw [← sq_abs]
    nlinarith [abs_nonneg (h i)]
  have h3 : (∑ i, h i ^ 2) / n ≤ sl x / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  rw [mem_body, F_add_eq_of_le h1]
  have h4 := (abs_le.1 hh.2).2
  have h5 : sl x ≤ n - F x := min_le_right _ _
  linarith

theorem sum_abs_grad_le (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ body n) :
    ∑ i, |grad x i| ≤ n + 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [abs_grad, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have h1 := (sum_abs_le_F x).trans hx
  have h2 : 2 * ∑ i, |x i| / (n : ℝ) ≤ 2 := by
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  have h3 : 2 * (∑ i, |x i|) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

theorem volume_box_ge (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ body n) (hu : 0 < sl x) :
    (√(sl x) / 2) ^ n * pr x * √(sl x) ≤ (n + 3) * volume.real (box x) := by
  set u := sl x with hudef
  set a : Fin n → ℝ := fun i => √u / 2 * min 1 |x i| with ha
  have hs0 : 0 < √u := Real.sqrt_pos.2 hu
  have hs1 : √u ≤ 1 := Real.sqrt_le_one.2 (sl_le_one x)
  have hss : √u * √u = u := Real.mul_self_sqrt hu.le
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
  have ha1 : ∀ i, a i ≤ √u / 2 := fun i =>
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  set Q : Set (Fin n → ℝ) := Set.pi univ fun i => Icc (-(a i / 2)) (a i / 2) with hQ
  have hQv : volume Q = ENNReal.ofReal (∏ i, a i) := by
    rw [hQ, volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun i _ => ha0 i]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.volume_Icc]; congr 1; ring
  have hQm : ∀ h ∈ Q, ∀ i, |h i| ≤ a i / 2 := fun h hh i => abs_le.2 (hh i trivial)
  set W := √u * (n + 2) / 4 with hW
  have hQg : ∀ h ∈ Q, |∑ i, grad x i * h i| ≤ W := by
    intro h hh
    calc |∑ i, grad x i * h i| ≤ ∑ i, |grad x i * h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |grad x i| * (√u / 4) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have := hQm h hh i
          have := ha1 i
          gcongr
          linarith
      _ = (∑ i, |grad x i|) * (√u / 4) := by rw [Finset.sum_mul]
      _ ≤ (n + 2) * (√u / 4) := by gcongr; exact sum_abs_grad_le hn hx
      _ = W := by rw [hW]; ring
  set w := u / 2 with hw
  have hw0 : 0 < w := by positivity
  set J := ⌊2 * W / w⌋₊ + 1 with hJ
  set T : Fin J → Set (Fin n → ℝ) := fun j =>
    {h | h ∈ Q ∧ (j : ℝ) * w ≤ ∑ i, grad x i * h i + W ∧
      ∑ i, grad x i * h i + W ≤ (j + 1) * w} with hT
  have hcov : Q ⊆ ⋃ j, T j := by
    intro h hh
    have h1 := abs_le.1 (hQg h hh)
    set z := (∑ i, grad x i * h i + W) / w with hz
    have hz0 : 0 ≤ z := div_nonneg (by linarith) hw0.le
    have hzJ : ⌊z⌋₊ < J := by
      rw [hJ, Nat.lt_succ_iff]
      apply Nat.floor_mono
      rw [hz]
      gcongr
      linarith
    refine mem_iUnion.2 ⟨⟨⌊z⌋₊, hzJ⟩, hh, ?_, ?_⟩
    · have := Nat.floor_le hz0
      rwa [hz, le_div_iff₀ hw0] at this
    · have := (Nat.lt_floor_add_one z).le
      rwa [hz, div_le_iff₀ hw0] at this
  have hTle : ∀ j, volume (T j) ≤ volume (box x) := by
    intro j
    rcases (T j).eq_empty_or_nonempty with h0 | ⟨h0, hh0⟩
    · simp [h0]
    · rw [← measure_preimage_add_right volume (-h0) (box x)]
      refine measure_mono fun h hh => ?_
      rw [mem_preimage, ← sub_eq_add_neg]
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hQm h hh.1 i
        have h2 := hQm h0 hh0.1 i
        rw [Pi.sub_apply]
        have h3 := abs_sub (h i) (h0 i)
        change |h i - h0 i| ≤ a i
        linarith
      · have : ∑ i, grad x i * (h - h0) i = ∑ i, grad x i * h i - ∑ i, grad x i * h0 i := by
          rw [← Finset.sum_sub_distrib]; simp [mul_sub]
        rw [this, abs_le]
        obtain ⟨_, h1, h2⟩ := hh
        obtain ⟨_, h3, h4⟩ := hh0
        constructor <;> linarith
  have hbox_fin : volume (box x) ≠ ⊤ := by
    have : box x ⊆ Set.pi univ fun i => Icc (-(a i)) (a i) := fun h hh i _ => abs_le.1 (hh.1 i)
    refine ne_top_of_le_ne_top ?_ (measure_mono this)
    exact (isCompact_univ_pi fun i => isCompact_Icc).measure_lt_top.ne
  have h1 : volume Q ≤ J * volume (box x) := by
    refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => hTle j).trans ?_
    simp
  rw [hQv] at h1
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => ha0 i), ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at h2
  change _ ≤ _ * volume.real (box x) at h2
  have h3 : ∏ i, a i = (√u / 2) ^ n * pr x := by
    rw [ha, Finset.prod_mul_distrib, pr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h3] at h2
  have h4 : (J : ℝ) * √u ≤ n + 3 := by
    have h5 : (⌊2 * W / w⌋₊ : ℝ) ≤ 2 * W / w := Nat.floor_le (by positivity)
    have h6 : 2 * W / w * √u = n + 2 := by
      have : 2 * W / w * √u = (√u * √u) * (n + 2) / u := by rw [hW, hw]; ring
      rw [this, hss, mul_div_cancel_left₀ _ hu.ne']
    rw [hJ]; push_cast
    nlinarith
  have hv0 : 0 ≤ volume.real (box x) := measureReal_nonneg
  calc (√u / 2) ^ n * pr x * √u ≤ J * volume.real (box x) * √u := by gcongr
    _ = (J * √u) * volume.real (box x) := by ring
    _ ≤ _ := by gcongr

/-- The symmetric set around `x`. -/
def sset (x : Fin n → ℝ) : Set (Fin n → ℝ) := {y | y - x ∈ box x}

theorem symPart_sset (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ body n) :
    SymPart (unif (body n)) x (sset x) := by
  refine symPart_unif ?_ ?_ ?_ _
  · exact ((isClosed_box x).preimage (by fun_prop : Continuous fun y => y - x)).measurableSet
  · intro y hy
    simpa using add_mem_body hn hx hy
  · intro y hy
    have : 2 • x - y - x = -(y - x) := by rw [two_smul]; abel
    rw [sset, mem_setOf_eq, this]
    refine ⟨fun i => by simpa [abs_sub_comm] using hy.1 i, ?_⟩
    have h2 : ∑ i, grad x i * (-(y - x)) i = -∑ i, grad x i * (y - x) i := by
      rw [← Finset.sum_neg_distrib]; simp only [Pi.neg_apply, mul_neg]
    rw [h2, abs_neg]; exact hy.2

theorem unif_sset_ge (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ body n) (hu : 0 < sl x) :
    pr x * sl x ^ (((n : ℝ) + 1) / 2) ≤ 48 ^ n * (unif (body n)).real (sset x) := by
  have h1 := volume_box_ge hn hx hu
  have hsub : sset x ⊆ body n := fun y hy => by simpa using add_mem_body hn hx hy
  have h2 : (unif (body n)).real (sset x) = (volume.real (body n))⁻¹ * volume.real (box x) := by
    have hm : MeasurableSet (sset x) := (symPart_sset hn hx).meas
    rw [Measure.real, unif, Measure.smul_apply, Measure.restrict_apply hm, inter_eq_left.2 hsub,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    congr 2
    have : sset x = (fun y => y + -x) ⁻¹' box x := by ext; simp [sset, sub_eq_add_neg]
    rw [this, measure_preimage_add_right]
  have hV : volume.real (body n) ≤ 6 ^ n := by
    have := ENNReal.toReal_mono (by finiteness) (volume_body_le (n := n))
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    refine this.trans (pow_le_pow_left₀ (by positivity) ?_ n)
    linarith [Real.exp_one_lt_three]
  have hV0 : 0 < volume.real (body n) :=
    ENNReal.toReal_pos volume_body_ne_zero volume_body_ne_top
  have hn3 : (n : ℝ) + 3 ≤ 4 ^ n := by
    have := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) n
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num at this
    linarith
  have hk : sl x ^ (((n : ℝ) + 1) / 2) = √(sl x) ^ n * √(sl x) := by
    rw [← pow_succ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1; push_cast; ring
  have hb0 : 0 ≤ volume.real (box x) := measureReal_nonneg
  rw [hk, h2]
  have h3 : pr x * (√(sl x) ^ n * √(sl x)) = 2 ^ n * ((√(sl x) / 2) ^ n * pr x * √(sl x)) := by
    rw [div_pow]; field_simp
  rw [h3]
  calc 2 ^ n * ((√(sl x) / 2) ^ n * pr x * √(sl x))
      ≤ 2 ^ n * (4 ^ n * volume.real (box x)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hn3 hb0)) (by positivity)
    _ ≤ 2 ^ n * (4 ^ n * ((6 ^ n * (volume.real (body n))⁻¹) * volume.real (box x))) := by
        gcongr
        refine le_mul_of_one_le_left hb0 ?_
        rw [← div_eq_mul_inv, one_le_div hV0]; exact hV
    _ = (2 * 4 * 6) ^ n * ((volume.real (body n))⁻¹ * volume.real (box x)) := by
        rw [mul_pow, mul_pow]; ring
    _ = _ := by norm_num

theorem miss_body_le (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ body n) (N : ℕ) :
    (miss (unif (body n)) (Fin N) x).toReal ≤
      3 * Real.exp (-(N / 3456 ^ n * (pr x * sl x ^ (((n : ℝ) + 1) / 2)))) := by
  have hle1 : (miss (unif (body n)) (Fin N) x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by finiteness) (miss_le_one (ι := Fin N) (unif (body n)) x)
  rcases (sl_nonneg hx).eq_or_lt with h0 | hu
  · rw [← h0, Real.zero_rpow (by positivity)]; simp; linarith
  have h1 := miss_le_exp (symPart_sset hn hx) N
  refine h1.trans ?_
  have h2 := unif_sset_ge hn hx hu
  set p := (unif (body n)).real (sset x)
  gcongr
  · exact Real.exp_one_lt_three.le
  · have hp0 : 0 ≤ p := measureReal_nonneg
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (2 : ℝ) ^ (n + 2) ≤ 8 ^ n := by
      have h4 : (2 : ℝ) ^ 2 ≤ 4 ^ n := by
        calc (2 : ℝ) ^ 2 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
      calc (2 : ℝ) ^ (n + 2) = 2 ^ n * 2 ^ 2 := pow_add _ _ _
        _ ≤ 2 ^ n * 4 ^ n := by gcongr
        _ = 8 ^ n := by rw [← mul_pow]; norm_num
    have h5 : ((n : ℝ) + 2) ^ 2 ≤ 9 ^ n := by
      have h6 : (n : ℝ) + 2 ≤ 3 ^ n := by
        have := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) n
        norm_num at this
        linarith
      calc ((n : ℝ) + 2) ^ 2 ≤ (3 ^ n) ^ 2 := by gcongr
        _ = 9 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc (N : ℝ) / 3456 ^ n * (pr x * sl x ^ (((n : ℝ) + 1) / 2)) * (2 ^ (n + 2) * (n + 2) ^ 2)
        ≤ (N : ℝ) / 3456 ^ n * (48 ^ n * p) * (8 ^ n * 9 ^ n) := by gcongr
      _ = N * p * ((48 * 8 * 9) ^ n / 3456 ^ n) := by rw [mul_pow, mul_pow]; ring
      _ = N * p := by
        norm_num

end RandPoly
