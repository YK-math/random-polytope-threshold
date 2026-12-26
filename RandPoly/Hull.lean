module

public import Mathlib

@[expose] public section

/-! # The probability that a point lies in a random convex hull -/

set_option linter.deprecated false

open MeasureTheory Set
open scoped ENNReal

namespace RandPoly

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem mem_hull_range_iff (v : ι → Fin n → ℝ) (x : Fin n → ℝ) :
    x ∈ convexHull ℝ (range v) ↔ ∃ w ∈ stdSimplex ℝ ι, ∑ i, w i • v i = x := by
  classical
  have h := (Fintype.linearCombination ℝ v).image_convexHull (range (Pi.basisFun ℝ ι))
  have h2 : (Fintype.linearCombination ℝ v) '' range (Pi.basisFun ℝ ι) = range v := by
    rw [← range_comp]
    congr 1
    ext i j
    simp [Fintype.linearCombination_apply, Pi.single_apply, Finset.sum_apply, ite_apply]
  rw [h2] at h
  have h3 : convexHull ℝ (range (Pi.basisFun ℝ ι)) = stdSimplex ℝ ι := by
    rw [← convexHull_basis_eq_stdSimplex]
    congr 2
    ext i j
    simp [Pi.single_apply, eq_comm]
  rw [← h, h3]
  simp [Fintype.linearCombination_apply]

theorem isClosed_hull :
    IsClosed {p : (ι → Fin n → ℝ) × (Fin n → ℝ) | p.2 ∈ convexHull ℝ (range p.1)} := by
  have h : {p : (ι → Fin n → ℝ) × (Fin n → ℝ) | p.2 ∈ convexHull ℝ (range p.1)} =
      Prod.snd '' {q : stdSimplex ℝ ι × ((ι → Fin n → ℝ) × (Fin n → ℝ)) |
        ∑ i, (q.1 : ι → ℝ) i • q.2.1 i = q.2.2} := by
    ext p
    rw [mem_setOf_eq, mem_hull_range_iff]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨(⟨w, hw⟩, p), h, rfl⟩
    · rintro ⟨⟨w, q⟩, h, rfl⟩
      exact ⟨w, w.2, h⟩
  rw [h]
  apply isClosedMap_snd_of_compactSpace
  apply isClosed_eq
  · refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  · exact continuous_snd.comp continuous_snd

theorem measurableSet_hull :
    MeasurableSet {p : (ι → Fin n → ℝ) × (Fin n → ℝ) | p.2 ∈ convexHull ℝ (range p.1)} :=
  isClosed_hull.measurableSet

theorem measurableSet_hull_left (x : Fin n → ℝ) :
    MeasurableSet {ω : ι → Fin n → ℝ | x ∈ convexHull ℝ (range ω)} :=
  measurableSet_hull.preimage (measurable_id.prodMk measurable_const)

/-- The probability that `x` is not in the convex hull of independent points indexed by `ι`. -/
noncomputable def miss (μ : Measure (Fin n → ℝ)) (ι : Type*) [Fintype ι] (x : Fin n → ℝ) : ℝ≥0∞ :=
  Measure.pi (fun _ : ι => μ) {ω | x ∉ convexHull ℝ (range ω)}

variable (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]

theorem miss_le_one (x : Fin n → ℝ) : miss μ ι x ≤ 1 := prob_le_one

theorem miss_sum (x : Fin n → ℝ) : miss μ (ι ⊕ κ) x ≤ miss μ ι x * miss μ κ x := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ κ => (Fin n → ℝ)) (fun _ => μ)
  unfold miss
  rw [← Measure.prod_prod]
  have hm : MeasurableSet ({ω : ι → Fin n → ℝ | x ∉ convexHull ℝ (range ω)} ×ˢ
      {ω : κ → Fin n → ℝ | x ∉ convexHull ℝ (range ω)}) :=
    (measurableSet_hull_left x).compl.prod (measurableSet_hull_left x).compl
  rw [← h.measure_preimage hm.nullMeasurableSet]
  refine measure_mono fun ω hω => ?_
  refine ⟨fun h1 => hω ?_, fun h1 => hω ?_⟩
  · refine convexHull_mono ?_ h1
    rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  · refine convexHull_mono ?_ h1
    rintro _ ⟨i, rfl⟩
    exact ⟨.inr i, rfl⟩

theorem miss_equiv (e : ι ≃ κ) (x : Fin n → ℝ) : miss μ ι x = miss μ κ x := by
  have h := measurePreserving_piCongrLeft (α := fun _ : κ => (Fin n → ℝ)) (fun _ => μ) e
  have hm : MeasurableSet {ω : κ → Fin n → ℝ | x ∉ convexHull ℝ (range ω)} :=
    (measurableSet_hull_left x).compl
  unfold miss
  rw [← h.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  simp only [mem_setOf_eq, mem_preimage]
  have : range ((MeasurableEquiv.piCongrLeft (fun _ : κ => (Fin n → ℝ)) e) ω) = range ω := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨e.symm k, ?_⟩
      have := Equiv.piCongrLeft_apply_apply (P := fun _ : κ => (Fin n → ℝ)) e ω (e.symm k)
      simpa [MeasurableEquiv.coe_piCongrLeft] using this.symm
    · rintro ⟨i, rfl⟩
      exact ⟨e i, Equiv.piCongrLeft_apply_apply (P := fun _ : κ => (Fin n → ℝ)) e ω i⟩
  rw [this]

theorem miss_pow (m Q r : ℕ) (x : Fin n → ℝ) :
    miss μ (Fin (Q * m + r)) x ≤ miss μ (Fin m) x ^ Q := by
  induction Q with
  | zero => simpa using miss_le_one μ x
  | succ Q ih =>
    have e : Fin ((Q + 1) * m + r) ≃ Fin (Q * m + r) ⊕ Fin m :=
      (finCongr (by ring)).trans finSumFinEquiv.symm
    rw [miss_equiv μ e, pow_succ]
    exact (miss_sum μ x).trans (mul_le_mul' ih le_rfl)

/-- Among `n + 1` vectors with suitable signs, the origin is a convex combination. -/
theorem exists_signs (h : Fin (n + 1) → Fin n → ℝ) :
    ∃ ε : Fin (n + 1) → Bool, (0 : Fin n → ℝ) ∈
      convexHull ℝ (range fun i => if ε i then h i else -h i) := by
  have hdep : ¬LinearIndependent ℝ h := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hpos : 0 < ∑ i, |g i| :=
    Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨i0, Finset.mem_univ _, abs_pos.2 hi0⟩
  refine ⟨fun i => decide (0 ≤ g i), ?_⟩
  rw [mem_hull_range_iff]
  refine ⟨fun i => |g i| / ∑ j, |g j|, ⟨fun i => by positivity, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · have : ∀ i, (|g i| / ∑ j, |g j|) • (if decide (0 ≤ g i) = true then h i else -h i) =
        (∑ j, |g j|)⁻¹ • (g i • h i) := by
      intro i
      by_cases hi : 0 ≤ g i
      · simp [hi, abs_of_nonneg, smul_smul, div_eq_inv_mul]
      · simp [hi, abs_of_neg (not_le.1 hi), smul_smul, div_eq_inv_mul]
    simp only [this, ← Finset.smul_sum, hg, smul_zero]

open Classical in
/-- Reflection in the point `x`, applied only to the points of `S`. -/
noncomputable def flip (x : Fin n → ℝ) (S : Set (Fin n → ℝ)) (b : Bool) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  if b = false ∧ y ∈ S then 2 • x - y else y

/-- The hypotheses on the symmetric part `S` of the distribution. -/
structure SymPart (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (S : Set (Fin n → ℝ)) : Prop where
  meas : MeasurableSet S
  symm : ∀ y ∈ S, 2 • x - y ∈ S
  mp : ∀ b, MeasurePreserving (flip x S b) μ μ

omit [IsProbabilityMeasure μ] in
theorem symPart_unif {K S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hS : MeasurableSet S) (hSK : S ⊆ K) (hsymm : ∀ y ∈ S, 2 • x - y ∈ S) (c : ℝ≥0∞) :
    SymPart (c • volume.restrict K) x S := by
  refine ⟨hS, hsymm, fun b => ?_⟩
  have hmeas : Measurable (flip x S b) := by
    unfold flip
    refine Measurable.ite ?_ (by fun_prop) measurable_id
    by_cases hb : b = false <;> simp [hb, hS]
  refine MeasurePreserving.smul_measure ⟨hmeas, ?_⟩ c
  cases b with
  | true =>
    have : flip x S true = id := by ext y; simp [flip]
    rw [this, Measure.map_id]
  | false =>
    ext A hA
    rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA), Measure.restrict_apply hA,
      ← measure_inter_add_sdiff (_ ∩ K) hS, ← measure_inter_add_sdiff (A ∩ K) hS]
    congr 1
    · have h1 : flip x S false ⁻¹' A ∩ K ∩ S = (fun y => 2 • x - y) ⁻¹' (A ∩ S) := by
        ext y
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          simp only [flip, h3, and_self, if_true] at h1
          exact ⟨h1, hsymm y h3⟩
        · rintro ⟨h1, h2⟩
          have h3 : y ∈ S := by simpa using hsymm _ h2
          exact ⟨⟨by simpa [flip, h3] using h1, hSK h3⟩, h3⟩
      have h2 : A ∩ K ∩ S = A ∩ S := by
        rw [inter_assoc, inter_eq_right.2 hSK]
      rw [h1, h2]
      exact (Measure.measurePreserving_sub_left volume (2 • x)).measure_preimage
        (hA.inter hS).nullMeasurableSet
    · congr 1
      ext y
      simp only [mem_sdiff, mem_inter_iff, mem_preimage]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨?_, h2⟩, h3⟩ <;> simpa [flip, h3] using h1

variable {μ}

theorem hit_le {x : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : SymPart μ x S) (c : ι → Fin (n + 1)) :
    Measure.pi (fun _ : ι => μ) {ω | ∀ j, ∃ i, c i = j ∧ ω i ∈ S} ≤
      2 ^ (n + 1) * Measure.pi (fun _ : ι => μ) {ω | x ∈ convexHull ℝ (range ω)} := by
  classical
  set Φ : (Fin (n + 1) → Bool) → (ι → Fin n → ℝ) → (ι → Fin n → ℝ) :=
    fun ε ω i => flip x S (ε (c i)) (ω i) with hΦ
  have hmp : ∀ ε, MeasurePreserving (Φ ε) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) :=
    fun ε => measurePreserving_pi _ _ fun i => hS.mp (ε (c i))
  have hsub : {ω : ι → Fin n → ℝ | ∀ j, ∃ i, c i = j ∧ ω i ∈ S} ⊆
      ⋃ ε, Φ ε ⁻¹' {ω | x ∈ convexHull ℝ (range ω)} := by
    intro ω hω
    choose f hf hfS using hω
    obtain ⟨ε, hε⟩ := exists_signs fun j => ω (f j) - x
    refine mem_iUnion.2 ⟨ε, ?_⟩
    rw [mem_preimage, mem_setOf_eq]
    rw [mem_hull_range_iff] at hε
    obtain ⟨w, hw, h0⟩ := hε
    have hx : x ∈ convexHull ℝ (range fun j => Φ ε ω (f j)) := by
      rw [mem_hull_range_iff]
      refine ⟨w, hw, ?_⟩
      have : ∀ j, Φ ε ω (f j) = x + (if ε j then ω (f j) - x else -(ω (f j) - x)) := by
        intro j
        simp only [hΦ, hf, flip, hfS, and_true]
        cases ε j
        · simp only [if_true, Bool.false_eq_true, if_false]
          rw [two_smul]; abel
        · simp
      simp only [this, smul_add, Finset.sum_add_distrib, h0, ← Finset.sum_smul, hw.2, one_smul,
        add_zero]
    refine convexHull_mono ?_ hx
    rintro _ ⟨j, rfl⟩
    exact ⟨f j, rfl⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simp only [(hmp _).measure_preimage (measurableSet_hull_left x).nullMeasurableSet]
  simp

theorem nohit_le {S : Set (Fin n → ℝ)} (l : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) × Fin l => μ) {ω | ∀ j, ∃ i, i.1 = j ∧ ω i ∈ S}ᶜ ≤
      (n + 1) * μ Sᶜ ^ l := by
  classical
  have hsub : ({ω : Fin (n + 1) × Fin l → Fin n → ℝ | ∀ j, ∃ i, i.1 = j ∧ ω i ∈ S}ᶜ) ⊆
      ⋃ j : Fin (n + 1), Set.pi univ fun i : Fin (n + 1) × Fin l => if i.1 = j then Sᶜ else univ := by
    intro ω hω
    simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_exists, not_and] at hω
    obtain ⟨j, hj⟩ := hω
    refine mem_iUnion.2 ⟨j, fun i _ => ?_⟩
    by_cases h : i.1 = j
    · simpa [h] using hj i h
    · simp [h]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have : ∀ j : Fin (n + 1), Measure.pi (fun _ : Fin (n + 1) × Fin l => μ)
      (Set.pi univ fun i : Fin (n + 1) × Fin l => if i.1 = j then Sᶜ else univ) = μ Sᶜ ^ l := by
    intro j
    rw [Measure.pi_pi, Fintype.prod_prod_type, Finset.prod_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp [this]

theorem miss_block {x : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : SymPart μ x S) (l : ℕ)
    (hl : (n + 1) * μ.real Sᶜ ^ l ≤ 1 / 2) :
    (miss μ (Fin ((n + 1) * l)) x).toReal ≤ 1 - (1 / 2) ^ (n + 2) := by
  rw [miss_equiv μ (finProdFinEquiv.symm : Fin ((n + 1) * l) ≃ Fin (n + 1) × Fin l)]
  set P := Measure.pi (fun _ : Fin (n + 1) × Fin l => μ)
  have h1 := ENNReal.toReal_mono (by finiteness) (hit_le hS (Prod.fst : Fin (n + 1) × Fin l → _))
  have h2 := ENNReal.toReal_mono (by finiteness) (nohit_le (μ := μ) (S := S) l)
  have hmH : MeasurableSet {ω : Fin (n + 1) × Fin l → Fin n → ℝ | ∀ j, ∃ i, i.1 = j ∧ ω i ∈ S} := by
    have : {ω : Fin (n + 1) × Fin l → Fin n → ℝ | ∀ j, ∃ i, i.1 = j ∧ ω i ∈ S} =
        ⋂ j, ⋃ i, ⋃ (_ : i.1 = j), (fun ω => ω i) ⁻¹' S := by ext; simp
    rw [this]
    exact .iInter fun j => .iUnion fun i => .iUnion fun _ => measurable_pi_apply i hS.meas
  have h3 : P.real {ω | ∀ j, ∃ i, i.1 = j ∧ ω i ∈ S}ᶜ = 1 - P.real _ := probReal_compl_eq_one_sub hmH
  have h4 : P.real {ω | x ∉ convexHull ℝ (range ω)} = 1 - P.real {ω | x ∈ convexHull ℝ (range ω)} :=
    probReal_compl_eq_one_sub (measurableSet_hull_left x)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow] at h1 h2
  change P.real _ ≤ _
  rw [h4]
  change P.real _ ≤ _ * P.real _ at h1
  change P.real _ ≤ _ * μ.real _ ^ l at h2
  rw [h3] at h2
  have e1 : ((n : ℝ≥0∞) + 1).toReal = n + 1 := by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; simp
  rw [e1] at h2
  simp only [ENNReal.toReal_ofNat] at h1
  have h5 : (1 : ℝ) / 2 ≤ 2 ^ (n + 1) * P.real {ω | x ∈ convexHull ℝ (range ω)} := by linarith
  have h6 : ((1 : ℝ) / 2) ^ (n + 2) * 2 ^ (n + 1) = 1 / 2 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  have h7 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  nlinarith

/-- Exponential bound for the probability that a point is not in the convex hull. -/
theorem miss_le_exp {x : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : SymPart μ x S) (N : ℕ) :
    (miss μ (Fin N) x).toReal ≤
      Real.exp 1 * Real.exp (-(N * μ.real S / (2 ^ (n + 2) * (n + 2) ^ 2))) := by
  set p := μ.real S with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hle1 : (miss μ (Fin N) x).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by finiteness) (miss_le_one (ι := Fin N) μ x)
  rcases hp0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; linarith [Real.add_one_le_exp 1]
  set l := ⌈(n + 1) / p⌉₊ with hl
  have hl1 : (n + 1) / p ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) < (n + 1) / p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hSc : μ.real Sᶜ = 1 - p := probReal_compl_eq_one_sub hS.meas
  have hblock := miss_block hS l (by
    rw [hSc]
    have h1 : (1 - p) ^ l ≤ Real.exp (-(n + 1)) := by
      calc (1 - p) ^ l ≤ Real.exp (-p) ^ l :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
        _ = Real.exp (-(l * p)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have := (div_le_iff₀ hpos).1 hl1
          linarith
    have h2 : (2 : ℝ) * (n + 1) ≤ Real.exp (n + 1) := by
      have h3 := Real.add_one_le_exp (n : ℝ)
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      rw [Real.exp_add]
      nlinarith [Real.exp_pos (n : ℝ)]
    calc ((n : ℝ) + 1) * (1 - p) ^ l ≤ (n + 1) * Real.exp (-(n + 1)) := by gcongr
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith)
  set m := (n + 1) * l with hm
  have hlpos : 0 < l := Nat.ceil_pos.2 (by positivity)
  have hmpos : 0 < m := by positivity
  have hdiv : N = N / m * m + N % m := by rw [mul_comm]; exact (Nat.div_add_mod N m).symm
  have h1 : (miss μ (Fin N) x).toReal ≤ (1 - (1 / 2) ^ (n + 2)) ^ (N / m) := by
    have h := miss_pow μ m (N / m) (N % m) x
    rw [← hdiv] at h
    have h' := ENNReal.toReal_mono (by
      have := miss_le_one (ι := Fin m) μ x
      finiteness [ne_top_of_le_ne_top ENNReal.one_ne_top this]) h
    rw [ENNReal.toReal_pow] at h'
    exact h'.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hblock _)
  set q : ℝ := (1 / 2) ^ (n + 2) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 - q) ^ (N / m) ≤ Real.exp (-(q * (N / m : ℕ))) := by
    calc (1 - q) ^ (N / m) ≤ Real.exp (-q) ^ (N / m) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  refine h1.trans (h2.trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h3 : (N : ℝ) / m < (N / m : ℕ) + 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) / m)
    rwa [Nat.floor_div_eq_div] at this
  have hmp : (m : ℝ) * p ≤ (n + 2) ^ 2 := by
    have : (l : ℝ) * p ≤ n + 2 := by
      have := mul_le_mul_of_nonneg_right hl2.le hp0
      rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    rw [hm]; push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlp : 0 ≤ (l : ℝ) * p := by positivity
    nlinarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hmpos
  have h4 : N * p / (2 ^ (n + 2) * (n + 2) ^ 2) ≤ q * (N / m) := by
    have e : q * (N / m) = N / (2 ^ (n + 2) * m) := by
      rw [hq, one_div, inv_pow]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ N * 2 ^ (n + 2) := by positivity
    nlinarith
  nlinarith

end RandPoly
