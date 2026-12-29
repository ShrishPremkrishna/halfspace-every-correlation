import Band.Fifteen.Far4
import Wide.Mean

/-! # The third absolute moment of a sign sum: `2κ - E|U|³ ≤ κ (B/2 + ∑ v_i⁶)` for `|v_i| ≤ .416` -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide Every.Analytic MeasureTheory OP Filter Topology
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

/-! ## The formula for the cube -/

theorem lim_zero {g : ℝ → ℝ} {C : ℝ} {k : ℕ} (hk : k ≠ 0) (h : ∀ t, 0 < t → |g t| ≤ C * t ^ (k + 1)) : ContinuousWithinAt (fun t => g t / t ^ k) (Set.Ici 0) 0 := by
  have e : (fun t => g t / t ^ k) 0 = 0 := by simp [hk]
  unfold ContinuousWithinAt
  rw [e]
  refine squeeze_zero_norm' (a := fun t => |C| * t) ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun t ht => ?_
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with h0 | h0
    · simp [← h0, hk]
    · rw [norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 k), div_le_iff₀ (pow_pos h0 k)]
      refine (h t h0).trans ?_
      rw [show |C| * t * t ^ k = |C| * t ^ (k + 1) by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  · have : Tendsto (fun t : ℝ => |C| * t) (𝓝 0) (𝓝 (|C| * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds

theorem lim_top {g : ℝ → ℝ} {C : ℝ} {k : ℕ} (h : ∀ t, 0 < t → |g t| ≤ C * t ^ k) : Tendsto (fun t => g t / t ^ (k + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => C / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_eq_abs, abs_div, abs_of_pos (pow_pos ht _), div_le_div_iff₀ (pow_pos ht _) ht]
  calc _ ≤ C * t ^ k * t := mul_le_mul_of_nonneg_right (h t ht) ht.le
    _ = _ := by ring

theorem four_int {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (h1 : ∀ t, |g t| ≤ C * t ^ 4) (h2 : ∀ t, |g t| ≤ C * t ^ 2) : IntegrableOn (fun t => g t / t ^ 4) (Set.Ioi 0) := by
  have hm : ∀ s : Set ℝ, AEStronglyMeasurable (fun t => g t / t ^ 4) (volume.restrict s) := fun s => (hg.measurable.div (by fun_prop)).aestronglyMeasurable
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (h1 1); simpa using this
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine Integrable.mono' (g := fun _ => C) (integrable_const _) (hm _) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
    have : 0 < t ^ 4 := pow_pos ht.1 4
    rw [norm_eq_abs, abs_div, abs_of_pos this, div_le_iff₀ this]; exact h1 t
  · refine Integrable.mono' ((inv_int one_pos le_rfl).const_mul C) (hm _) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have t0 : 0 < t := lt_trans one_pos ht
    rw [norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 4), div_le_iff₀ (by positivity)]
    refine (h2 t).trans_eq ?_
    field_simp

theorem cos_q (x : ℝ) : 0 ≤ cos x - 1 + x ^ 2 / 2 ∧ cos x - 1 + x ^ 2 / 2 ≤ x ^ 4 / 24 := by
  constructor <;> linarith [one_sub_sq_div_two_le_cos (x := x), cos_up4 x]

theorem cube_int (u : ℝ) : IntegrableOn (fun t => (cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ 4) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), (cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2) / t ^ 4 = π / 12 * |u| ^ 3 := by
  set g : ℝ → ℝ := fun t => cos (t * u) - 1 + t ^ 2 * u ^ 2 / 2 with hg
  set q : ℝ → ℝ := fun t => u * (t * u - sin (t * u)) / 6 with hq
  have g0 : ∀ t, 0 ≤ g t ∧ g t ≤ t ^ 4 * u ^ 4 / 24 := fun t => by
    have := cos_q (t * u); rw [mul_pow, mul_pow] at this; exact this
  have ga : ∀ t, |g t| = g t := fun t => abs_of_nonneg (g0 t).1
  have g2 : ∀ t, g t ≤ t ^ 2 * u ^ 2 / 2 := fun t => by simp only [hg]; linarith [cos_le_one (t * u)]
  have b1 : ∀ t, |g t| ≤ (u ^ 4 + u ^ 2) * t ^ 4 := fun t => by
    rw [ga]; nlinarith [(g0 t).2, mul_nonneg (sq_nonneg u) (pow_nonneg (sq_nonneg t) 2), mul_nonneg (pow_nonneg (sq_nonneg u) 2) (pow_nonneg (sq_nonneg t) 2)]
  have b2 : ∀ t, |g t| ≤ (u ^ 4 + u ^ 2) * t ^ 2 := fun t => by
    rw [ga]; nlinarith [g2 t, mul_nonneg (sq_nonneg u) (sq_nonneg t), mul_nonneg (pow_nonneg (sq_nonneg u) 2) (sq_nonneg t)]
  have qa : ∀ t, |q t| = |u| * |sin (t * u) - t * u| / 6 := fun t => by
    simp only [hq]; rw [abs_div, abs_mul, abs_sub_comm (t * u)]; norm_num
  have q1 : ∀ t, 0 < t → |q t| ≤ u ^ 4 * t ^ (2 + 1) := fun t ht => by
    rw [qa]
    have h := mul_le_mul_of_nonneg_left (abs_sin_sub_le (t * u)) (abs_nonneg u)
    have e : |u| * (|t * u| ^ 3 / 6) = u ^ 4 * t ^ 3 / 6 := by rw [abs_mul, abs_of_pos ht, mul_pow, ← Even.pow_abs (by decide : Even 4) u]; ring
    rw [e] at h
    have : 0 ≤ u ^ 4 * t ^ 3 := by positivity
    norm_num; linarith
  have q2 : ∀ t, 0 < t → |q t| ≤ u ^ 2 * t ^ 1 := fun t ht => by
    rw [qa]
    have h1 : |sin (t * u) - t * u| ≤ 2 * (t * |u|) := by
      refine (abs_sub _ _).trans ?_
      have := abs_sin_le_abs (x := t * u)
      rw [abs_mul, abs_of_pos ht] at *; linarith
    have h := mul_le_mul_of_nonneg_left h1 (abs_nonneg u)
    have e : |u| * (2 * (t * |u|)) = 2 * (u ^ 2 * t) := by rw [← sq_abs u]; ring
    rw [e] at h
    have : 0 ≤ u ^ 2 * t := by positivity
    rw [pow_one]; linarith
  have hi := four_int (by fun_prop : Continuous g) b1 b2
  refine ⟨hi, ?_⟩
  have hi2 := (one_sub_cos_integrable u).const_mul (u ^ 2 / 6)
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => -(g t / t ^ 3) / 3 - q t / t ^ 2) (g t / t ^ 4 - u ^ 2 / 6 * ((1 - cos (t * u)) / t ^ 2)) t := fun t ht => by
    have t0 : t ≠ 0 := (show 0 < t from ht).ne'
    have h0 : HasDerivAt (fun t : ℝ => t * u) u t := by simpa using (hasDerivAt_id t).mul_const u
    have d1 : HasDerivAt g (-sin (t * u) * u + 2 * t * u ^ 2 / 2) t := by
      refine ((h0.cos.sub_const 1).add ((((hasDerivAt_pow 2 t).mul_const (u ^ 2)).div_const 2))).congr_deriv ?_
      push_cast; ring
    have d2 : HasDerivAt q (u * (u - cos (t * u) * u) / 6) t := ((h0.sub h0.sin).const_mul u).div_const 6
    refine ((((d1.div (hasDerivAt_pow 3 t) (pow_ne_zero 3 t0)).neg).div_const 3).sub (d2.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 t0))).congr_deriv ?_
    simp only [hq]; field_simp; push_cast; ring
  have c0 : ContinuousWithinAt (fun t => -(g t / t ^ 3) / 3 - q t / t ^ 2) (Set.Ici 0) 0 :=
    ((lim_zero (k := 3) (by norm_num) fun t _ => b1 t).neg.div_const 3).sub (lim_zero (k := 2) (by norm_num) q1)
  have c1 : Tendsto (fun t => -(g t / t ^ 3) / 3 - q t / t ^ 2) atTop (𝓝 0) := by
    have := ((lim_top (k := 2) fun t _ => b2 t).neg.div_const 3).sub (lim_top (k := 1) q2)
    simpa using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto c0 hd (hi.sub hi2) c1
  rw [integral_sub hi hi2, integral_const_mul] at h
  have h2 := abs_eq_int u
  have e : ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * u)) / t ^ 2 = π / 2 * |u| := by
    have h3 := congrArg (π / 2 * ·) h2
    rw [h3, ← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul]
  rw [e] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, neg_zero, zero_div, sub_zero] at h
  rw [show |u| ^ 3 = u ^ 2 * |u| by rw [← sq_abs]; ring]; linarith

theorem gauss_cube : IntegrableOn (fun t : ℝ => (exp (-t ^ 2 / 2) - 1 + t ^ 2 / 2) / t ^ 4) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), (exp (-t ^ 2 / 2) - 1 + t ^ 2 / 2) / t ^ 4 = √(π / 2) / 3 := by
  set g : ℝ → ℝ := fun t => exp (-t ^ 2 / 2) - 1 + t ^ 2 / 2 with hg
  have g0 : ∀ t, 0 ≤ g t := fun t => by have := add_one_le_exp (-t ^ 2 / 2); simp only [hg]; linarith
  have g2 : ∀ t, g t ≤ t ^ 2 / 2 := fun t => by
    have : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    simp only [hg]; linarith
  have g1 : ∀ t, g t ≤ t ^ 4 / 8 := fun t => by
    obtain ⟨w, hw⟩ : ∃ w, w = t ^ 2 / 2 := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; positivity
    have h := quadratic_le_exp_of_nonneg w0
    have : exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have p : 0 ≤ 1 - w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
      nlinarith [mul_le_mul_of_nonneg_left h p, pow_nonneg w0 4]
    simp only [hg]; rw [show -t ^ 2 / 2 = -w by rw [hw]; ring]
    nlinarith
  have b1 : ∀ t, |g t| ≤ 1 * t ^ 4 := fun t => by rw [abs_of_nonneg (g0 t)]; nlinarith [g1 t, pow_nonneg (sq_nonneg t) 2]
  have b2 : ∀ t, |g t| ≤ 1 * t ^ 2 := fun t => by rw [abs_of_nonneg (g0 t)]; nlinarith [g2 t, sq_nonneg t]
  have hi := four_int (by fun_prop : Continuous g) b1 b2
  refine ⟨hi, ?_⟩
  have hi2 := one_sub_gauss_integrable.const_mul (1 / 3)
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => -(g t / t ^ 3) / 3) (g t / t ^ 4 - 1 / 3 * ((1 - exp (-t ^ 2 / 2)) / t ^ 2)) t := fun t ht => by
    have t0 : t ≠ 0 := (show 0 < t from ht).ne'
    have d1 : HasDerivAt g (-t * exp (-t ^ 2 / 2) + 2 * t / 2) t := by
      refine (((gauss_deriv' t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      push_cast; ring
    refine (((d1.div (hasDerivAt_pow 3 t) (pow_ne_zero 3 t0)).neg).div_const 3).congr_deriv ?_
    field_simp; push_cast; ring
  have c0 : ContinuousWithinAt (fun t => -(g t / t ^ 3) / 3) (Set.Ici 0) 0 := (lim_zero (k := 3) (by norm_num) fun t _ => b1 t).neg.div_const 3
  have c1 : Tendsto (fun t => -(g t / t ^ 3) / 3) atTop (𝓝 0) := by simpa using (lim_top (k := 2) fun t _ => b2 t).neg.div_const 3
  have h := integral_Ioi_of_hasDerivAt_of_tendsto c0 hd (hi.sub hi2) c1
  rw [integral_sub hi hi2, integral_const_mul] at h
  have h2 := k0_eq_int
  have e : ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2 = √(π / 2) := by
    rw [← K_root] at h2
    exact (mul_left_cancel₀ (by positivity : (2 / π : ℝ) ≠ 0) h2).symm
  rw [e] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, neg_zero, zero_div, sub_zero] at h
  linarith

/-- The third absolute moment against the normal one. -/
theorem third_eq (hv : ∑ i, v i ^ 2 = 1) : IntegrableOn (fun t => (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 4) (Set.Ioi 0) ∧
    2 * k0 - (Ex fun x => |lin v x| ^ 3) = 12 / π * ∫ t in Set.Ioi (0 : ℝ), (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 4 := by
  have hs : (Ex fun x => lin v x ^ 2) = 1 := by rw [Ex_sq, dot, ← hv]; exact sum_congr rfl fun i _ => by ring
  have e : ∀ t : ℝ, (Ex fun x => (cos (t * lin v x) - 1 + t ^ 2 * lin v x ^ 2 / 2) / t ^ 4) = (∏ i, cos (t * v i) - 1 + t ^ 2 / 2) / t ^ 4 := fun t => by
    rw [Ex_div, Ex_add, Ex_sub, Ex_const, cosP_mean, Ex_div, Ex_mul_left, hs, mul_one]; rfl
  have hi : IntegrableOn (fun t => (∏ i, cos (t * v i) - 1 + t ^ 2 / 2) / t ^ 4) (Set.Ioi 0) := by
    simp only [← e, Ex]; exact (integrable_finsetSum _ fun x _ => (cube_int (lin v x)).1).div_const _
  have hm : (Ex fun x => |lin v x| ^ 3) = 12 / π * ∫ t in Set.Ioi (0 : ℝ), (∏ i, cos (t * v i) - 1 + t ^ 2 / 2) / t ^ 4 := by
    simp only [← e]
    have : ∀ x, |lin v x| ^ 3 = 12 / π * ∫ t in Set.Ioi (0 : ℝ), (cos (t * lin v x) - 1 + t ^ 2 * lin v x ^ 2 / 2) / t ^ 4 := fun x => by
      rw [(cube_int _).2]; field_simp
    rw [Ex_congr this, Ex_mul_left]; congr 1
    simp only [Ex]; rw [integral_div, integral_finsetSum _ fun x _ => (cube_int (lin v x)).1]
  have ed : ∀ t : ℝ, (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 4 = (exp (-t ^ 2 / 2) - 1 + t ^ 2 / 2) / t ^ 4 - (∏ i, cos (t * v i) - 1 + t ^ 2 / 2) / t ^ 4 := fun t => by ring
  simp only [ed]
  refine ⟨gauss_cube.1.sub hi, ?_⟩
  rw [integral_sub gauss_cube.1 hi, gauss_cube.2, mul_sub, ← hm, ← K_root]; ring

/-! ## The comparison -/

theorem prod_near6 (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (h : ∀ i, |t * v i| ≤ π / 2) :
    exp (-t ^ 2 / 2) - ∏ i, cos (t * v i) ≤ exp (-t ^ 2 / 2) * (t ^ 4 / 12 * B4 v + 0.035 * t ^ 6 * ∑ i, v i ^ 6) := by
  let e := fun i => exp (-(t * v i) ^ 2 / 2)
  let q := fun i => cos (t * v i) / e i
  have he (i) : 0 < e i := exp_pos _
  have hprod : ∏ i, e i = exp (-t ^ 2 / 2) := by
    simp only [e]
    rw [← exp_sum]; congr 1
    simp only [mul_pow, ← neg_mul, mul_div_right_comm]
    rw [← Finset.mul_sum, hv, mul_one]
  have hq1 (i) : q i ≤ 1 := by
    rw [div_le_one (he i)]
    refine (cos_le_quartic' (h i)).trans (exp_le_exp.2 ?_)
    have : 0 ≤ (t * v i) ^ 4 := by positivity
    linarith
  have hq0 (i) : 0 ≤ q i := div_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 (h i)).1 (abs_le.1 (h i)).2) (he i).le
  have hq2 (i) : 1 - q i ≤ t ^ 4 / 12 * v i ^ 4 + 0.035 * t ^ 6 * v i ^ 6 := by
    have h3 : 1 - ((t * v i) ^ 4 / 12 + 0.035 * (t * v i) ^ 6) ≤ q i := by
      rw [le_div_iff₀ (he i), mul_comm]; exact cos_low' (h i)
    rw [mul_pow, mul_pow] at h3; linarith
  have hp : ∏ i, cos (t * v i) = exp (-t ^ 2 / 2) * ∏ i, q i := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (he i).ne').symm
  have h4 := abs_prod_sub_prod Finset.univ q (fun _ => 1) (fun i => abs_le.2 ⟨by linarith [hq0 i], hq1 i⟩) (fun _ => by simp)
  rw [Finset.prod_const_one, abs_sub_comm] at h4
  rw [hp, show exp (-t ^ 2 / 2) - exp (-t ^ 2 / 2) * ∏ i, q i = exp (-t ^ 2 / 2) * (1 - ∏ i, q i) by ring]
  refine mul_le_mul_of_nonneg_left (((le_abs_self _).trans h4).trans ?_) (exp_pos _).le
  rw [B4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [abs_sub_comm, abs_of_nonneg (by linarith [hq1 i])]; exact hq2 i

theorem prod_error6 (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ i, |v i| ≤ 0.416) {t : ℝ} (ht : 0 < t) :
    exp (-t ^ 2 / 2) - ∏ i, cos (t * v i) ≤
      B4 v / 12 * (t ^ 4 * tp 0 (1 / 2) 0 t) + 0.035 * (∑ i, v i ^ 6) * (t ^ 4 * tp 2 (1 / 2) 0 t) + (∑ i, v i ^ 6) / 15 * (t ^ 4 * tp 2 (1 / 2) 3.7 t) + ∑ i, v i ^ 2 * farb |v i| t := by
  have hf : 0 ≤ ∑ i, v i ^ 2 * farb |v i| t := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (farb_nonneg _ _)
  have hB := B4_nonneg v
  have h6 : 0 ≤ ∑ i, v i ^ 6 := sum_nonneg fun i _ => by positivity
  have eN : exp (-(1 / 2 * t ^ 2)) = exp (-t ^ 2 / 2) := by congr 1; ring
  have g3 := tp_nonneg 2 (1 / 2) 3.7 ht.le
  have N0 := exp_pos (-t ^ 2 / 2)
  rw [tp_of_lt (k := 0) ht, tp_of_lt (k := 2) ht, eN]
  by_cases h : ∀ i, |t * v i| ≤ π / 2
  · have := prod_near6 hv h
    have : 0 ≤ (∑ i, v i ^ 6) / 15 * (t ^ 4 * tp 2 (1 / 2) 3.7 t) := by positivity
    linarith
  push Not at h
  obtain ⟨j, hj⟩ := h
  have h157 : (1.57 : ℝ) ≤ π / 2 := by linarith [pi_gt_d2]
  have j1 : (1.57 : ℝ) ≤ |t * v j| := by linarith
  have h1 : (6 : ℝ) ≤ t ^ 4 * B4 v := by
    have h2 : v j ^ 4 ≤ B4 v := Finset.single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (Finset.mem_univ j)
    have h3 : (1.57 : ℝ) ^ 4 ≤ |t * v j| ^ 4 := by gcongr
    have h4 : |t * v j| ^ 4 = t ^ 4 * v j ^ 4 := by rw [Even.pow_abs (by decide), mul_pow]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ 4 by positivity)
    rw [h4] at h3; norm_num at h3; linarith
  have h1' : (14.9 : ℝ) ≤ t ^ 6 * ∑ i, v i ^ 6 := by
    have h2 : v j ^ 6 ≤ ∑ i, v i ^ 6 := Finset.single_le_sum (f := fun i => v i ^ 6) (fun i _ => by positivity) (Finset.mem_univ j)
    have h3 : (1.57 : ℝ) ^ 6 ≤ |t * v j| ^ 6 := by gcongr
    have h4 : |t * v j| ^ 6 = t ^ 6 * v j ^ 6 := by rw [Even.pow_abs (by decide), mul_pow]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t ^ 6 by positivity)
    rw [h4] at h3; norm_num at h3; linarith
  have t4 : 3.7 < t := by
    rw [abs_mul, abs_of_pos ht] at j1
    have := mul_le_mul_of_nonneg_left (hs j) ht.le
    norm_num at this j1 ⊢; linarith
  rw [tp_of_lt t4, eN]
  have h2 : ∑ i, v i ^ 2 * bump |v i| t ≤ exp (-t ^ 2 / 2) + ∑ i, v i ^ 2 * farb |v i| t := by
    calc _ ≤ ∑ i, (v i ^ 2 * exp (-t ^ 2 / 2) + v i ^ 2 * farb |v i| t) := Finset.sum_le_sum fun i _ => by
          rw [← mul_add]
          by_cases h0 : v i = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (bump_split (abs_pos.2 h0) ht) (sq_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul]
  have h4 := (abs_le.1 (prod_far hv t)).1
  have h5 := mul_le_mul_of_nonneg_right h1 N0.le
  have h5' := mul_le_mul_of_nonneg_right h1' N0.le
  rw [pow_zero, one_mul]
  linarith

theorem farb_four {w : ℝ} (hw : 0 < w) : IntegrableOn (fun t => farb w t / t ^ 4) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, farb w t / t ^ 4 ≤ √(π / 2) * w ^ 4 / 45 * (1 + 28.4 * w ^ 2 / π ^ 2) := by
  have hc : 0 < π / (2 * w) := by have := pi_pos; positivity
  have he : (fun t => farb w t / t ^ 4) = (Set.Ioi (π / (2 * w))).indicator (fun t => bump w t / t ^ 4) := by
    funext t; unfold farb
    by_cases h : t ∈ Set.Ioi (π / (2 * w))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div]
  rw [he]
  refine ⟨((bump_four_int w hc).integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hc.le)]
  exact bump_far4 hw

theorem third (hv : ∑ i, v i ^ 2 = 1) (hs : ∀ i, |v i| ≤ 0.416) : 2 * k0 - (Ex fun x => |lin v x| ^ 3) ≤ k0 * (B4 v / 2 + ∑ i, v i ^ 6) := by
  obtain ⟨i1, h1⟩ := third_eq hv
  have h60 : 0 ≤ ∑ i, v i ^ 6 := sum_nonneg fun i _ => by positivity
  have hF (i : Fin n) : IntegrableOn (fun t => v i ^ 2 * (farb |v i| t / t ^ 4)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 4) ≤ √(π / 2) * (1.5 / 45) * v i ^ 6 := by
    by_cases h0 : v i = 0
    · simp [h0]
    · have := farb_four (abs_pos.2 h0)
      refine ⟨this.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left this.2 (sq_nonneg _)).trans ?_
      rw [sq_abs, Even.pow_abs (by decide : Even 4)]
      have a : 28.4 * v i ^ 2 / π ^ 2 ≤ 0.5 := by
        rw [div_le_iff₀ (by positivity)]
        have b1 : v i ^ 2 ≤ 0.416 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
        have b2 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := by gcongr; exact pi_gt_d4.le
        norm_num at b1 b2 ⊢; linarith
      calc _ = √(π / 2) * (1 / 45 * (1 + 28.4 * v i ^ 2 / π ^ 2)) * v i ^ 6 := by ring
        _ ≤ √(π / 2) * (1 / 45 * (1 + 0.5)) * v i ^ 6 := by gcongr
        _ = _ := by norm_num
  have hsum : IntegrableOn (fun t => ∑ i, v i ^ 2 * (farb |v i| t / t ^ 4)) (Set.Ioi 0) := integrable_finsetSum _ fun i _ => (hF i).1
  have hG : OP.HI _ _ := (((HI_tp 0 (c := 1 / 2) (L := 0) (by norm_num) le_rfl).mul (B4 v / 12)).add ((HI_tp 2 (c := 1 / 2) (L := 0) (by norm_num) le_rfl).mul (0.035 * ∑ i, v i ^ 6))).add
    ((HI_tp 2 (c := 1 / 2) (L := 3.7) (by norm_num) (by norm_num)).mul ((∑ i, v i ^ 6) / 15))
  have h2 := setIntegral_mono_on i1 (hG.1.add hsum) measurableSet_Ioi fun t ht => by
    have ht : 0 < t := ht
    rw [div_le_iff₀ (by positivity)]
    refine (prod_error6 hv hs ht).trans_eq ?_
    simp only [Pi.add_apply]
    rw [add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by field_simp
  simp only [Pi.add_apply] at h2
  rw [integral_add hG.1 hsum, hG.2, integral_finsetSum _ fun i _ => (hF i).1] at h2
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hF i).2
  rw [← Finset.mul_sum] at h3
  have r0 : TI 0 (1 / 2) 0 = √(π / 2) := by
    rw [TI_zero, show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]; ring
  have r2 := TI_step0 0 (c := 1 / 2) (by norm_num)
  have e1 : exp (-(1 / 2 * (3.7 : ℝ) ^ 2)) ≤ 0.002 := exp_neg_le 64 (x := 6.845) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u2 := TI_step 0 (c := 1 / 2) (by norm_num) 3.7
  have u0 := TI0_tail (c := 1 / 2) (L := 3.7) (by norm_num) (by norm_num) e1
  norm_num at r2 e1 u2 u0
  have b2 : TI 2 (1 / 2) 3.7 ≤ 0.02 := by norm_num; rw [u2]; linarith
  rw [r2, r0] at h2
  have q0 := mul_le_mul_of_nonneg_left b2 (div_nonneg h60 (by norm_num : (0 : ℝ) ≤ 15))
  rw [h1]
  refine (mul_le_mul_of_nonneg_left (h2.trans (add_le_add (add_le_add le_rfl q0) h3)) (by positivity)).trans ?_
  have K0 : 2 / π ≤ 0.6367 := K_le
  have k1 : 0.79 ≤ k0 := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d4]
  have e : 12 / π * (B4 v / 12 * √(π / 2) + 0.035 * (∑ i, v i ^ 6) * √(π / 2) + (∑ i, v i ^ 6) / 15 * 0.02 + √(π / 2) * (1.5 / 45) * ∑ i, v i ^ 6) =
      k0 * (B4 v / 2 + 0.41 * ∑ i, v i ^ 6) + 2 / π * (0.008 * ∑ i, v i ^ 6) := by rw [← K_root]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right K0 h60, mul_le_mul_of_nonneg_right k1 h60]

end
end Every.Band
