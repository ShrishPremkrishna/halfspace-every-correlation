import Wide.Cells

/-! # The cells of the lattice bound with the weight `1/t^4` -/
namespace Every.Band
open Real Filter Topology MeasureTheory Set Every.Analytic
noncomputable section

lemma bump_four_int (w : ℝ) {c : ℝ} (hc : 0 < c) : IntegrableOn (fun t => bump w t / t ^ 4) (Ioi c) := by
  refine Integrable.mono' ((bump_sq_int w hc).const_mul (1 / c ^ 2)) (((bump_meas w).div (measurable_id.pow_const 4)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht : c < t := ht
  have t0 : 0 < t := hc.trans ht
  have b := bump_nonneg w t
  rw [norm_eq_abs, abs_of_nonneg (by positivity), div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc.le ht.le 2
  nlinarith [mul_nonneg b (mul_nonneg (sq_nonneg t) (sub_nonneg.2 this))]

/-- `1 / (1 + y)^4` is even part and odd part, the even part at most `1 + 28.4 y²`. -/
lemma chord4 {y : ℝ} (h : |y| ≤ 1 / 2) : 1 / (1 + y) ^ 4 ≤ 1 + 28.4 * y ^ 2 - 4 * y * (1 + y ^ 2) / (1 - y ^ 2) ^ 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a : 0 < 1 + y := by linarith
  have b : 0 < 1 - y := by linarith
  have y2 : y ^ 2 ≤ 1 / 4 := by nlinarith
  have e : 1 / (1 + y) ^ 4 = (1 + 6 * y ^ 2 + y ^ 4) / (1 - y ^ 2) ^ 4 - 4 * y * (1 + y ^ 2) / (1 - y ^ 2) ^ 4 := by
    rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring]; field_simp; ring
  rw [e]
  have c : 0 < 1 - y ^ 2 := by linarith
  have : (1 + 6 * y ^ 2 + y ^ 4) / (1 - y ^ 2) ^ 4 ≤ 1 + 28.4 * y ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    obtain ⟨z, hz⟩ : ∃ z, z = y ^ 2 := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; positivity
    rw [show y ^ 4 = z ^ 2 by rw [hz]; ring, ← hz]
    rw [← hz] at y2
    have h3 : (1 + 28.4 * z) * (1 - z) ^ 4 - (1 + 6 * z + z ^ 2) = z * (18.4 - 108.6 * z + 166.4 * z ^ 2 - 112.6 * z ^ 3 + 28.4 * z ^ 4) := by ring
    have h4 : 0 ≤ 18.4 - 108.6 * z + 166.4 * z ^ 2 - 112.6 * z ^ 3 + 28.4 * z ^ 4 := by
      obtain ⟨w, hw⟩ : ∃ w, w = 1 / 4 - z := ⟨_, rfl⟩
      have w0 : 0 ≤ w := by linarith
      have hz' : z = 1 / 4 - w := by linarith
      rw [hz']; nlinarith [pow_nonneg w0 2, pow_nonneg w0 3, pow_nonneg w0 4]
    nlinarith [mul_nonneg z0 h4]
  linarith

set_option maxHeartbeats 1000000 in
lemma cell4 {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in (((j : ℝ) - 1 / 2) * π / w)..(((j : ℝ) + 1 / 2) * π / w), bump w t / t ^ 4 ≤
      2 * √(π / 2) * w ^ 4 / π ^ 4 * (1 + 28.4 * w ^ 2 / π ^ 2) * (1 / (j : ℝ) ^ 4) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set T := j * π / w with hT
  set h := π / (2 * w) with hh
  have hp := pi_pos
  have hh0 : 0 < h := by positivity
  have hT0 : 0 < T := by positivity
  have hle : 2 * h ≤ T := by
    rw [hT, hh, ← sub_nonneg, show j * π / w - 2 * (π / (2 * w)) = (j - 1) * π / w by field_simp]
    exact div_nonneg (mul_nonneg (by linarith) hp.le) hw.le
  have hs := intervalIntegral.integral_comp_add_left (a := -h) (b := h) (fun t => bump w t / t ^ 4) T
  rw [show ((j : ℝ) - 1 / 2) * π / w = T + -h by rw [hT, hh]; field_simp; ring,
    show ((j : ℝ) + 1 / 2) * π / w = T + h by rw [hT, hh]; field_simp, ← hs]
  let o := fun x : ℝ => 4 * (x / T) * (1 + (x / T) ^ 2) / (1 - (x / T) ^ 2) ^ 4 * exp (-x ^ 2 / 2)
  let q := fun x : ℝ => (1 + 28.4 / T ^ 2 * x ^ 2) * exp (-x ^ 2 / 2)
  have hhalf : ∀ x ∈ Icc (-h) h, |x / T| ≤ 1 / 2 := fun x hx => by
    rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0]; have := abs_le.2 ⟨hx.1, hx.2⟩; linarith
  have io : IntervalIntegrable o volume (-h) h := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    intro x hx
    have h1 := hhalf x hx
    have : (1 - (x / T) ^ 2) ^ 4 ≠ 0 := by
      have : (x / T) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      have : 0 < 1 - (x / T) ^ 2 := by linarith
      positivity
    exact ContinuousAt.continuousWithinAt (by simp only [o]; fun_prop (disch := assumption))
  have iq : IntervalIntegrable q volume (-h) h := Continuous.intervalIntegrable (by simp only [q]; fun_prop) _ _
  have hi : IntervalIntegrable (fun x => bump w (T + x) / (T + x) ^ 4) volume (-h) h := by
    have h1 : IntervalIntegrable (fun t => bump w t / t ^ 4) volume (T + -h) (T + h) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (bump_four_int w (show 0 < T + -h by linarith)).mono_set Ioc_subset_Ioi_self
    simpa using h1.comp_add_left T
  refine (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hi ((iq.sub io).const_mul (1 / T ^ 4)) (fun x hx => ?_)).trans ?_
  · have hx' : |x| < h := abs_lt.2 ⟨hx.1, hx.2⟩
    have e : bump w (T + x) = exp (-x ^ 2 / 2) := by
      have := bump_cell (t := T + x) hw (j : ℤ) (by
        push_cast; rw [show T + x - j * π / w = x by rw [hT]; ring]; exact hx')
      rw [this]; push_cast; rw [show T + x - j * π / w = x by rw [hT]; ring]
    have hc := chord4 (hhalf x ⟨hx.1.le, hx.2.le⟩)
    have e1 : 1 / (T + x) ^ 4 = 1 / T ^ 4 * (1 / (1 + x / T) ^ 4) := by
      have : T + x ≠ 0 := by have := (abs_lt.1 hx').1; intro h0; linarith
      have : 1 + x / T ≠ 0 := by rw [show 1 + x / T = (T + x) / T by field_simp]; positivity
      rw [show T + x = T * (1 + x / T) by field_simp]; field_simp
    rw [e, div_eq_mul_one_div, e1]
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ exp (-x ^ 2 / 2) * (1 / T ^ 4) by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
    simp only [q, o]; ring
  · have ho : ∫ x in (-h)..h, o x = 0 := by
      have h1 := intervalIntegral.integral_comp_neg (a := -h) (b := h) o
      have h2 : ∀ x, o (-x) = -o x := fun x => by simp only [o]; rw [neg_div, neg_sq, neg_sq]; ring
      simp only [h2, neg_neg, intervalIntegral.integral_neg] at h1
      linarith
    have hle2 : ∫ x in (-h)..h, exp (-x ^ 2 / 2) ≤ 2 * √(π / 2) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← gauss_all]
      exact setIntegral_le_integral gauss_integrable (Eventually.of_forall fun _ => (exp_pos _).le)
    have i0 : IntervalIntegrable (fun x : ℝ => exp (-x ^ 2 / 2)) volume (-h) h := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun x : ℝ => x ^ 2 * exp (-x ^ 2 / 2)) volume (-h) h := Continuous.intervalIntegrable (by fun_prop) _ _
    have hsq : ∫ x in (-h)..h, x ^ 2 * exp (-x ^ 2 / 2) ≤ ∫ x in (-h)..h, exp (-x ^ 2 / 2) := by
      have h1 : ∫ x in (-h)..h, (exp (-x ^ 2 / 2) - x ^ 2 * exp (-x ^ 2 / 2)) = h * exp (-h ^ 2 / 2) - -h * exp (-(-h) ^ 2 / 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x * exp (-x ^ 2 / 2)) (fun x _ => by
          refine ((hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).neg.div_const 2).exp)).congr_deriv ?_
          simp only [id, Pi.neg_apply]; push_cast; ring) (i0.sub i2)
      rw [intervalIntegral.integral_sub i0 i2] at h1
      have : 0 ≤ h * exp (-h ^ 2 / 2) - -h * exp (-(-h) ^ 2 / 2) := by rw [neg_mul, sub_neg_eq_add]; positivity
      linarith
    have hq : ∫ x in (-h)..h, q x = (∫ x in (-h)..h, exp (-x ^ 2 / 2)) + 28.4 / T ^ 2 * ∫ x in (-h)..h, x ^ 2 * exp (-x ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i0 (i2.const_mul _)]
      exact intervalIntegral.integral_congr fun x _ => by simp only [q]; ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub iq io, ho, sub_zero, hq]
    have hT2 : 28.4 / T ^ 2 ≤ 28.4 * w ^ 2 / π ^ 2 := by
      rw [hT, div_pow, mul_pow, div_div_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hj'))
    have h3 : 28.4 / T ^ 2 * ∫ x in (-h)..h, x ^ 2 * exp (-x ^ 2 / 2) ≤ 28.4 * w ^ 2 / π ^ 2 * (2 * √(π / 2)) := by
      have : 0 ≤ ∫ x in (-h)..h, x ^ 2 * exp (-x ^ 2 / 2) := intervalIntegral.integral_nonneg (by linarith) fun x _ => by positivity
      gcongr; exact hsq.trans hle2
    refine (mul_le_mul_of_nonneg_left (add_le_add hle2 h3) (by positivity)).trans_eq ?_
    rw [hT]; field_simp

/-- The integral over all cells but the first. -/
theorem bump_far4 {w : ℝ} (hw : 0 < w) : ∫ t in Ioi (π / (2 * w)), bump w t / t ^ 4 ≤ √(π / 2) * w ^ 4 / 45 * (1 + 28.4 * w ^ 2 / π ^ 2) := by
  let a : ℕ → ℝ := fun j => ((j : ℝ) + 1 / 2) * π / w
  have hp := pi_pos
  have ha0 : a 0 = π / (2 * w) := by simp only [a]; field_simp; norm_num
  have hpos (j : ℕ) : 0 < a j := by simp only [a]; positivity
  have hmono : Monotone a := fun i j h => by
    simp only [a]
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have hint (j : ℕ) : IntervalIntegrable (fun t => bump w t / t ^ 4) volume (a j) (a (j + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono (Nat.le_succ j))]
    exact (bump_four_int w (hpos j)).mono_set Ioc_subset_Ioi_self
  have hlim : Tendsto (fun N : ℕ => a (N + 1)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * (π / w)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity)
    refine tendsto_atTop_mono (fun N => ?_) h1
    simp only [a]
    rw [← mul_div_assoc]; gcongr; linarith
  have h := intervalIntegral_tendsto_integral_Ioi (a 0) (bump_four_int w (hpos 0)) hlim
  rw [← ha0]
  refine le_of_tendsto' h fun N => ?_
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun j _ => hint j]
  have hc : ∀ j ∈ Finset.range (N + 1), ∫ t in a j..a (j + 1), bump w t / t ^ 4 ≤
      2 * √(π / 2) * w ^ 4 / π ^ 4 * (1 + 28.4 * w ^ 2 / π ^ 2) * (1 / ((j + 1 : ℕ) : ℝ) ^ 4) := fun j _ => by
    have := cell4 hw (j := j + 1) (by omega)
    simp only [a]; convert this using 3; push_cast; ring
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ j ∈ Finset.range (N + 1), 1 / ((j + 1 : ℕ) : ℝ) ^ 4 ≤ π ^ 4 / 90 := by
    have h5 := hasSum_zeta_four
    have h6 := h5.summable.sum_le_tsum (Finset.range (N + 2)) (fun i _ => by positivity)
    rw [h5.tsum_eq, Finset.sum_range_succ'] at h6
    simpa using h6
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  field_simp; ring

end
end Every.Band
