import Band.Mask.LogPoly
import Wide.Signed.Taylor

/-! # One coordinate of the mask: the characteristic function from below, and the quotient of the tent -/
namespace Every.Band
open Real
noncomputable section

/-- `-log(1-x) ≤ x + x²/2 + x³/3 + x⁴/2` up to one half. -/
theorem exp_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp (-(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 2)) ≤ 1 - x := by
  let F : ℝ → ℝ := fun t => t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 2 + log (1 - t)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt F (1 + t + t ^ 2 + 2 * t ^ 3 + -1 / (1 - t)) t := fun t ht => by
    have e := ((((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 3).div_const 3)).add
      (((hasDerivAt_id' t).pow 4).div_const 2)).add (((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2]))
    refine e.congr_deriv ?_
    norm_num; ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
      have ht := interior_subset ht
      rw [(hd t ht).deriv]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have e : 1 + t + t ^ 2 + 2 * t ^ 3 + -1 / (1 - t) = t ^ 3 * (1 - 2 * t) / (1 - t) := by field_simp; ring
      rw [e]; exact div_nonneg (mul_nonneg (pow_nonneg ht.1 _) (by linarith [ht.2])) h2.le
  have h := hm (Set.left_mem_Icc.2 (by norm_num)) ⟨h0, h1⟩ h0
  simp only [F] at h; norm_num at h
  calc _ ≤ exp (log (1 - x)) := exp_le_exp.2 (by linarith)
    _ = _ := exp_log (by linarith)

/-- The scalar difference; concave in `p`, falling in `w`. -/
def GG (p s w : ℝ) : ℝ := s / 2 - (1 - 3 * p) * s ^ 2 / 24 + 7 / 10000 * s ^ 3 - w - p * w ^ 2 / 2 - p ^ 2 * w ^ 3 / 3 - p ^ 3 * w ^ 4 / 2

theorem GG_ends {p s w : ℝ} (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hw : 0 ≤ w) (h1 : 0 ≤ GG (1 / 20) s w) (h2 : 0 ≤ GG (1 / 4) s w) : 0 ≤ GG p s w := by
  have a2 : p ^ 2 ≤ 3 / 10 * p - 1 / 80 := by nlinarith
  have a3 : p ^ 3 ≤ 31 / 400 * p - 3 / 800 := by nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hp1)]
  have b2 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ w ^ 3 / 3 by positivity)
  have b3 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ w ^ 4 / 2 by positivity)
  have c1 := mul_nonneg (show 0 ≤ 5 * (1 / 4 - p) by linarith) h1
  have c2 := mul_nonneg (show 0 ≤ 5 * (p - 1 / 20) by linarith) h2
  have e : GG p s w = 5 * (1 / 4 - p) * GG (1 / 20) s w + 5 * (p - 1 / 20) * GG (1 / 4) s w + ((3 / 10 * p - 1 / 80) * (w ^ 3 / 3) - p ^ 2 * (w ^ 3 / 3)) +
      ((31 / 400 * p - 3 / 800) * (w ^ 4 / 2) - p ^ 3 * (w ^ 4 / 2)) := by unfold GG; ring
  rw [e]; linarith

theorem GG_mono {p s w W : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (h : w ≤ W) : GG p s W ≤ GG p s w := by
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 2) hp
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 3) (pow_nonneg hp 2)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 4) (pow_nonneg hp 3)
  unfold GG; linarith

theorem GG_two {p s w W : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hw2 : w ≤ 2) (h : w ≤ W)
    (hW : 0 ≤ s / 2 - (1 - 3 * p) * s ^ 2 / 24 + 7 / 10000 * s ^ 3 - W - (p / 2 + 2 * p ^ 2 / 3 + 2 * p ^ 3) * W ^ 2) : 0 ≤ GG p s w := by
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 2) (show 0 ≤ p / 2 + 2 * p ^ 2 / 3 + 2 * p ^ 3 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show w ^ 3 ≤ 2 * w ^ 2 by nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.2 hw2)]) (pow_nonneg hp 2)
  have h4 := mul_le_mul_of_nonneg_left (show w ^ 4 ≤ 4 * w ^ 2 by nlinarith [mul_nonneg (sq_nonneg w) (mul_nonneg (sub_nonneg.2 hw2) (show 0 ≤ 2 + w by linarith))]) (pow_nonneg hp 3)
  unfold GG; linarith

theorem ver3 (u : ℝ) : 1 - cos u ≤ (u ^ 2) / 2 - (u ^ 2) ^ 2 / 24 + (u ^ 2) ^ 3 / 720 := by
  have := Every.Erasure.Wide.cos_low6 u
  linarith [show u ^ 2 / 2 - (u ^ 2) ^ 2 / 24 + (u ^ 2) ^ 3 / 720 = u ^ 2 / 2 - u ^ 4 / 24 + u ^ 6 / 720 by ring]

/-- Near `π`. -/
theorem ver_pi (u : ℝ) : 1 - cos u ≤ 2 - (u - 31416 / 10000) ^ 2 / 2 + (u - 31416 / 10000) ^ 4 / 24 + 1 / 100000 := by
  set e := u - 31416 / 10000 with he
  have h1 : cos e ≤ 1 - e ^ 2 / 2 + e ^ 4 / 24 := Every.Erasure.Wide.cos_up4 e
  have h2 : cos u = -cos (u - π) := by rw [cos_sub_pi, neg_neg]
  have h3 : cos (u - π) - cos e ≤ 1 / 100000 := by
    have h4 := abs_cos_sub_cos_le (u - π) e
    have h5 : |u - π - e| ≤ 1 / 100000 := by rw [he, abs_le]; constructor <;> linarith [pi_gt_d6, pi_lt_d6]
    exact (le_abs_self _).trans (h4.trans h5)
  linarith

theorem GG_nonneg {p : ℝ} (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (z : ℝ) : 0 ≤ GG p (z ^ 2) (1 - cos z) := by
  wlog hz : 0 ≤ z generalizing z
  · have := this (-z) (by linarith); rwa [neg_sq, cos_neg] at this
  have w0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have w2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  rcases le_total z 2 with h | h
  · have s4 : z ^ 2 ≤ 4 := by nlinarith
    refine GG_ends hp hp1 w0 ?_ ?_
    · exact (polyA05 (sq_nonneg z) s4).trans (GG_mono (by norm_num) w0 (ver3 z))
    · exact (polyA25 (sq_nonneg z) s4).trans (GG_mono (by norm_num) w0 (ver3 z))
  rcases le_total z (56 / 10) with h' | h'
  · set e := z - 31416 / 10000 with he
    have hze : z = e + 31416 / 10000 := by rw [he]; ring
    have hv := ver_pi z
    rw [← he] at hv
    have e0 : -(23 / 20) ≤ e := by linarith
    have e1 : e ≤ 5 / 2 := by linarith
    refine GG_ends hp hp1 w0 (GG_two (by norm_num) w0 w2 hv ?_) (GG_two (by norm_num) w0 w2 hv ?_) <;> rw [hze]
    · rcases le_total e 0 with h0 | h0
      · exact polyB05a e0 h0
      · exact polyB05b h0 e1
    · rcases le_total e 0 with h0 | h0
      · exact polyB25a e0 h0
      · exact polyB25b h0 e1
  · have hs : 0 ≤ z ^ 2 - 31 := by nlinarith
    refine GG_ends hp hp1 w0 (GG_two (by norm_num) w0 w2 w2 ?_) (GG_two (by norm_num) w0 w2 w2 ?_)
    · nlinarith [pow_nonneg hs 2, pow_nonneg hs 3]
    · nlinarith [pow_nonneg hs 2, pow_nonneg hs 3]

/-- (9.3) in one coordinate. -/
theorem log_test {p : ℝ} (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (z : ℝ) :
    exp (-(p * z ^ 2 / 2) + p * ((1 - 3 * p) / 24 * z ^ 4 - 7 / 10000 * z ^ 6)) ≤ 1 - p * (1 - cos z) := by
  have w0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have w2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  refine le_trans (exp_le_exp.2 ?_) (exp_low (mul_nonneg (by linarith) w0) (by nlinarith))
  have h := mul_nonneg (show 0 ≤ p by linarith) (GG_nonneg hp hp1 z)
  unfold GG at h; nlinarith only [h]

/-- The Gaussian lies below in one coordinate, for `p ≤ 1/3`. -/
theorem gauss_low {p : ℝ} (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (z : ℝ) : exp (-(p * z ^ 2 / 2)) ≤ 1 - p * (1 - cos z) := by
  have w0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  rcases le_total (z ^ 2) (89 / 10) with h | h
  · refine le_trans (exp_le_exp.2 ?_) (log_test hp hp1 z)
    have : 0 ≤ p * z ^ 4 * ((1 - 3 * p) / 24 - 7 / 10000 * z ^ 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith only [this]
  · have h2 := add_one_le_exp (p * z ^ 2 / 2)
    have h3 : exp (-(p * z ^ 2 / 2)) ≤ 1 / (1 + 4.45 * p) := by
      rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
    refine h3.trans ?_
    have hc := neg_one_le_cos z
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ 1 + cos z by linarith)]

/-! ## The quotient of the tent -/

/-- `T0`. -/
def T0 (p : ℝ) : ℝ := 1 / (1 - 15 * max 0 (p - 1 / 6) ^ 2)

theorem T0_ge {p : ℝ} (hp1 : p ≤ 1 / 4) : 0 < 1 - 15 * max 0 (p - 1 / 6) ^ 2 ∧ 1 ≤ T0 p := by
  have h : max 0 (p - 1 / 6) ≤ 1 / 12 := max_le (by norm_num) (by linarith)
  have h2 := pow_le_pow_left₀ (le_max_left 0 (p - 1 / 6)) h 2
  have h3 : 0 < 1 - 15 * max 0 (p - 1 / 6) ^ 2 := by linarith
  exact ⟨h3, by rw [T0, le_div_iff₀ h3]; linarith [sq_nonneg (max 0 (p - 1 / 6))]⟩

theorem tent_quot {p : ℝ} (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (z : ℝ) :
    1 - cos z ≤ T0 p * z ^ 2 / 2 * (1 - p * (1 - cos z)) ∧ 1 - cos z ≤ 2 / (1 - 2 * p) * (1 - p * (1 - cos z)) := by
  have w0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have w2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  obtain ⟨hT, hT1⟩ := T0_ge hp1
  have hr : 0 < 1 - 2 * p := by linarith
  have hb : 1 - cos z ≤ 2 / (1 - 2 * p) * (1 - p * (1 - cos z)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith
  refine ⟨?_, hb⟩
  have hf : 0 ≤ 1 - p * (1 - cos z) := by nlinarith
  rcases le_total 8 (z ^ 2) with h | h
  · refine hb.trans (mul_le_mul_of_nonneg_right ?_ hf)
    rw [div_le_iff₀ hr]; nlinarith [mul_le_mul hT1 h (by norm_num) (by linarith)]
  · set s := z ^ 2 with hs
    have s0 : 0 ≤ s := sq_nonneg z
    have hv := ver3 z
    rw [← hs] at hv
    set w := 1 - cos z
    set ρ := max 0 (p - 1 / 6)
    have hρ : p - 1 / 6 ≤ ρ := le_max_right _ _
    have h1 : w * (2 + s / 6 + s ^ 2 / 120) ≤ s := by
      have := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2 + s / 6 + s ^ 2 / 120 by positivity)
      nlinarith [mul_nonneg (pow_nonneg s0 4) (show 0 ≤ 10 - s by linarith)]
    have h2 : 2 * (1 - 15 * ρ ^ 2) + p * s ≤ 2 + s / 6 + s ^ 2 / 120 := by
      nlinarith [sq_nonneg (s - 60 * ρ), mul_nonneg s0 (sub_nonneg.2 hρ)]
    have h3 := (mul_le_mul_of_nonneg_left h2 w0).trans h1
    have e : T0 p * s / 2 * (1 - p * w) = s * (1 - p * w) / (2 * (1 - 15 * ρ ^ 2)) := by
      change 1 / (1 - 15 * ρ ^ 2) * s / 2 * (1 - p * w) = _
      clear_value ρ; field_simp
    rw [e, le_div_iff₀ (by linarith)]; linarith
end
end Every.Band
