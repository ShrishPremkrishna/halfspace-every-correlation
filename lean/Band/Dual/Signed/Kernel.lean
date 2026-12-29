import Band.Mult

/-! # The multiplier `g`: `|g'| ≤ 4.5/v³` and `|g| ≤ 2.25/v²` for all `v > 0` -/
namespace Every.Band.Dual.Sig
open Real Set
noncomputable section
open Every.Need (gam)
variable {v : ℝ}

theorem gam_deriv (z : ℝ) : HasDerivAt gam ((z ^ 2 - 1) * daw z - z) z := by
  have h := ((hasDerivAt_id' z).mul (daw_deriv z)).const_sub 1
  have e : gam = fun z => 1 - z * daw z := funext gam_daw
  rw [gam_daw] at h
  rw [e]
  refine h.congr_deriv ?_
  ring

theorem gam_sq (h : 0 < v) : |gam v| ≤ 2.25 / v ^ 2 := by
  rcases le_total 1.5 v with h1 | h1
  · refine (gam_far h1).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [le_div_iff₀ (by positivity)]
    have := Every.Need.gam_one v
    nlinarith [abs_nonneg (gam v)]

/-- `v S(v) - 1 ≥ 1/v²` from 2 on. -/
theorem daw_low (h : 2 ≤ v) : 1 + 1 / v ^ 2 ≤ v * daw v := by
  have h1 := Ps_bound 10 (z := 2) (by norm_num)
  have h2 := inv_barrier (s := -1) (α := 0) (β := -1) (by norm_num) h (fun x hx _ => by
    have hx : 0 < x := by linarith
    have e : -1 * (0 - (1 + 0 - -1 / x ^ 2) / x ^ 2 + 2 * -1 / x ^ 4 - -1 / x ^ 2) = 3 / x ^ 4 := by field_simp; ring
    rw [e]; positivity) (by norm_num [Ps, dd] at h1 ⊢; linarith)
  have hz : 0 < v := by linarith
  have h3 := mul_nonneg h2 hz.le
  have e : -1 * ((1 + 0 - -1 / v ^ 2) / v - daw v) * v = v * daw v - (1 + 1 / v ^ 2) := by field_simp; ring
  rw [e] at h3; linarith

/-- `v³ g'(v) = (v²-1) T - v²` with `T = v² (v S(v) - 1)`. -/
theorem upper_of {α β : ℝ} (h : 0 < v) (h1 : 1 ≤ v) (hT : v * daw v - 1 ≤ (α + β / v ^ 2) / v ^ 2)
    (hX : (v ^ 2 - 1) * (α * v ^ 2 + β) ≤ (4.5 + v ^ 2) * v ^ 2) : v ^ 3 * ((v ^ 2 - 1) * daw v - v) ≤ 4.5 := by
  have hv : 0 < v ^ 2 := by positivity
  rw [le_div_iff₀ hv] at hT
  have e : α + β / v ^ 2 = (α * v ^ 2 + β) / v ^ 2 := by field_simp
  rw [e, le_div_iff₀ hv] at hT
  have h2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ v ^ 2 - 1 by nlinarith)
  have h3 : (v ^ 2 - 1) * ((v * daw v - 1) * v ^ 2) ≤ 4.5 + v ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hv
    linarith
  nlinarith

theorem dgam_up (h : 0 < v) : v ^ 3 * ((v ^ 2 - 1) * daw v - v) ≤ 4.5 := by
  have S0 : v * daw v ≤ 4 / 3 := by have := gam_ge h.le; rw [gam_daw] at this; linarith
  have start (a : ℝ) (α β : ℝ) (ha : 0 < a) (hv : a ≤ v) (h0 : a * daw a - 1 ≤ (α + β / a ^ 2) / a ^ 2)
      (hα : 1 ≤ α) (c1 : 0 ≤ (α - 1) * (a ^ 2) ^ 2 + (β - 3 * α) * a ^ 2 - 5 * β) (c2 : 0 ≤ 2 * (α - 1) * a ^ 2 + (β - 3 * α)) :
      v * daw v - 1 ≤ (α + β / v ^ 2) / v ^ 2 :=
    inv_barrier' ha hv (fun x hx => by
      have hx2 : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha.le hx 2
      nlinarith [mul_nonneg (sub_nonneg.2 hα) (sq_nonneg (x ^ 2 - a ^ 2)), mul_nonneg (sub_nonneg.2 hx2) c2]) h0
  have b1 := Ps_bound 13 (z := 2.6) (by norm_num)
  have b2 := Ps_bound 19 (z := 2.8) (by norm_num)
  have b3 := Ps_bound 23 (z := 3) (by norm_num)
  have b4 := Ps_bound 25 (z := 3.25) (by norm_num)
  have b5 := Ps_bound 31 (z := 4) (by norm_num)
  norm_num [Ps, dd] at b1 b2 b3 b4 b5
  rcases le_total v 1 with h1 | h1
  · have s0 : 0 ≤ v * daw v := by
      have := gam_le h.le; rw [gam_daw] at this
      have h4 : max 0 (1 - (v / 1.5) ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (v / 1.5)])
      linarith
    have h5 : v ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h5), sq_nonneg v, mul_nonneg (mul_nonneg s0 (sub_nonneg.2 h5)) (sq_nonneg v)]
  rcases le_total v 2.43 with h2 | h2
  · have h3 : v ^ 2 ≤ 5.9049 := by nlinarith
    have h5 : 1 ≤ v ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left S0 (mul_nonneg (sub_nonneg.2 h5) (sq_nonneg v))
    nlinarith
  rcases le_total v 2.6 with h3 | h3
  · have a2 := inv_barrier' (α := 2.2) (β := -2.9) (by norm_num) h2 (fun x hx => by nlinarith [mul_self_nonneg (x ^ 2 - 5.9)]) (by
      have := gam_ge' (z := 2.43) (by norm_num); norm_num at this ⊢; linarith)
    refine upper_of h h1 a2 ?_
    have h4 : v ^ 2 ≤ 6.76 := by nlinarith
    have h5 : 1 ≤ v ^ 2 := by nlinarith
    nlinarith
  rcases le_total v 2.8 with h4 | h4
  · refine upper_of h h1 (start 2.6 1.8 0 (by norm_num) h3 (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)) ?_
    have h5 : v ^ 2 ≤ 7.84 := by nlinarith
    nlinarith [sq_nonneg v]
  rcases le_total v 3 with h5 | h5
  · refine upper_of h h1 (start 2.8 1.59 0.43 (by norm_num) h4 (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)) ?_
    have h6 : v ^ 2 ≤ 9 := by nlinarith
    have h7 : 7.84 ≤ v ^ 2 := by nlinarith
    nlinarith
  rcases le_total v 3.25 with h6 | h6
  · refine upper_of h h1 (start 3 1.28 3.03 (by norm_num) h5 (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)) ?_
    have h7 : v ^ 2 ≤ 10.5625 := by nlinarith
    have h8 : 9 ≤ v ^ 2 := by nlinarith
    nlinarith
  rcases le_total v 4 with h7 | h7
  · refine upper_of h h1 (start 3.25 1 5.75 (by norm_num) h6 (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)) ?_
    have h8 : v ^ 2 ≤ 16 := by nlinarith
    nlinarith
  · refine upper_of h h1 (start 4 1 5 (by norm_num) h7 (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)) ?_
    have h8 : 16 ≤ v ^ 2 := by nlinarith
    nlinarith

theorem dgam_low (h : 0 < v) : -4.5 ≤ v ^ 3 * ((v ^ 2 - 1) * daw v - v) := by
  have e : v ^ 3 * ((v ^ 2 - 1) * daw v - v) = v ^ 2 * ((v ^ 2 - 1) * (v * daw v) - v ^ 2) := by ring
  rw [e]
  have h2 : 0 < v ^ 2 := by positivity
  rcases le_total v 1 with h1 | h1
  · have g1 := gam_ge h.le
    rw [gam_daw] at g1
    have h5 : v ^ 2 ≤ 1 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left (show v * daw v ≤ 4 / 3 by linarith) (sub_nonneg.2 h5)
    nlinarith
  have h5 : 1 ≤ v ^ 2 := by nlinarith
  rcases le_total v 1.5 with h3 | h3
  · have g1 := gam_le h.le
    rw [gam_daw, max_eq_right (by nlinarith [div_le_one (show (0 : ℝ) < 1.5 by norm_num) |>.2 h3, div_nonneg h.le (show (0 : ℝ) ≤ 1.5 by norm_num)])] at g1
    have h7 : v ^ 2 ≤ 2.25 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left (show v ^ 2 / 2.25 ≤ v * daw v by rw [div_pow] at g1; norm_num at g1 ⊢; linarith) (sub_nonneg.2 h5)
    have h8 : -v ^ 2 ≤ (v ^ 2 - 1) * (v * daw v) - v ^ 2 := by
      have : 0 ≤ (v ^ 2 - 1) * (v ^ 2 / 2.25) := mul_nonneg (sub_nonneg.2 h5) (by positivity)
      linarith
    rcases le_total (v ^ 2) 2.1 with h9 | h9
    · nlinarith
    · have : (1.1 : ℝ) * (2.1 / 2.25) ≤ (v ^ 2 - 1) * (v ^ 2 / 2.25) := mul_le_mul (by linarith) (by gcongr) (by norm_num) (by linarith)
      have h10 : -1.3 ≤ (v ^ 2 - 1) * (v * daw v) - v ^ 2 := by norm_num at this h6 ⊢; linarith
      nlinarith
  rcases le_total v 2 with h4 | h4
  · have g1 := gam_nonpos h3
    rw [gam_daw] at g1
    have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ v * daw v by linarith) (sub_nonneg.2 h5)
    nlinarith
  · have g1 := daw_low h4
    have h6 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.2 h5)
    have e2 : v ^ 2 * ((v ^ 2 - 1) * (1 + 1 / v ^ 2) - v ^ 2) = -1 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h6 (v ^ 2)) h2.le
    rw [e2] at this; linarith

/-- The multiplier of a pair. -/
theorem gam_dif {u w : ℝ} (hu : 0 < u) (h : u ≤ w) : |gam u - gam w| ≤ 2.25 * (1 / u ^ 2 - 1 / w ^ 2) := by
  have key (s : ℝ) (hs : s = 1 ∨ s = -1) : s * gam w + 2.25 / w ^ 2 ≤ s * gam u + 2.25 / u ^ 2 := by
    have hd : ∀ x ∈ Icc u w, HasDerivAt (fun x => s * gam x + 2.25 / x ^ 2) (s * ((x ^ 2 - 1) * daw x - x) - 4.5 / x ^ 3) x := fun x hx => by
      have x0 : x ≠ 0 := (hu.trans_le hx.1).ne'
      have h1 := ((gam_deriv x).const_mul s).add (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 x0)).const_mul 2.25)
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
      · simp; field_simp; ring
      · simp [div_eq_mul_inv]
    refine antitoneOn_of_deriv_nonpos (convex_Icc u w) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    have hx := interior_subset hx
    have x0 : 0 < x := hu.trans_le hx.1
    rw [(hd x hx).deriv, sub_nonpos, le_div_iff₀ (by positivity)]
    rcases hs with rfl | rfl
    · linarith [dgam_up x0]
    · linarith [dgam_low x0]
  have h1 := key 1 (.inl rfl)
  have h2 := key (-1) (.inr rfl)
  rw [abs_le]
  constructor <;> · rw [mul_sub]; simp only [mul_one_div]; linarith

end
end Every.Band.Dual.Sig
