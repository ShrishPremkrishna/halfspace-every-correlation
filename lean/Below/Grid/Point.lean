import Below.Grid.Interfaces
import Below.Copy.Predict
import Band.Dual.Norms.Factors
import Band.Seven.Abs

/-! # One variable: the factors of `C_S` up to `y = 3.42` and the multiplier up to `1.6` -/
namespace Every.Band.Grid
open Real Finset Every.Erasure Every.Band.Dual Every.Band.Copy Wide Bern
set_option linter.unusedSectionVars false
noncomputable section
variable {y : ℝ}

def lP : List ℚ := [11/4500, -1/2835, -1/72576, -11/6531840, 1/8709120, -1/156764160]
def lF : List ℚ := [0, 0, 0, 169/9000, -203/16000, 1051/288000, -253/384000, 1397/16128000, -613/69120000, 23/30240000, -41/645120000]
def lG : List ℚ := [1/15, 0, 13/360, 0, -4/525, 0, 137/302400, 0, -17/1008000, 0, 47/127008000, 0, -1/254016000]
def lK : List ℚ := [157/750, -1/3, 2041/18000, 1/30, -314/13125, -1/840, 21509/15120000, 0, -2669/50400000, 0, 7379/6350400000, 0, -157/12700800000]
/-- `T_0 ≥ e^(y/3) (1 - .008 y²)`, `T_0 ≤ e^(y/3)`. -/
theorem T_env (h0 : 0 ≤ y) (h1 : y ≤ 3.42) : exp (y / 3) * (1 - 0.008 * y ^ 2) ≤ Dual.Tl 1 y ∧ Dual.Tl 1 y ≤ exp (y / 3) ∧ 0 ≤ 1 - 0.008 * y ^ 2 := by
  have hq := sq_sqrt h0
  have s1 := sinc_lo6 √y
  have s2 := sinc_le_exp (z := √y) (by rw [hq]; linarith)
  rw [show √y ^ 6 = (√y ^ 2) ^ 3 by ring, show √y ^ 4 = (√y ^ 2) ^ 2 by ring, hq] at s1
  rw [hq] at s2
  have e1 := exp_low4 (u := y / 6) (by positivity)
  have hT : Dual.Tl 1 y = exp (y / 2) * sinc √y := by rw [Dual.Tl, one_mul]
  have c : 0 ≤ 1 - 0.008 * y ^ 2 := by nlinarith
  refine ⟨?_, ?_, c⟩
  · rw [hT, show y / 2 = y / 3 + y / 6 by ring, exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have p0 : 0 ≤ 1 - y / 6 + y ^ 2 / 120 - y ^ 3 / 5040 := by
      have : 0 ≤ y ^ 2 * (42 - y) := mul_nonneg (sq_nonneg y) (by linarith)
      nlinarith
    refine le_trans ?_ (mul_le_mul e1 s1 p0 (exp_pos _).le)
    have h := mul_nonneg (sq_nonneg y) (nonneg1 (a := 0) (b := 343 / 100) (x := y) (l := lP) (by decide +kernel) (by simpa using h0) (by push_cast; linarith))
    simp only [ev, lP] at h; push_cast at h; linarith
  · rw [hT]
    calc _ ≤ exp (y / 2) * exp (-(y / 6)) := mul_le_mul_of_nonneg_left s2 (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring

/-- `1 - y²/12 - .041 y³ ≤ F_0 ≤ e^(-y²/12)`; `F_0` is negative only beyond `(π/2)²`. -/
theorem F_env (h0 : 0 ≤ y) (h1 : y ≤ 3.42) : 1 - y ^ 2 / 12 - 0.041 * y ^ 3 ≤ Fl 1 y ∧ Fl 1 y ≤ exp (-(y ^ 2 / 12)) ∧ (y ≤ (π / 2) ^ 2 → 0 ≤ Fl 1 y) := by
  have hq := sq_sqrt h0
  have hF : Fl 1 y = exp (y / 2) * cos √y := by rw [Fl, one_mul]; ring
  have p2 := pi_gt_d2
  have p3 := pi_lt_d2
  rcases le_or_gt y ((π / 2) ^ 2) with h | h
  · have hs : |√y| ≤ π / 2 := by rw [abs_of_nonneg (sqrt_nonneg y)]; exact sqrt_le_iff.2 ⟨by positivity, h⟩
    have c1 := cos_low hs
    have c2 := cos_le_six hs
    rw [show √y ^ 6 = (√y ^ 2) ^ 3 by ring, show √y ^ 4 = (√y ^ 2) ^ 2 by ring, hq] at c1 c2
    have e : exp (y / 2) * exp (-y / 2) = 1 := by rw [← exp_add, show y / 2 + -y / 2 = 0 by ring, exp_zero]
    rw [hF]
    refine ⟨?_, ?_, fun _ => mul_nonneg (exp_pos _).le (cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hs).1], (abs_le.1 hs).2⟩)⟩
    · have h3 := mul_le_mul_of_nonneg_left c1 (exp_pos (y / 2)).le
      rw [← mul_assoc, e, one_mul] at h3
      have := pow_nonneg h0 3; linarith
    · refine (mul_le_mul_of_nonneg_left c2 (exp_pos _).le).trans ?_
      rw [← exp_add]; refine exp_le_exp.2 ?_
      have := pow_nonneg h0 3; linarith
  · have y2 : 2.46 ≤ y := le_trans (by nlinarith) h.le
    have c0 : cos √y ≤ 0 := by
      refine cos_nonpos_of_pi_div_two_le_of_le (le_sqrt_of_sq_le h.le) ?_
      refine sqrt_le_iff.2 ⟨by linarith, ?_⟩; nlinarith
    have c1 := cos_lower6 √y
    rw [show √y ^ 6 = (√y ^ 2) ^ 3 by ring, show √y ^ 4 = (√y ^ 2) ^ 2 by ring, hq] at c1
    have g := GR_nonneg 8 √y
    rw [GR, hq] at g
    simp only [sum_range_succ, sum_range_zero] at g
    norm_num [Nat.factorial] at g
    refine ⟨?_, ?_, fun h' => absurd h' (not_le.2 h)⟩
    · have q0 : 0 ≤ y ^ 2 / 12 + 0.041 * y ^ 3 - 1 := by nlinarith [mul_nonneg (sub_nonneg.2 y2) (sub_nonneg.2 y2), pow_nonneg h0 2]
      have k := nonneg1 (a := 246 / 100) (b := 343 / 100) (x := y) (l := lF) (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)
      simp only [ev, lF] at k; push_cast at k
      have k2 := mul_le_mul_of_nonneg_right (show 1 - y / 2 + (y / 2) ^ 2 / 2 - (y / 2) ^ 3 / 6 + (y / 2) ^ 4 / 24 - (y / 2) ^ 5 / 120 + (y / 2) ^ 6 / 720 - (y / 2) ^ 7 / 5040 ≤ exp (-(y / 2)) by linarith) q0
      have k3 : exp (-(y / 2)) * (1 - y ^ 2 / 12 - 0.041 * y ^ 3) ≤ cos √y := by norm_num at c1 k k2 ⊢; linarith
      have k4 := mul_le_mul_of_nonneg_left k3 (exp_pos (y / 2)).le
      rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, ← hF] at k4
    · rw [hF]; exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le c0).trans (exp_pos _).le

/-- `k (z) ≤ 1 - z²/40` up to `z = 1.6`; here `x = z/2`. -/
theorem kk_up10 {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 0.8) : kk x ≤ 1 - x ^ 2 / 10 := by
  have p2 := pi_gt_d2
  have hc := cos_up4 x
  have hd := sc_up h0.le
  have p0 : 0 < x - x ^ 3 / 6 := by
    have : 0 < x * (6 - x ^ 2) := mul_pos h0 (by nlinarith)
    nlinarith
  have hs0 : 0 < sin x := lt_of_lt_of_le p0 (sin_lo3 h0.le)
  rw [kk, div_le_iff₀ (by positivity)]
  have hs2 : (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) ^ 2 ≤ sin x ^ 2 := by
    refine pow_le_pow_left₀ ?_ (sin_lo7 h0.le) 2
    have : 0 ≤ x ^ 5 * (42 - x ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have c : 0 ≤ 1 - x ^ 2 / 10 := by nlinarith
  have a1 := mul_le_mul_of_nonneg_right hs2 c
  have a2 := mul_le_mul_of_nonneg_left hc (sq_nonneg x)
  have a3 := mul_le_mul_of_nonneg_left hd (sq_nonneg x)
  have k := mul_nonneg (show (0 : ℝ) ≤ x ^ 4 by positivity) (nonneg1 (a := 0) (b := 801 / 1000) (x := x) (l := lK) (by decide +kernel) (by simpa using h0.le) (by push_cast; linarith))
  simp only [ev, lK] at k; push_cast at k
  -- `π (…) ≥ 3.14 (…)`
  have g : 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) ^ 2 * (1 - x ^ 2 / 10) - x ^ 2 * (1 - x ^ 2 / 2 + x ^ 4 / 24) := by
    have k5 := mul_nonneg (show (0 : ℝ) ≤ x ^ 4 by positivity) (nonneg1 (a := 0) (b := 801 / 1000) (x := x) (l := lG) (by decide +kernel) (by simpa using h0.le) (by push_cast; linarith))
    simp only [ev, lG] at k5; push_cast at k5; linarith
  have a4 := mul_le_mul_of_nonneg_right p2.le g
  have a5 := mul_le_mul_of_nonneg_left (sub_le_sub a1 a2) pi_pos.le
  norm_num at a4 k ⊢
  nlinarith

end
end Every.Band.Grid
