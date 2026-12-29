import Band.Dual.Norms.Factors

/-! # `Factors`, assembled -/
namespace Every.Band.Dual
open Real
open Erasure.Wide (mono_from)
noncomputable section
variable {m w z : ℝ}

theorem F_Dd (m z : ℝ) : F m z = exp (z ^ 2 / 2) * Dd (1 / m) (√m * z) := by rw [F, Dd]; ring
theorem T_div_F (_ : Dd (1 / m) (√m * z) ≠ 0) : T m z / F m z = sinc (√m * z) / Dd (1 / m) (√m * z) := by
  rw [F_Dd, T, mul_div_mul_left _ _ (exp_ne_zero _)]
theorem F_big (h4 : 4 ≤ m) (h20 : m ≤ 20) (z : ℝ) : 1 ≤ F m z := by
  rcases le_total (m * z ^ 2) 9.8 with h | h
  · exact spF h4 h20 h
  have hm : 0 < m := by linarith
  obtain ⟨b1, b2⟩ := sparse_box h4 h20
  have e0 : z ^ 2 = 1 / m * (m * z ^ 2) := by field_simp
  have e := exp_low2 (u := z ^ 2 / 2) (by positivity)
  have hz : 9.8 * (1 / m) ≤ z ^ 2 := by rw [e0]; nlinarith
  have d : 1 - 2 * (1 / m) ≤ Dd (1 / m) (√m * z) := by rw [Dd]; nlinarith [neg_one_le_cos (√m * z)]
  rw [F_Dd]
  generalize 1 / m = y at *
  have k : 1 + 4.9 * y + 12 * y ^ 2 ≤ exp (z ^ 2 / 2) := by nlinarith
  calc (1 : ℝ) ≤ (1 + 4.9 * y + 12 * y ^ 2) * (1 - 2 * y) := by nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]
    _ ≤ _ := mul_le_mul k d (by linarith) (exp_pos _).le

/-- `0 ≤ 1 - T/F ≤ a w + .225 w²` everywhere. -/
theorem ratio (h4 : 4 ≤ m) (h20 : m ≤ 20) (hz : 0 ≤ z) : 0 ≤ 1 - T m z / F m z ∧ 1 - T m z / F m z ≤ (m - 3) / 6 * z ^ 2 + 0.225 * z ^ 4 := by
  have hm : 0 < m := by linarith
  obtain ⟨b1, b2⟩ := sparse_box h4 h20
  have hu : 0 ≤ √m * z := by positivity
  have hd := (Dd_ge (by linarith) b2 (√m * z)).1
  have hd0 : 0 < Dd (1 / m) (√m * z) := by linarith
  rw [T_div_F hd0.ne']
  constructor
  · rw [sub_nonneg, div_le_one hd0]; exact sinc_le_Dd (by linarith) b2 hu
  · have k := ratio_up hu b1 b2
    rw [sq_mul_sq hm.le, show 1 / m * (m * z ^ 2) = z ^ 2 by field_simp, show (1 - 3 * (1 / m)) * (m * z ^ 2) / 6 = (m - 3) / 6 * z ^ 2 by field_simp] at k
    rw [show 1 - sinc (√m * z) / Dd (1 / m) (√m * z) = (Dd (1 / m) (√m * z) - sinc (√m * z)) / Dd (1 / m) (√m * z) by field_simp, div_le_iff₀ hd0]
    linarith

theorem log_F (h4 : 4 ≤ m) (h20 : m ≤ 20) (hz : 0 ≤ z) : log (F m z) ≤ (m - 3) / 24 * z ^ 4 + 0.0375 * z ^ 6 := by
  have hm : 0 < m := by linarith
  obtain ⟨b1, b2⟩ := sparse_box h4 h20
  have hd (z : ℝ) : 0 < Dd (1 / m) (√m * z) := by linarith [(Dd_ge (by linarith) b2 (√m * z)).1]
  have e (z : ℝ) : log (F m z) = z ^ 2 / 2 + log (Dd (1 / m) (√m * z)) := by rw [F_Dd, log_mul (exp_ne_zero _) (hd z).ne', log_exp]
  have hs : √m * √m = m := mul_self_sqrt hm.le
  have dD (z : ℝ) : HasDerivAt (fun z => Dd (1 / m) (√m * z)) (-(z * sinc (√m * z))) z := by
    have h1 : HasDerivAt (fun z => √m * z) √m z := by simpa using (hasDerivAt_id z).const_mul √m
    refine ((h1.cos.const_sub 1).const_mul (1 / m) |>.const_sub 1).congr_deriv ?_
    rcases eq_or_ne z 0 with rfl | h
    · simp
    · have hs0 : √m ≠ 0 := (sqrt_pos.2 hm).ne'
      rw [sinc_of_ne_zero (mul_ne_zero hs0 h)]
      field_simp; rw [sq_sqrt hm.le]
  have := mono_from (h := fun z => (m - 3) / 24 * z ^ 4 + 0.0375 * z ^ 6 - (z ^ 2 / 2 + log (Dd (1 / m) (√m * z))))
    (h' := fun z => z * ((m - 3) / 6 * z ^ 2 + 0.225 * z ^ 4 - (1 - sinc (√m * z) / Dd (1 / m) (√m * z))))
    (fun z => ((((hasDerivAt_pow 4 z).const_mul _).add ((hasDerivAt_pow 6 z).const_mul _)).sub (((hasDerivAt_pow 2 z).div_const 2).add ((dD z).log (hd z).ne'))).congr_deriv
      (by push_cast; ring)) (by simp [Dd])
    (fun z hz => mul_nonneg hz (by have := (ratio h4 h20 hz).2; rw [T_div_F (hd z).ne'] at this; linarith)) hz
  rw [e]; linarith

theorem fac10 : Fac10 := by
  intro m w h4 h20 h0
  have hm : 0 < m := by linarith
  obtain ⟨z, hz, rfl⟩ : ∃ z, 0 ≤ z ∧ w = z ^ 2 := ⟨√w, sqrt_nonneg w, (sq_sqrt h0).symm⟩
  obtain ⟨b1, b2⟩ := sparse_box h4 h20
  have hu : 0 ≤ √m * z := by positivity
  have hd0 : 0 < Dd (1 / m) (√m * z) := by linarith [(Dd_ge (by linarith) b2 (√m * z)).1]
  have hd1 := Dd_le (y := 1 / m) (by positivity) (√m * z)
  have F1 := F_big h4 h20 z
  obtain ⟨r0, r1⟩ := ratio h4 h20 hz
  rw [Fl_sq hm.le, Tl_sq hm.le, show (z ^ 2) ^ 2 = z ^ 4 by ring, show (z ^ 2) ^ 3 = z ^ 6 by ring]
  have rq : 1 - T m z / F m z = (Dd (1 / m) (√m * z) - sinc (√m * z)) / Dd (1 / m) (√m * z) := by rw [T_div_F hd0.ne']; field_simp
  have e0 : 1 / m * (m * z ^ 2) = z ^ 2 := by field_simp
  have e3 : (1 - 3 * (1 / m)) * (m * z ^ 2) / 6 = (m - 3) / 6 * z ^ 2 := by field_simp
  refine ⟨⟨F1, ?_, log_F h4 h20 hz, r0, r1, ?_⟩, fun h => ?_⟩
  · rw [log_le_iff_le_exp (by linarith)]; exact F_le hm z
  · have s := sinc_up4 (√m * z)
    rw [show (√m * z) ^ 4 = ((√m * z) ^ 2) ^ 2 by ring, sq_mul_sq hm.le] at s
    have c : 1 - z ^ 2 / 2 ≤ Dd (1 / m) (√m * z) := by
      have := one_sub_sq_div_two_le_cos (x := √m * z)
      rw [sq_mul_sq hm.le] at this
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 / m by positivity)
      rw [Dd]; linarith
    have q0 : 0 ≤ Dd (1 / m) (√m * z) - sinc (√m * z) := sub_nonneg.2 (sinc_le_Dd (by positivity) b2 hu)
    rw [rq]
    refine le_trans ?_ (le_div_self q0 hd0 hd1)
    linarith
  · obtain ⟨t0, t1, t2⟩ := spT h4 h20 h
    refine ⟨t0, t1, by linarith, ?_⟩
    have k := ratio_low (by rw [sq_mul_sq hm.le]; exact h) b1 b2
    rw [sq_mul_sq hm.le, e3] at k
    rw [rq, le_div_iff₀ hd0]
    refine le_trans (le_of_eq ?_) k
    rw [bT, mul_comm]
    congr 2
    rw [add_mul, add_mul, max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity), zero_mul, zero_mul]
    congr 1
    · field_simp
    · congr 1; field_simp

theorem factors : Factors := ⟨fac9, fac10⟩

end
end Every.Band.Dual
