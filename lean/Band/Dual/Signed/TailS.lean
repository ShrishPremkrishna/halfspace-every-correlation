import Band.Dual.Signed.TailO

/-! # The characteristic function of the sparse cube against its expansion, over `t⁴` -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure Every.Erasure.Wide OP MeasureTheory Every.Analytic
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C t m w : ℝ}

/-- The lower estimate of a factor. -/
theorem Fl_low (h4 : 4 ≤ m) (hw : 0 ≤ w) (h1 : 1 ≤ Fl m w) : (m - 3) / 24 * w ^ 2 - m ^ 2 / 720 * w ^ 3 ≤ Fl m w - 1 := by
  rcases le_or_gt (30 * (m - 3)) (m ^ 2 * w) with h | h
  · have := mul_nonneg (sub_nonneg.2 h) (sq_nonneg w)
    nlinarith
  have c := cos_lower6 √(m * w)
  have s2 : √(m * w) ^ 2 = m * w := sq_sqrt (by positivity)
  rw [show √(m * w) ^ 4 = (√(m * w) ^ 2) ^ 2 by ring, show √(m * w) ^ 6 = (√(m * w) ^ 2) ^ 3 by ring, s2] at c
  have a : 1 - w / 2 + (m * w ^ 2 / 24 - m ^ 2 * w ^ 3 / 720) ≤ 1 - (1 - cos √(m * w)) / m := by
    have : (1 - cos √(m * w)) / m ≤ w / 2 - (m * w ^ 2 / 24 - m ^ 2 * w ^ 3 / 720) := by
      rw [div_le_iff₀ (by linarith)]; linear_combination c
    linarith
  obtain ⟨u, hu⟩ : ∃ u, w = 2 * u := ⟨w / 2, by ring⟩
  have u0 : 0 ≤ u := by linarith
  have e1 := quadratic_le_exp_of_nonneg u0
  have q2 : u ^ 2 / 2 ≤ m * w ^ 2 / 24 - m ^ 2 * w ^ 3 / 720 := by
    have := mul_nonneg (sub_nonneg.2 h.le) (sq_nonneg u)
    rw [hu] at this ⊢; linear_combination this / 180
  have e2 : 1 ≤ exp u * (1 - u + u ^ 2 / 2) := by
    have k : 0 ≤ 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
    nlinarith [mul_le_mul_of_nonneg_right e1 k, sq_nonneg (u ^ 2)]
  have e3 := mul_nonneg (sub_nonneg.2 q2) (show 0 ≤ exp u - 1 by linarith [add_one_le_exp u])
  have e5 := mul_le_mul_of_nonneg_left a (exp_pos u).le
  rw [Fl, show w / 2 = u by linarith]
  have e6 : (1 : ℝ) - w / 2 = 1 - u := by linarith
  rw [e6] at e5
  have e7 : (m - 3) / 24 * w ^ 2 = m * w ^ 2 / 24 - u ^ 2 / 2 := by rw [hu]; ring
  rw [e7]
  linarith

theorem Pi_Fl (hv : ∑ i, v i ^ 2 = 1) (hm : 0 < m) (t : ℝ) : Scalar.Pi v (1 / m) t = exp (-t ^ 2 / 2) * ∏ i, Fl m (v i ^ 2 * t ^ 2) := by
  have e (i : Fin n) : 1 - 1 / m * (1 - cos (t * (v i / √(1 / m)))) = exp (-t ^ 2 / 2 * v i ^ 2) * Fl m (v i ^ 2 * t ^ 2) := by
    have h : √(m * (v i ^ 2 * t ^ 2)) = |t * (v i / √(1 / m))| := by
      rw [← sqrt_sq_eq_abs, mul_pow, div_pow, sq_sqrt (by positivity)]; congr 1; field_simp
    rw [Fl, h, cos_abs, ← mul_assoc, ← exp_add, show -t ^ 2 / 2 * v i ^ 2 + v i ^ 2 * t ^ 2 / 2 = 0 by ring, exp_zero]; ring
  rw [Scalar.Pi, prod_congr rfl fun i _ => e i, prod_mul_distrib, ← exp_sum, ← mul_sum, hv, mul_one]

/-- A factor beyond the first cell. -/
theorem one_sub_cos_ge (y : ℝ) : 8 / π ^ 2 * dpi y ^ 2 ≤ 1 - cos (2 * y) := by
  have h : |y - π * round (y / π)| ≤ π / 2 := by
    have h1 := abs_sub_round (y / π)
    have e : y - π * round (y / π) = π * (y / π - round (y / π)) := by field_simp
    rw [e, abs_mul, abs_of_pos pi_pos]
    have := mul_le_mul_of_nonneg_left h1 pi_pos.le
    linarith
  have h2 := mul_abs_le_abs_sin h
  have e : cos (2 * y) = cos (2 * (y - π * round (y / π))) := by
    rw [← cos_sub_int_mul_two_pi (2 * y) (round (y / π))]; congr 1; ring
  rw [e, cos_two_mul, cos_sq', dpi]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [sq_abs, mul_pow, div_pow] at h3
  linear_combination 2 * h3

theorem Pi_far (hv : ∑ i, v i ^ 2 = 1) (hm : 4 ≤ m) (t : ℝ) :
    Scalar.Pi v (1 / m) t ≤ ∑ i, v i ^ 2 * bump (π * √m / 4 * |v i|) (2 * t / π) := by
  have hp := pi_pos
  have m0 : 0 < m := by linarith
  have p0 : 0 < 1 / m := by positivity
  have p1 : 1 / m ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm
  have sm : √(1 / m) = 1 / √m := by rw [sqrt_div zero_le_one, sqrt_one]
  have s0 : 0 < √m := sqrt_pos.2 (by linarith)
  have s2 : √m ^ 2 = m := sq_sqrt (by linarith)
  have h1 : Scalar.Pi v (1 / m) t ≤ exp (∑ i, v i ^ 2 * (-dpi (2 * t / π * (π * √m / 4 * |v i|)) ^ 2 / (2 * (π * √m / 4 * |v i|) ^ 2))) := by
    rw [exp_sum]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · nlinarith [mul_nonneg p0.le (show 0 ≤ 1 + cos (t * (v i / √(1 / m))) by linarith [neg_one_le_cos (t * (v i / √(1 / m)))])]
    · rcases eq_or_ne (v i) 0 with h | h
      · simp [h]
      have h' : |v i| ≠ 0 := abs_ne_zero.2 h
      have k := one_sub_cos_ge (2 * t / π * (π * √m / 4 * |v i|))
      have e : 2 * (2 * t / π * (π * √m / 4 * |v i|)) = |v i| * (t * √m) := by field_simp; ring
      have ec : cos (|v i| * (t * √m)) = cos (t * (v i / √(1 / m))) := by
        rw [sm]; rcases abs_choice (v i) with g | g <;> rw [g]
        · congr 1; field_simp
        · rw [neg_mul, cos_neg]; congr 1; field_simp
      rw [e, ec] at k
      have k2 := mul_le_mul_of_nonneg_left k p0.le
      have e3 : v i ^ 2 * (-dpi (2 * t / π * (π * √m / 4 * |v i|)) ^ 2 / (2 * (π * √m / 4 * |v i|) ^ 2)) = -(1 / m * (8 / π ^ 2 * dpi (2 * t / π * (π * √m / 4 * |v i|)) ^ 2)) := by
        rw [mul_pow, div_pow, mul_pow, s2, sq_abs]; field_simp; ring
      rw [e3]
      linarith [add_one_le_exp (-(1 / m * (8 / π ^ 2 * dpi (2 * t / π * (π * √m / 4 * |v i|)) ^ 2)))]
  refine h1.trans ?_
  have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun i => v i ^ 2)
    (p := fun i => -dpi (2 * t / π * (π * √m / 4 * |v i|)) ^ 2 / (2 * (π * √m / 4 * |v i|) ^ 2)) (fun i _ => sq_nonneg _) hv (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, bump] using this

/-- Up to `m B t² = 9`: the logarithm of `Π/N` lies between 0 and `m B t⁴/24`, and the two sharper bounds. -/
theorem Pi_near (hF : Fac10) (hv : ∑ i, v i ^ 2 = 1) (h4 : 4 ≤ m) (h20 : m ≤ 20) (t : ℝ) :
    ∃ L, Scalar.Pi v (1 / m) t = exp (-t ^ 2 / 2) * exp L ∧ 0 ≤ L ∧ L ≤ m * B4 v * t ^ 4 / 24 ∧
      L ≤ (m - 3) / 24 * B4 v * t ^ 4 + 0.0375 * D6 v * t ^ 6 ∧ (m - 3) / 24 * B4 v * t ^ 4 - m ^ 2 / 720 * D6 v * t ^ 6 ≤ exp L - 1 := by
  have w0 (i : Fin n) : 0 ≤ v i ^ 2 * t ^ 2 := by positivity
  have f (i : Fin n) := (hF m _ h4 h20 (w0 i)).1
  have pos (i : Fin n) : 0 < Fl m (v i ^ 2 * t ^ 2) := one_pos.trans_le (f i).1
  refine ⟨∑ i, log (Fl m (v i ^ 2 * t ^ 2)), ?_, sum_nonneg fun i _ => log_nonneg (f i).1, ?_, ?_, ?_⟩
  · rw [Pi_Fl hv (by linarith), exp_sum]; congr 1; exact prod_congr rfl fun i _ => (exp_log (pos i)).symm
  · refine (sum_le_sum fun i _ => (f i).2.1).trans (le_of_eq ?_)
    rw [B4, mul_sum, sum_mul, sum_div]; exact sum_congr rfl fun i _ => by ring
  · refine (sum_le_sum fun i _ => (f i).2.2.1).trans (le_of_eq ?_)
    rw [B4, D6, mul_sum, mul_sum, sum_mul, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  · rw [exp_sum, prod_congr rfl fun i _ => exp_log (pos i)]
    have g (s : Finset (Fin n)) : 1 + ∑ i ∈ s, (Fl m (v i ^ 2 * t ^ 2) - 1) ≤ ∏ i ∈ s, Fl m (v i ^ 2 * t ^ 2) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [sum_insert hi, prod_insert hi]
        have a := sum_nonneg fun i (_ : i ∈ s) => sub_nonneg.2 (f i).1
        nlinarith [mul_le_mul_of_nonneg_left ih (pos i).le, mul_nonneg (sub_nonneg.2 (f i).1) a]
    have k := (sum_le_sum fun i _ => Fl_low h4 (w0 i) (f i).1).trans (le_sub_iff_add_le'.2 (g univ))
    refine le_trans (le_of_eq ?_) k
    rw [B4, D6, mul_sum, mul_sum, sum_mul, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring

end
end Every.Band.Dual.Sig
