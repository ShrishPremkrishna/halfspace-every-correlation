import Band.Seven.Cells4
import Band.Basic
import Wide.Mean
import Wide.StarMom

/-! # The product of the cosines from above, with the sixth power: `e^{-t²/2} - Π(t) ≥ e^{-t²/2} (P - P²/2)` up to `π/(2m)`, `P = B t⁴/12 + D t⁶/45` -/
namespace Every.Band
open Real Finset MeasureTheory Every.Erasure Every.Analytic
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

lemma tan_six {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : cos y * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15) ≤ sin y := by
  have hs : ∀ y, 0 ≤ y → y ≤ π / 2 → 0 ≤ sin y := fun y a b => sin_nonneg_of_nonneg_of_le_pi a (by linarith)
  have p := le_of_deriv_nonneg (f := fun y => sin y * (1 + y ^ 2 / 3 + 2 * y ^ 4 / 15) - cos y * (y + 2 * y ^ 3 / 3))
    (f' := fun y => (sin y - cos y * (y + y ^ 3 / 3)) * (5 * y / 3) + cos y * (y ^ 4 * (5 / 9 + 2 / 15)) + sin y * (18 / 15 * y ^ 3 - 5 * y / 3 * 0)) (b := π / 2)
    (fun y => by
      have h := ((hasDerivAt_sin y).mul ((((hasDerivAt_pow 2 y).div_const 3).const_add 1).add (((hasDerivAt_pow 4 y).const_mul 2).div_const 15))).sub
        ((hasDerivAt_cos y).mul ((hasDerivAt_id y).add (((hasDerivAt_pow 3 y).const_mul 2).div_const 3)))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => by
        have := hs y a b
        have h2 : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b
        have h3 := mul_nonneg (sub_nonneg.2 (tan_quartic a b)) (show 0 ≤ 5 * y / 3 by positivity)
        have h4 : 0 ≤ cos y * (y ^ 4 * (5 / 9 + 2 / 15)) := by positivity
        have h5 : 0 ≤ sin y * (18 / 15 * y ^ 3 - 5 * y / 3 * 0) := by rw [mul_zero, sub_zero]; positivity
        linarith)
  have q := le_of_deriv_nonneg (f := fun y => sin y - cos y * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15))
    (f' := fun y => y * (sin y * (1 + y ^ 2 / 3 + 2 * y ^ 4 / 15) - cos y * (y + 2 * y ^ 3 / 3))) (b := π / 2)
    (fun y => by
      have h := (hasDerivAt_sin y).sub
        ((hasDerivAt_cos y).mul (((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 3)).add (((hasDerivAt_pow 5 y).const_mul 2).div_const 15)))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg a (p y a b)) y h0 h1
  linarith

theorem cos_le_six {y : ℝ} (h : |y| ≤ π / 2) : cos y ≤ exp (-(y ^ 2 / 2 + y ^ 4 / 12 + y ^ 6 / 45)) := by
  have q := le_of_deriv_nonneg (f := fun y => 1 - cos y * exp (y ^ 2 / 2 + y ^ 4 / 12 + y ^ 6 / 45))
    (f' := fun y => (sin y - cos y * (y + y ^ 3 / 3 + 2 * y ^ 5 / 15)) * exp (y ^ 2 / 2 + y ^ 4 / 12 + y ^ 6 / 45)) (b := π / 2)
    (fun y => by
      have h := ((hasDerivAt_cos y).mul
        ((((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 12)).add ((hasDerivAt_pow 6 y).div_const 45)).exp).const_sub 1
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun y a b => mul_nonneg (by linarith [tan_six a b]) (exp_pos _).le)
      |y| (abs_nonneg y) h
  rw [cos_abs, sq_abs, show |y| ^ 4 = y ^ 4 from Even.pow_abs (by decide) y, show |y| ^ 6 = y ^ 6 from Even.pow_abs (by decide) y] at q
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  linarith

/-- `P`, with the sums of the fourth and sixth powers. -/
def PB (B D t : ℝ) : ℝ := B * t ^ 4 / 12 + D * t ^ 6 / 45

theorem prod_le_six (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (h : ∀ i, |t * v i| ≤ π / 2) :
    ∏ i, cos (t * v i) ≤ exp (-(t ^ 2 / 2)) * exp (-PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t) := by
  refine (prod_le_prod₀ (fun i _ => cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 (h i)).1 (abs_le.1 (h i)).2) fun i _ => cos_le_six (h i)).trans_eq ?_
  rw [← exp_sum, ← exp_add]; congr 1
  have e : ∀ i, -((t * v i) ^ 2 / 2 + (t * v i) ^ 4 / 12 + (t * v i) ^ 6 / 45) = -t ^ 2 / 2 * v i ^ 2 + -t ^ 4 / 12 * v i ^ 4 + -t ^ 6 / 45 * v i ^ 6 := fun i => by ring
  simp only [e, sum_add_distrib, ← mul_sum, hv, PB]; ring

theorem exp_quad {P : ℝ} (hP : 0 ≤ P) : exp (-P) ≤ 1 - (P - P ^ 2 / 2) := by
  have := Wide.exp_neg_alt 3 hP
  simp [sum_range_succ] at this; norm_num at this; linarith

/-- The part beyond the first cell of the largest coordinate. -/
def Tl (m : ℝ) (v : Fin n → ℝ) (t : ℝ) : ℝ := (Set.Ioi (π / (2 * m))).indicator (fun t => ∑ i, v i ^ 2 * bump |v i| t) t

theorem Tl_nonneg (m : ℝ) (v : Fin n → ℝ) (t : ℝ) : 0 ≤ Tl m v t :=
  Set.indicator_nonneg (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (bump_nonneg _ _)) _

theorem low_all (hv : ∑ i, v i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) {t : ℝ} (ht : 0 < t) :
    exp (-(t ^ 2 / 2)) * (PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t - PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t ^ 2 / 2) - Tl m v t ≤ exp (-(t ^ 2 / 2)) - ∏ i, cos (t * v i) := by
  have hP : 0 ≤ PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t := by unfold PB; positivity
  have N0 := exp_pos (-(t ^ 2 / 2))
  by_cases h1 : t ∈ Set.Ioi (π / (2 * m))
  · rw [Tl, Set.indicator_of_mem h1]
    have h2 := (abs_le.1 (prod_far hv t)).2
    have h3 : PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t - PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg (PB (∑ i, v i ^ 4) (∑ i, v i ^ 6) t - 1)]
    have := mul_le_mul_of_nonneg_left h3 N0.le
    linarith
  · rw [Tl, Set.indicator_of_notMem h1, sub_zero]
    have h2 : t * m ≤ π / 2 := by
      have : t ≤ π / (2 * m) := not_lt.1 h1
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h3 := prod_le_six hv (t := t) fun i => by
      rw [abs_mul, abs_of_pos ht]; exact (mul_le_mul_of_nonneg_left (h i) ht.le).trans h2
    have := mul_le_mul_of_nonneg_left (exp_quad hP) N0.le
    linarith

end
end Every.Band
