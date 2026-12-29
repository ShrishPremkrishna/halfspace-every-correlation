import Band.Interfaces
import Cube.Fourier1d

/-! # The product of cosines up to `2/√B` (rates .33 and .156) -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {t : ℝ}

theorem cos_086 (x : ℝ) : |cos x| ≤ exp (-x ^ 2 / 2 + 0.086 * x ^ 4) := by
  wlog h0 : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rwa [cos_neg, neg_sq, Even.neg_pow (by decide)] at this
  have x4 : 0 ≤ x ^ 4 := by positivity
  rcases le_total x (π / 2) with h | h
  · rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩)]
    exact (cos_le_quartic' (by rwa [abs_of_nonneg h0])).trans (exp_le_exp.2 (by linarith))
  rcases le_total 2.42 x with h1 | h1
  · refine (abs_cos_le_one x).trans (one_le_exp ?_)
    have h2 : 5.85 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 0.086 * x ^ 2 - 0.5 by linarith)]
  · have p1 := pi_gt_d4
    have p2 := pi_lt_d4
    have e : |cos x| = cos (π - x) := by
      rw [cos_pi_sub, abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h (by linarith))]
    rw [e]
    refine (cos_le_quartic' (y := π - x) (by rw [abs_of_nonneg (by linarith)]; linarith)).trans (exp_le_exp.2 ?_)
    have h3 : 0 ≤ (π - x) ^ 4 := by positivity
    have h4 : 0 ≤ (x - 2.09) ^ 2 * (x ^ 2 + 2 * 2.09 * x + 3 * 2.09 ^ 2) := by positivity
    nlinarith

theorem prod_086 (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : |∏ i, cos (t * v i)| ≤ exp (-t ^ 2 / 2 + 0.086 * B4 v * t ^ 4) := by
  rw [abs_prod]
  refine (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => cos_086 (t * v i)).trans (le_of_eq ?_)
  rw [← exp_sum]; congr 1
  have e : ∀ i, -(t * v i) ^ 2 / 2 + 0.086 * (t * v i) ^ 4 = -t ^ 2 / 2 * v i ^ 2 + 0.086 * t ^ 4 * v i ^ 4 := fun i => by ring
  simp only [e]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv, B4]; ring

/-- `B t² ≤ 1.96` gives the rate `.33`, `B t² ≤ 4` the rate `.156`. -/
theorem prod_rate (hv : ∑ i, v i ^ 2 = 1) {q c : ℝ} (h : B4 v * t ^ 2 ≤ q) (hc : c ≤ 1 / 2 - 0.086 * q) :
    |∏ i, cos (t * v i)| ≤ exp (-(c * t ^ 2)) := by
  refine (prod_086 hv t).trans (exp_le_exp.2 ?_)
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  linarith

end
end Every.Band
