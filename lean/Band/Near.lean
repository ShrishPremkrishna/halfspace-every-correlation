import Band.Mult
import Wide.Mean

/-! # The product of cosines against the Gaussian, times the multiplier: pointwise -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {t w R : ℝ}
open Every.Need (gam)

theorem prod_upper (hv : ∑ i, v i ^ 2 = 1) (h : ∀ i, |t * v i| ≤ π / 2) :
    ∏ i, cos (t * v i) ≤ exp (-t ^ 2 / 2) * (1 - B4 v * t ^ 4 / 12 + (B4 v * t ^ 4 / 12) ^ 2 / 2) := by
  have h1 : ∏ i, cos (t * v i) ≤ ∏ i, exp (-(t * v i) ^ 2 / 2 - (t * v i) ^ 4 / 12) :=
    prod_le_prod₀ (fun i _ => cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 (h i)).1], (abs_le.1 (h i)).2⟩) fun i _ => cos_le_quartic' (h i)
  have h2 : ∏ i, exp (-(t * v i) ^ 2 / 2 - (t * v i) ^ 4 / 12) = exp (-t ^ 2 / 2) * exp (-(B4 v * t ^ 4 / 12)) := by
    rw [← exp_sum, ← exp_add]; congr 1
    have e : ∀ i, -(t * v i) ^ 2 / 2 - (t * v i) ^ 4 / 12 = -t ^ 2 / 2 * v i ^ 2 - t ^ 4 / 12 * v i ^ 4 := fun i => by ring
    simp only [e]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hv, B4]; ring
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have ha : 0 ≤ B4 v * t ^ 4 / 12 := by have := B4_nonneg v; positivity
  generalize B4 v * t ^ 4 / 12 = a at *
  have h3 := quadratic_le_exp_of_nonneg ha
  have h4 : 1 ≤ (1 - a + a ^ 2 / 2) * exp a := by
    have : 0 ≤ 1 - a + a ^ 2 / 2 := by nlinarith [sq_nonneg (a - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h3 this, sq_nonneg (a ^ 2)]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; exact h4

/-- `w = 1/σ`. Up to `R` every angle is at most `π/2`, and `R w ≥ 1.5`. -/
theorem near_point (hv : ∑ i, v i ^ 2 = 1) {s : ℝ} (hs : ∀ i, v i ^ 2 ≤ s) (s0 : 0 ≤ s) (hw : 0 < w) (hR : ∀ t, 0 < t → t ≤ R → ∀ i, |t * v i| ≤ π / 2)
    (hRw : 1.5 ≤ w * R) (ht : 0 < t) :
    (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) * gam (w * t) ≤
      B4 v / 12 * (t ^ 4 * exp (-t ^ 2 / 2) * gam (w * t)) + 0.035 * s * B4 v * (t ^ 6 * exp (-t ^ 2 / 2) * max 0 (1 - (w * t / 1.5) ^ 2))
      + B4 v ^ 2 / 864 * (t ^ 8 * exp (-t ^ 2 / 2)) + (if R < t then |∏ i, cos (t * v i)| * |gam (w * t)| else 0) := by
  have hz : 0 < w * t := by positivity
  have hB := B4_nonneg v
  have g1 := gam_le hz.le
  have g2 := gam_ge hz.le
  have N0 := exp_pos (-t ^ 2 / 2)
  set N := exp (-t ^ 2 / 2)
  set g := gam (w * t)
  set P := ∏ i, cos (t * v i)
  set M := max 0 (1 - (w * t / 1.5) ^ 2)
  have M0 : 0 ≤ M := le_max_left _ _
  have a0 : 0 ≤ B4 v * t ^ 4 / 12 := by positivity
  have c0 : 0 ≤ 0.035 * s * B4 v * t ^ 6 := by positivity
  have r2 : 0 ≤ 0.035 * s * B4 v * (t ^ 6 * N * M) := by positivity
  have r3 : 0 ≤ B4 v ^ 2 / 864 * (t ^ 8 * N) := by positivity
  split_ifs with h
  · have hg : g ≤ 0 := gam_nonpos (hRw.trans (by nlinarith))
    have h1 : -P * g ≤ |P| * |g| := by rw [← abs_mul, neg_mul]; exact neg_le_abs _
    have h2 : 0 ≤ N * -g * (1 - B4 v * t ^ 4 / 12 + (B4 v * t ^ 4 / 12) ^ 2 / 2) :=
      mul_nonneg (mul_nonneg N0.le (by linarith)) (by nlinarith [sq_nonneg (B4 v * t ^ 4 / 12 - 1)])
    have h3 : 0 ≤ N * (B4 v * t ^ 4 / 12) ^ 2 / 2 * (1 / 3 + g) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · have hh := hR t ht (not_lt.1 h)
    have u := prod_near' hv hs hh
    have l := prod_upper hv hh
    change N - P ≤ _ at u
    change P ≤ _ at l
    rw [add_zero]
    rcases le_total 0 g with hg | hg
    · have h1 := mul_le_mul_of_nonneg_right u hg
      have h2 := mul_le_mul_of_nonneg_left g1 (mul_nonneg c0 N0.le)
      nlinarith
    · have h1 := mul_le_mul_of_nonpos_right (show N * (B4 v * t ^ 4 / 12 - (B4 v * t ^ 4 / 12) ^ 2 / 2) ≤ N - P by linarith) hg
      have h3 : 0 ≤ N * (B4 v * t ^ 4 / 12) ^ 2 / 2 * (1 / 3 + g) := mul_nonneg (by positivity) (by linarith)
      nlinarith

end
end Every.Band
