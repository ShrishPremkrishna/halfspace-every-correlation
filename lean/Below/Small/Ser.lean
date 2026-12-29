import Below.Small.CoefS

/-! # The value of the series `C_∅` is the product of the cosines over its Gaussian -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy Every.Band.Dual
open scoped PowerSeries Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- The series converges absolutely at `y` with the value `a`. -/
def Evl (p : ℝ⟦X⟧) (y a : ℝ) : Prop := Summable (fun i => ‖PowerSeries.coeff i p * y ^ i‖) ∧ ∑' i, PowerSeries.coeff i p * y ^ i = a

theorem Evl.mul {p q : ℝ⟦X⟧} {y a b : ℝ} (h : Evl p y a) (h' : Evl q y b) : Evl (p * q) y (a * b) := by
  have e : ∀ i, PowerSeries.coeff i (p * q) * y ^ i = ∑ x ∈ antidiagonal i, (PowerSeries.coeff x.1 p * y ^ x.1) * (PowerSeries.coeff x.2 q * y ^ x.2) := fun i => by
    rw [PowerSeries.coeff_mul, sum_mul]
    exact sum_congr rfl fun x hx => by rw [← HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]; ring
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun i => PowerSeries.coeff i p * y ^ i) (g := fun i => PowerSeries.coeff i q * y ^ i) h.1 h'.1
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun i => PowerSeries.coeff i p * y ^ i) (g := fun i => PowerSeries.coeff i q * y ^ i) h.1 h'.1
  refine ⟨h1.congr fun i => by rw [e i], (tsum_congr e).trans (h2.symm.trans ?_)⟩
  rw [h.2, h'.2]

theorem Evl.one (y : ℝ) : Evl 1 y 1 := by
  have h : ∀ i, i ≠ 0 → PowerSeries.coeff i (1 : ℝ⟦X⟧) * y ^ i = 0 := fun i hi => by rw [PowerSeries.coeff_one, ite_eq_right hi, zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun i hi => by rw [h i (by simpa using hi), norm_zero], ?_⟩
  rw [tsum_eq_single 0 h]; simp

theorem Evl.prod {ι : Type*} (s : Finset ι) {p : ι → ℝ⟦X⟧} {y : ℝ} {a : ι → ℝ} (h : ∀ i, Evl (p i) y (a i)) : Evl (∏ i ∈ s, p i) y (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact Evl.one y
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi]; exact (h i).mul ih

theorem Evl.resc {p : ℝ⟦X⟧} {y a b : ℝ} (h : Evl p (b * y) a) : Evl (PowerSeries.rescale b p) y a := by
  have e : ∀ i, PowerSeries.coeff i (PowerSeries.rescale b p) * y ^ i = PowerSeries.coeff i p * (b * y) ^ i := fun i => by rw [PowerSeries.coeff_rescale, mul_pow]; ring
  unfold Evl; simp only [e]; exact h

theorem evl_exp (y : ℝ) : Evl (PowerSeries.exp ℝ) y (exp y) := by
  have e : ∀ i, PowerSeries.coeff i (PowerSeries.exp ℝ) * y ^ i = y ^ i / (i ! : ℝ) := fun i => by rw [PowerSeries.coeff_exp]; simp; ring
  unfold Evl; simp only [e]
  exact ⟨(Real.summable_pow_div_factorial y).norm, by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]⟩

theorem evl_F {w : ℝ} (hw : 0 ≤ w) : Evl F0s w (Fl 1 w) := by
  have h1 : Evl (PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ)) w (exp (w / 2)) := by
    refine Evl.resc ?_; rw [show 1 / 2 * w = w / 2 by ring]; exact evl_exp _
  have e : ∀ i, PowerSeries.coeff i (PowerSeries.mk fun i => (-1) ^ i / ((2 * i)! : ℝ)) * w ^ i = (-1) ^ i * √w ^ (2 * i) / ((2 * i)! : ℝ) := fun i => by
    rw [PowerSeries.coeff_mk, pow_mul, sq_sqrt hw]; ring
  have h2 : Evl (PowerSeries.mk fun i => (-1) ^ i / ((2 * i)! : ℝ)) w (cos √w) := by
    unfold Evl; simp only [e]
    exact ⟨(Real.hasSum_cos √w).summable.norm, (Real.hasSum_cos √w).tsum_eq⟩
  have := h1.mul h2
  rw [F0s, Fl, one_mul, div_one, sub_sub_cancel]; exact this

/-- `C_∅ (t²) = Π (t) e^(t²/2)`. -/
theorem evl_C (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : Evl (Cs v ∅) (t ^ 2) (exp (t ^ 2 / 2) * ∏ i, cos (t * v i)) := by
  have h := Evl.prod univ (p := fun i => PowerSeries.rescale (v i ^ 2) F0s) (y := t ^ 2) (a := fun i => Fl 1 (v i ^ 2 * t ^ 2)) fun i => (evl_F (by positivity)).resc
  have e1 : Cs v ∅ = ∏ i, PowerSeries.rescale (v i ^ 2) F0s := by rw [Cs]; simp
  have e2 : ∏ i, Fl 1 (v i ^ 2 * t ^ 2) = exp (t ^ 2 / 2) * ∏ i, cos (t * v i) := by
    have : ∀ i, Fl 1 (v i ^ 2 * t ^ 2) = exp (v i ^ 2 * t ^ 2 / 2) * cos (t * v i) := fun i => by
      rw [Fl, one_mul, div_one, sub_sub_cancel, ← mul_pow, sqrt_sq_eq_abs, cos_abs, mul_comm (v i)]
    simp only [this]
    rw [prod_mul_distrib, ← exp_sum]; congr 2; rw [← sum_div, ← sum_mul, hv, one_mul]
  rw [e1, ← e2]; exact h

/-- The error of the partial sum, up to `s t² = 1`. -/
theorem cen_err (hs : 0 < s) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (hh : 3 ≤ h) {t : ℝ} (ht : s * t ^ 2 ≤ 1) :
    |exp (t ^ 2 / 2) * ∏ i, cos (t * v i) - ∑ i ∈ range h, PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i| ≤
      (s * t ^ 2) ^ h * (0.033 - ∑ i ∈ Ico 3 h, |PowerSeries.coeff i (Cs v ∅)| * (1 / s) ^ i) := by
  obtain ⟨h1, h2⟩ := evl_C hv t
  have h3 := h1.of_norm.hasSum.tendsto_sum_nat
  rw [h2] at h3
  have x0 : 0 ≤ s * t ^ 2 := by positivity
  refine le_of_tendsto ((h3.sub_const _).abs) (Filter.eventually_atTop.2 ⟨h, fun N hN => ?_⟩)
  rw [← sum_range_add_sum_Ico _ hN, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∀ i ∈ Ico h N, |PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i| ≤ (s * t ^ 2) ^ h * (|PowerSeries.coeff i (Cs v ∅)| * (1 / s) ^ i) := fun i hi => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2) ^ i)]
    have e : (t ^ 2) ^ i = (s * t ^ 2) ^ i * (1 / s) ^ i := by rw [← mul_pow]; congr 1; field_simp
    have := pow_le_pow_of_le_one x0 ht (mem_Ico.1 hi).1
    rw [e]
    calc _ ≤ |PowerSeries.coeff i (Cs v ∅)| * ((s * t ^ 2) ^ h * (1 / s) ^ i) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum h4).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := cS_tail hs hB hvs N
  rw [← sum_Ico_consecutive _ hh hN] at this; linarith

end
end Every.Band.Small
