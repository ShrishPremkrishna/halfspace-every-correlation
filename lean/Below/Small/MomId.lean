import Below.Small.Ser
import Below.Small.Uniq
import Band.Seven.Abs

/-! # The mean of the Taylor remainder of the cosine, compared with the signed Gaussian of every order

With `c_k = [y^k] C_∅`: `E R_{h+1} (t U) = ∑_{k ≤ h+1} (-1)^k c_k t^{2k} G_{h+1-k} (t) ± (Π (t) - e^{-t²/2} ∑_{k ≤ h+1} c_k t^{2k})`. -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy Noise
open Polynomial (C X degreeLT)
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- `[y^k] C_∅ (y)`. -/
def cc (v : Fin n → ℝ) (k : ℕ) : ℝ := PowerSeries.coeff k (Cs v ∅)

theorem cc0 (v : Fin n → ℝ) : cc v 0 = 1 := (cS012 v ∅).1
theorem cc1 (v : Fin n → ℝ) : cc v 1 = 0 := by rw [cc, (cS012 v ∅).2.1]; simp [aS]
theorem cc2 (v : Fin n → ℝ) : cc v 2 = -(B4 v / 12) := by rw [cc, (cS012 v ∅).2.2]; simp [aS, bS]

theorem GR_le (m : ℕ) (t : ℝ) : GR m t ≤ (t ^ 2 / 2) ^ m / (m ! : ℝ) := by
  have := GR_nonneg (m + 1) t; rw [GR_succ] at this; linarith

/-- The Taylor polynomial of the signed Gaussian. -/
def PD (v : Fin n → ℝ) (h : ℕ) : Polynomial ℝ := ∑ k ∈ range (h + 2), ∑ i ∈ range (h + 1 - k), C (cc v k * ((-1 / 2) ^ i / (i ! : ℝ))) * X ^ (k + i)
def PM (v : Fin n → ℝ) (h : ℕ) : Polynomial ℝ := ∑ i ∈ range (h + 1), C ((-1) ^ i * (Ex fun x => lin v x ^ (2 * i)) / ((2 * i)! : ℝ)) * X ^ i

theorem mon_mem {N m : ℕ} (h : m < N) (a : ℝ) : C a * X ^ m ∈ degreeLT ℝ N :=
  Polynomial.mem_degreeLT.2 ((Polynomial.degree_C_mul_X_pow_le m a).trans_lt (by exact_mod_cast h))

theorem PM_eval (v : Fin n → ℝ) (h : ℕ) (t : ℝ) : (PM v h).eval (t ^ 2) = Ex fun x => Wide.Cp (h + 1) (t * lin v x) := by
  have e : (fun x => Wide.Cp (h + 1) (t * lin v x)) = fun x => ∑ i ∈ range (h + 1), ((-1) ^ i * t ^ (2 * i) / ((2 * i)! : ℝ)) * lin v x ^ (2 * i) := by
    funext x; rw [Wide.Cp]; exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
  rw [e, Ex_sum, PM, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [Ex_mul_left]; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; rw [← pow_mul]; ring

theorem PD_eval (v : Fin n → ℝ) (h : ℕ) (t : ℝ) : (PD v h).eval (t ^ 2) =
    exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k - ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k * ((-1) ^ (h + 1 - k) * GR (h + 1 - k) t) := by
  rw [mul_sum, ← sum_sub_distrib, PD, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  have e : (-1 : ℝ) ^ (h + 1 - k) * GR (h + 1 - k) t = exp (-(t ^ 2 / 2)) - ∑ i ∈ range (h + 1 - k), (-(t ^ 2 / 2)) ^ i / (i ! : ℝ) := by
    rw [GR, ← mul_assoc, ← mul_pow]; norm_num
  rw [e, Polynomial.eval_finsetSum, mul_sub, mul_comm (exp _), sub_sub_cancel, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [pow_add, show -(t ^ 2 / 2) = -1 / 2 * t ^ 2 by ring, mul_pow]; ring

theorem PM_eq (hs : 0 < s) (s1 : s ≤ 1) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (hh : 1 ≤ h) : PM v h = PD v h := by
  refine sub_eq_zero.1 (poly_zero (h + 1) _ ((Ex fun x => lin v x ^ (2 * (h + 1)) / ((2 * (h + 1))! : ℝ)) + 0.033 + ∑ k ∈ range (h + 2), |cc v k|) ?_ fun y y0 y1 => ?_)
  · refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i hi => mon_mem (mem_range.1 hi) _) (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun i hi => mon_mem ?_ _)
    have := mem_range.1 hi; omega
  obtain ⟨t, ht⟩ : ∃ t, t = √y := ⟨_, rfl⟩
  have t2 : t ^ 2 = y := by rw [ht, sq_sqrt y0.le]
  have N0 := exp_pos (-(t ^ 2 / 2))
  have N1 : exp (-(t ^ 2 / 2)) ≤ 1 := exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  -- the cosines
  have b1 : |(PM v h).eval y - ∏ i, cos (t * v i)| ≤ (Ex fun x => lin v x ^ (2 * (h + 1)) / ((2 * (h + 1))! : ℝ)) * y ^ (h + 1) := by
    rw [← t2, PM_eval, ← Ex_cosP, ← Ex_sub, ← Ex_mul_right]
    refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
    have h1 := RC_nonneg h (t * lin v x)
    have h2 := RC_le h (t * lin v x)
    have h3 : |Wide.Cp (h + 1) (t * lin v x) - cos (t * lin v x)| = RC (h + 1) (t * lin v x) := by
      rw [← abs_of_nonneg h1, RC, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
    rw [h3]; refine h2.trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]; ring
  -- the series
  have b2 : |∏ i, cos (t * v i) - exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k| ≤ 0.033 * y ^ (h + 1) := by
    have h1 := cen_err hs hB hvs hv (h := h + 2) (by omega) (t := t) (by rw [t2]; nlinarith)
    have h2 : 0 ≤ ∑ i ∈ Ico 3 (h + 2), |PowerSeries.coeff i (Cs v ∅)| * (1 / s) ^ i := sum_nonneg fun _ _ => by positivity
    have e : ∏ i, cos (t * v i) - exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k =
        exp (-(t ^ 2 / 2)) * (exp (t ^ 2 / 2) * ∏ i, cos (t * v i) - ∑ i ∈ range (h + 2), PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i) := by
      rw [mul_sub, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]; rfl
    rw [e, abs_mul, abs_of_pos N0]
    have h3 : (s * t ^ 2) ^ (h + 2) ≤ y ^ (h + 1) := by
      rw [t2]
      calc (s * y) ^ (h + 2) ≤ (1 * y) ^ (h + 2) := by gcongr
        _ = y ^ (h + 1) * y := by rw [one_mul, ← pow_succ]
        _ ≤ y ^ (h + 1) := mul_le_of_le_one_right (by positivity) y1
    calc _ ≤ 1 * ((s * t ^ 2) ^ (h + 2) * 0.033) := by
          refine mul_le_mul N1 (h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  have b3 : |exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k - (PD v h).eval y| ≤ (∑ k ∈ range (h + 2), |cc v k|) * y ^ (h + 1) := by
    rw [← t2, PD_eval, sub_sub_cancel, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk' : k ≤ h + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [abs_mul, abs_mul, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (GR_nonneg _ _), abs_of_nonneg (by positivity : 0 ≤ (t ^ 2) ^ k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc (t ^ 2) ^ k * GR (h + 1 - k) t ≤ (t ^ 2) ^ k * (t ^ 2) ^ (h + 1 - k) := by
          refine mul_le_mul_of_nonneg_left ((GR_le _ t).trans ?_) (by positivity)
          refine (div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _))).trans (pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg t]) _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [Polynomial.eval_sub]
  have := abs_add_three ((PM v h).eval y - ∏ i, cos (t * v i)) (∏ i, cos (t * v i) - exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k)
    (exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k - (PD v h).eval y)
  rw [show (PM v h).eval y - ∏ i, cos (t * v i) + (∏ i, cos (t * v i) - exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k) +
    (exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k - (PD v h).eval y) = (PM v h).eval y - (PD v h).eval y by ring] at this
  rw [add_mul, add_mul]; linarith

/-- What is left of the product after the signed Gaussian. -/
def Er (v : Fin n → ℝ) (h : ℕ) (t : ℝ) : ℝ := ∏ i, cos (t * v i) - exp (-(t ^ 2 / 2)) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k

theorem RC_id (hs : 0 < s) (s1 : s ≤ 1) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (hh : 1 ≤ h) (t : ℝ) :
    (Ex fun x => RC (h + 1) (t * lin v x)) = (∑ k ∈ range (h + 2), (-1) ^ k * cc v k * ((t ^ 2) ^ k * GR (h + 1 - k) t)) + (-1) ^ (h + 1) * Er v h t := by
  have h1 : (Ex fun x => RC (h + 1) (t * lin v x)) = (-1) ^ (h + 1) * (∏ i, cos (t * v i) - (PM v h).eval (t ^ 2)) := by
    rw [PM_eval, ← Ex_cosP, ← Ex_sub, ← Ex_mul_left]; rfl
  have h2 : ∑ k ∈ range (h + 2), (-1) ^ k * cc v k * ((t ^ 2) ^ k * GR (h + 1 - k) t) =
      (-1) ^ (h + 1) * ∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k * ((-1) ^ (h + 1 - k) * GR (h + 1 - k) t) := by
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ h + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have : (-1 : ℝ) ^ (h + 1) * (-1) ^ (h + 1 - k) = (-1) ^ k := by
      rw [← pow_add, show h + 1 + (h + 1 - k) = k + 2 * (h + 1 - k) by omega, pow_add, pow_mul]; norm_num
    rw [← this]; ring
  rw [h1, h2, PM_eq hs s1 hB hvs hv hh, PD_eval, Er]; ring

end
end Every.Band.Small
