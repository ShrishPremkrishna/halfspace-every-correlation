import Below.Small.Pow
import Band.Dual.Norms.Factors

/-! # The coefficients of `C_S`: exact in the orders one and two, bounded in all orders; the value of the series -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
open scoped PowerSeries Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- `a_S`, `b'_S`. -/
def aS (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, v i ^ 2
def bS (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, v i ^ 4

theorem aS_nonneg (v : Fin n → ℝ) (S : Finset (Fin n)) : 0 ≤ aS v S := sum_nonneg fun _ _ => sq_nonneg _
theorem bS_nonneg (v : Fin n → ℝ) (S : Finset (Fin n)) : 0 ≤ bS v S := sum_nonneg fun _ _ => by positivity

theorem cS012 (v : Fin n → ℝ) (S : Finset (Fin n)) : PowerSeries.coeff 0 (Cs v S) = 1 ∧ PowerSeries.coeff 1 (Cs v S) = aS v S / 3 ∧
    PowerSeries.coeff 2 (Cs v S) = aS v S ^ 2 / 18 + 7 * bS v S / 90 - B4 v / 12 := by
  have h := coef_prod univ (fun i => PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s)) fun i _ => by
    rw [PowerSeries.coeff_rescale]; split_ifs
    · rw [cT0]; simp
    · rw [cF0]; simp
  have e1 : ∀ i, PowerSeries.coeff 1 (PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s)) = if i ∈ S then v i ^ 2 / 3 else 0 := fun i => by
    rw [PowerSeries.coeff_rescale]; split_ifs
    · rw [cT1]; ring
    · rw [cF1]; ring
  have e2 : ∀ i, PowerSeries.coeff 2 (PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s)) = if i ∈ S then v i ^ 4 / 20 else -v i ^ 4 / 12 := fun i => by
    rw [PowerSeries.coeff_rescale]; split_ifs
    · rw [cT2]; ring
    · rw [cF2]; ring
  have e3 : ∑ i, (if i ∈ S then v i ^ 2 / 3 else 0) = aS v S / 3 := by rw [sum_ite_mem, univ_inter, aS, sum_div]
  have e4 : ∀ i, (if i ∈ S then v i ^ 4 / 20 else -v i ^ 4 / 12) - (if i ∈ S then v i ^ 2 / 3 else 0) ^ 2 / 2 = (if i ∈ S then 7 * v i ^ 4 / 90 else 0) - v i ^ 4 / 12 := fun i => by
    split_ifs <;> ring
  simp only [e1, e2, e3, e4] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  rw [sum_sub_distrib, sum_ite_mem, univ_inter, bS, B4, mul_sum, sum_div, sum_div]; ring

/-- The product that bounds all the coefficients. -/
def PS (v : Fin n → ℝ) (s : ℝ) (S : Finset (Fin n)) : ℝ := ∏ i ∈ S, (1 + 0.4 * (v i ^ 2 / s))

theorem one_le_PS (hs : 0 < s) (S : Finset (Fin n)) : 1 ≤ PS v s S :=
  one_le_prod₀ fun i _ => by have : 0 ≤ v i ^ 2 / s := by positivity
                             linarith

theorem nuC (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∀ i, v i ^ 2 ≤ s) (S : Finset (Fin n)) {N : ℕ} (hN : 0 < N) :
    nu N (Cs v S) (1 / s) ≤ exp 0.11 * PS v s S := by
  have x0 : ∀ i, 0 ≤ v i ^ 2 / s := fun i => by positivity
  have x1 : ∀ i, v i ^ 2 / s ≤ 1 := fun i => (div_le_one hs).2 (hv i)
  refine (nu_prod univ _ hN (by positivity)).trans ?_
  have h : ∀ i ∈ (univ : Finset (Fin n)), nu N (PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s)) (1 / s) ≤
      exp (0.11 * (v i ^ 2 / s) ^ 2) * (if i ∈ S then 1 + 0.4 * (v i ^ 2 / s) else 1) := fun i _ => by
    rw [nu_rescale N _ (sq_nonneg _), mul_one_div]
    split_ifs
    · refine (nuT N (x0 i) (x1 i)).trans (le_mul_of_one_le_left (by linarith [x0 i]) (one_le_exp (by positivity)))
    · rw [mul_one]; refine (nuF N (x0 i) (x1 i)).trans ?_
      linarith [add_one_le_exp (0.11 * (v i ^ 2 / s) ^ 2)]
  refine (prod_le_prod₀ (fun i _ => nu_nonneg N _ (by positivity)) h).trans (le_of_eq ?_)
  rw [prod_mul_distrib, ← exp_sum, ← mul_sum, prod_ite_mem, univ_inter, PS]
  congr 3
  have : ∑ i, (v i ^ 2 / s) ^ 2 = B4 v / s ^ 2 := by rw [B4, sum_div]; exact sum_congr rfl fun i _ => by rw [div_pow]; ring
  rw [this, hB, div_self (by positivity), mul_one]

/-- All the coefficients. -/
theorem cS_le (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∀ i, v i ^ 2 ≤ s) (S : Finset (Fin n)) {h : ℕ} (hh : 1 ≤ h) :
    |PowerSeries.coeff h (Cs v S)| ≤ s ^ h * (exp 0.11 * PS v s S - 1) := by
  have h1 := nuC hs hB hv S (N := h + 1) (by omega)
  have h2 : ∑ i ∈ {0, h}, |PowerSeries.coeff i (Cs v S)| * (1 / s) ^ i ≤ nu (h + 1) (Cs v S) (1 / s) :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_insert, mem_singleton] at hi; exact mem_range.2 (by omega)) fun _ _ _ => by positivity
  rw [sum_pair (by omega), (cS012 v S).1] at h2
  norm_num at h2
  have h3 : |PowerSeries.coeff h (Cs v S)| * (s ^ h)⁻¹ ≤ exp 0.11 * PS v s S - 1 := by norm_num at h1 ⊢; linarith
  rwa [← div_eq_mul_inv, div_le_iff₀' (by positivity)] at h3

/-- The tail of `C_∅` from the order three. -/
theorem cS_tail (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∀ i, v i ^ 2 ≤ s) (N : ℕ) :
    ∑ i ∈ Ico 3 N, |PowerSeries.coeff i (Cs v ∅)| * (1 / s) ^ i ≤ 0.033 := by
  have h1 := nuC hs hB hv ∅ (N := N + 3) (by omega)
  rw [nu, range_eq_Ico, ← sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ N + 3), ← range_eq_Ico, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    (cS012 v ∅).1, (cS012 v ∅).2.1, (cS012 v ∅).2.2, aS, bS, sum_empty, sum_empty, hB, PS, prod_empty] at h1
  have h2 : ∑ i ∈ Ico 3 N, |PowerSeries.coeff i (Cs v ∅)| * (1 / s) ^ i ≤ ∑ i ∈ Ico 3 (N + 3), |PowerSeries.coeff i (Cs v ∅)| * (1 / s) ^ i :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun _ _ _ => by positivity
  have e : |(0 : ℝ) ^ 2 / 18 + 7 * 0 / 90 - s ^ 2 / 12| * (1 / s) ^ 2 = 1 / 12 := by
    rw [show (0 : ℝ) ^ 2 / 18 + 7 * 0 / 90 - s ^ 2 / 12 = -(s ^ 2 / 12) by ring, abs_neg, abs_of_nonneg (by positivity)]; field_simp
  have h3 : exp 0.11 ≤ 1.11629 := by
    have := Real.exp_bound' (x := 0.11) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this; linarith
  rw [e] at h1; norm_num at h1 h2 h3 ⊢; linarith

end
end Every.Band.Small
