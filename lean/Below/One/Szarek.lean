import Cube.Cube

/-! # Szarek's inequality -/

namespace Every

open Real Finset

variable {n : ℕ}

theorem third_moment (v : Fin n → ℝ) (h : dot v v = 1) : Ex (fun x => |lin v x| ^ 3) ≤ 2 * Ex (fun x => |lin v x|) := by
  have h1 : ∀ x, ∑ i, (|lin v x| - |lin v (fl i x)|) ≤ 2 * |lin v x| := fun x => by
    have : ∀ i, |lin v x| - |lin v (fl i x)| ≤ 2 * (Real.sign (lin v x) * (v i * sg (x i))) := fun i => by
      rw [lin_fl]
      rcases lt_trichotomy (lin v x) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; linarith [neg_abs_le (lin v x - 2 * (v i * sg (x i)))]
      · simp [h]; positivity
      · rw [Real.sign_of_pos h, abs_of_pos h]; linarith [le_abs_self (lin v x - 2 * (v i * sg (x i)))]
    refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [← mul_sum, ← mul_sum]
    change 2 * (Real.sign (lin v x) * lin v x) = _
    rcases lt_trichotomy (lin v x) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have h2 : Ex (fun x => lin v x ^ 2 * ∑ i, (|lin v x| - |lin v (fl i x)|)) ≤ 2 * Ex fun x => |lin v x| ^ 3 := by
    rw [← Ex_mul_left]
    refine Ex_mono fun x => (mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)).trans (le_of_eq ?_)
    rw [← sq_abs]; ring
  have h3 : Ex (fun x => lin v x ^ 2 * ∑ i, (|lin v x| - |lin v (fl i x)|)) = 4 * Ex (fun x => |lin v x| ^ 3) - 4 * Ex fun x => |lin v x| := by
    simp only [mul_sum, Ex_sum]
    have h4 : ∀ i, Ex (fun x => lin v x ^ 2 * (|lin v x| - |lin v (fl i x)|)) = Ex fun x => |lin v x| * (lin v x ^ 2 - lin v (fl i x) ^ 2) := fun i => by
      have h5 := Ex_equiv (fl i) fun x => lin v (fl i x) ^ 2 * |lin v x|
      have h6 : ∀ x, fl i (fl i x) = x := (fl i).left_inv
      simp only [h6] at h5
      simp only [mul_sub, Ex_sub, h5]
      congr 1 <;> exact Ex_congr fun x => mul_comm _ _
    rw [sum_congr rfl fun i _ => h4 i, ← Ex_sum, ← Ex_mul_left, ← Ex_mul_left, ← Ex_sub]
    refine Ex_congr fun x => ?_
    rw [← mul_sum]
    have h5 : ∑ i, (lin v x ^ 2 - lin v (fl i x) ^ 2) = 4 * lin v x ^ 2 - 4 := by
      have h6 : ∀ i, lin v x ^ 2 - lin v (fl i x) ^ 2 = 4 * lin v x * (v i * sg (x i)) - 4 * (v i * v i) := fun i => by
        rw [lin_fl]; have := sg_mul_self (x i); linear_combination (-4 * v i ^ 2) * this
      rw [sum_congr rfl fun i _ => h6 i, sum_sub_distrib, ← mul_sum, ← mul_sum]
      change 4 * lin v x * lin v x - 4 * dot v v = _
      rw [h]; ring
    rw [h5, ← sq_abs]; ring
  linarith

/-- `E |S| (|S| - √2)² ≤ 4 (E |S| - 1 / √2)`. -/
theorem szarek_excess (v : Fin n → ℝ) (h : dot v v = 1) :
    Ex (fun x => |lin v x| * (|lin v x| - √2) ^ 2) ≤ 4 * (Ex (fun x => |lin v x|) - 1 / √2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : ∀ x, |lin v x| * (|lin v x| - √2) ^ 2 = |lin v x| ^ 3 - 2 * √2 * lin v x ^ 2 + 2 * |lin v x| := fun x => by
    rw [← sq_abs (lin v x)]; linear_combination |lin v x| * h2
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_sq, h]
  have h3 : 4 * (1 / √2) = 2 * √2 := by field_simp; linarith
  linarith [third_moment v h]

theorem szarek_unit {v : Fin n → ℝ} (h : ∑ i, v i ^ 2 = 1) : 1 / √2 ≤ Ex fun x => |lin v x| := by
  have h1 : dot v v = 1 := by rw [← h]; exact sum_congr rfl fun i _ => by ring
  linarith [(Ex_nonneg fun x => by positivity).trans (szarek_excess v h1)]

end Every
