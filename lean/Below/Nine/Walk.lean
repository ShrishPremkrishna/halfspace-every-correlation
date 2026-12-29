import Cube.Moment
import Cube.Cube
import Erasure.Setup

/-! # `E |S_n| = n (w_{n-1} + w_n)` for the sum of `n` signs, `π w_k = ∫_0^π cos^k` -/
namespace Every.Nine
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ}

/-- `w_k`. -/
def wk (k : ℕ) : ℝ := (∫ z in (0 : ℝ)..π, cos z ^ k) / π

theorem wk_zero : wk 0 = 1 := by simp [wk]
theorem wk_one : wk 1 = 0 := by simp [wk]
theorem wk_step (k : ℕ) : wk (k + 2) = (k + 1) / (k + 2) * wk k := by
  rw [wk, wk, integral_cos_pow]; simp; ring

/-- The step at an integer. -/
theorem step_int (m : ℤ) : (Real.sign ((m : ℝ) + 1) - Real.sign ((m : ℝ) - 1)) / 2 = (∫ z in (0 : ℝ)..π, (1 + cos z) * cos (z * m)) / π := by
  have c : ∀ k : ℤ, (∫ z in (0 : ℝ)..π, cos (z * k)) = if k = 0 then π else 0 := fun k => by
    split_ifs with h
    · simp [h]
    · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h
      rw [intervalIntegral.integral_comp_mul_right (fun x => cos x) hk, integral_cos, zero_mul, sin_zero, mul_comm π, sin_int_mul_pi]; simp
  have ic : ∀ k : ℤ, IntervalIntegrable (fun z : ℝ => cos (z * k)) volume 0 π := fun k => (by fun_prop : Continuous fun z : ℝ => cos (z * k)).intervalIntegrable _ _
  have e : (∫ z in (0 : ℝ)..π, (1 + cos z) * cos (z * m)) = (if m = 0 then π else 0) + 1 / 2 * ((if m + 1 = 0 then π else 0) + if m - 1 = 0 then π else 0) := by
    rw [← c m, ← c (m + 1), ← c (m - 1), ← intervalIntegral.integral_add (ic _) (ic _), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ic _) (((ic _).add (ic _)).const_mul _)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    push_cast
    rw [show z * ((m : ℝ) + 1) = z * m + z by ring, show z * ((m : ℝ) - 1) = z * m - z by ring, cos_add, cos_sub]; ring
  rw [e]
  rcases lt_trichotomy m 0 with h | h | h
  · rcases (show m ≤ -2 ∨ m = -1 by omega) with h | h
    · have hm : (m : ℝ) ≤ -2 := by exact_mod_cast h
      rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · subst h; rw [Real.sign_of_neg (show ((-1 : ℤ) : ℝ) - 1 < 0 by norm_num)]; norm_num
  · subst h; rw [Real.sign_of_pos (by norm_num), Real.sign_of_neg (by norm_num)]; norm_num
  · rcases (show 2 ≤ m ∨ m = 1 by omega) with h | h
    · have hm : (2 : ℝ) ≤ m := by exact_mod_cast h
      rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · subst h; rw [Real.sign_of_pos (show (0 : ℝ) < ((1 : ℤ) : ℝ) + 1 by norm_num)]; norm_num

theorem sign_mul_abs (t : ℝ) : |t| = Real.sign t * t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h]; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- The sum of `n` signs. -/
def Sg (x : Cube n) : ℝ := lin (fun _ => 1) x

theorem one_sign (i : Fin (n + 1)) : (Ex fun x : Cube (n + 1) => Real.sign (Sg x) * sg (x i)) = wk n + wk (n + 1) := by
  set o : Fin (n + 1) → ℝ := fun j => if j = i then 0 else 1 with ho
  have s : ∀ x : Cube (n + 1), Sg x = lin o x + sg (x i) := fun x => by
    rw [Sg, lin, lin, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => o j * sg (x j)) (mem_univ i)]
    have : ∑ j ∈ univ.erase i, o j * sg (x j) = ∑ j ∈ univ.erase i, 1 * sg (x j) := sum_congr rfl fun j hj => by rw [ho]; simp only; rw [ite_eq_right (mem_erase.1 hj).1]
    rw [this, ho]; simp
  have fr : ∀ x, lin o (fl i x) = lin o x := fun x => by rw [lin_fl, ho]; simp
  have f1 : ∀ x : Cube (n + 1), Real.sign (Sg x) * sg (x i) + Real.sign (Sg (fl i x)) * sg (fl i x i) = Real.sign (lin o x + 1) - Real.sign (lin o x - 1) := fun x => by
    rw [s, s, fr, sg_fl, ite_eq_left rfl]
    rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp only [sg, h, ite_true, Bool.false_eq_true, ite_false]
    · rw [← sub_eq_add_neg]; ring
    · rw [neg_neg, ← sub_eq_add_neg]; ring
  have int : ∀ x : Cube (n + 1), ∃ m : ℤ, lin o x = m := fun x => by
    refine ⟨∑ j, if j = i then 0 else if x j then 1 else -1, ?_⟩
    rw [lin]; push_cast; refine sum_congr rfl fun j _ => ?_
    rw [ho]; simp only [sg]; split_ifs <;> simp
  have h2 := Ex_equiv (fl i) fun x => Real.sign (Sg x) * sg (x i)
  have h3 : 2 * (Ex fun x : Cube (n + 1) => Real.sign (Sg x) * sg (x i)) = 2 * Ex fun x : Cube (n + 1) => (∫ z in (0 : ℝ)..π, (1 + cos z) * cos (z * lin o x)) / π := by
    rw [two_mul]; nth_rw 2 [← h2]
    rw [← Ex_add, ← Ex_mul_left]
    refine Ex_congr fun x => ?_
    rw [f1]; obtain ⟨m, hm⟩ := int x
    rw [hm, ← step_int]; ring
  have h4 : (Ex fun x : Cube (n + 1) => (∫ z in (0 : ℝ)..π, (1 + cos z) * cos (z * lin o x)) / π) = (∫ z in (0 : ℝ)..π, (1 + cos z) * cos z ^ n) / π := by
    have ii : ∀ x : Cube (n + 1), IntervalIntegrable (fun z : ℝ => (1 + cos z) * cos (z * lin o x)) volume 0 π := fun x => (by fun_prop : Continuous fun z : ℝ => (1 + cos z) * cos (z * lin o x)).intervalIntegrable _ _
    rw [Ex_div]; congr 1
    rw [Ex, ← intervalIntegral.integral_finsetSum fun x _ => ii x, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [← mul_sum, mul_div_assoc]; congr 1
    have h := Ex_cos (z • o) 0
    simp only [add_zero, cos_zero, one_mul, lin_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [Ex] at h; rw [h, ← mul_prod_erase univ _ (mem_univ i)]
    have : ∏ j ∈ univ.erase i, cos (z * o j) = ∏ j ∈ univ.erase i, cos z := prod_congr rfl fun j hj => by rw [ho]; simp only; rw [ite_eq_right (mem_erase.1 hj).1, mul_one]
    rw [this, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel, ho]; simp
  have h5 : (∫ z in (0 : ℝ)..π, (1 + cos z) * cos z ^ n) / π = wk n + wk (n + 1) := by
    rw [wk, wk, ← add_div, ← intervalIntegral.integral_add ((by fun_prop : Continuous fun z : ℝ => cos z ^ n).intervalIntegrable _ _) ((by fun_prop : Continuous fun z : ℝ => cos z ^ (n + 1)).intervalIntegrable _ _)]
    congr 1; exact intervalIntegral.integral_congr fun z _ => by ring
  rw [h4, h5] at h3; linarith

/-- `E |S_{n+1}|`. -/
theorem mean_Sg (n : ℕ) : (Ex fun x : Cube (n + 1) => |Sg x|) = (n + 1) * (wk n + wk (n + 1)) := by
  have e : ∀ x : Cube (n + 1), |Sg x| = ∑ i, Real.sign (Sg x) * sg (x i) := fun x => by
    rw [sign_mul_abs, ← mul_sum]; congr 1; rw [Sg, lin]; exact sum_congr rfl fun i _ => one_mul _
  rw [Ex_congr e, Ex_sum, sum_congr rfl fun i _ => one_sign i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The same as an integral. -/
theorem walk_int (n : ℕ) : IntegrableOn (fun z : ℝ => (1 - cos z ^ (n + 1)) / z ^ 2) (Set.Ioi 0) ∧
    2 / π * ∫ z in Set.Ioi (0 : ℝ), (1 - cos z ^ (n + 1)) / z ^ 2 = (n + 1) * (wk n + wk (n + 1)) := by
  have h1 := moment_eq (fun _ : Fin (n + 1) => (1 : ℝ)) 0
  have h2 := moment_integrable (fun _ : Fin (n + 1) => (1 : ℝ)) 0
  simp only [add_zero, mul_zero, cos_zero, one_mul, mul_one, prod_const, card_univ, Fintype.card_fin] at h1 h2
  exact ⟨h2, by rw [← h1]; exact mean_Sg n⟩
end
end Every.Nine
