import Below.Small.ScalC
import Below.Small.Nums

/-! # The errors summed over the levels -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure Every.Band.Copy
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- `∑_{h ≥ 3} (2h-1)(2h-3) 3^{-h} = 3/2`. -/
theorem three_half {N : ℕ} (hN : 3 ≤ N) : ∑ h ∈ Ico 3 N, ((2 * h - 1) * (2 * h - 3) : ℝ) * (1 / 3) ^ h ≤ 3 / 2 := by
  have : ∑ h ∈ Ico 3 N, ((2 * h - 1) * (2 * h - 3) : ℝ) * (1 / 3) ^ h = 3 / 2 - (6 * N ^ 2 - 6 * N + 9 / 2) * (1 / 3) ^ N := by
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih => rw [sum_Ico_succ_top hN, ih, pow_succ]; push_cast; ring
  rw [this]
  have : (0 : ℝ) ≤ (6 * N ^ 2 - 6 * N + 9 / 2) * (1 / 3) ^ N := mul_nonneg (by nlinarith [sq_nonneg ((N : ℝ) - 1)]) (by positivity)
  linarith

/-- Splitting the orders one and two, and interchanging the two sums. -/
theorem swap (F : ℕ → ℕ → ℝ) {N : ℕ} : ∑ M ∈ Ico 3 N, ∑ h ∈ Icc 1 M, F M h =
    ∑ M ∈ Ico 3 N, F M 1 + ∑ M ∈ Ico 3 N, F M 2 + ∑ h ∈ Ico 3 N, ∑ M ∈ Ico h N, F M h := by
  rw [Finset.sum_Ico_Ico_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun M hM => ?_
  have h3 := (mem_Ico.1 hM).1
  rw [← Ico_succ_right_eq_Icc, Nat.succ_eq_succ, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega), ← add_assoc]

/-- The moments. -/
theorem sum1 {N : ℕ} (hN : 3 ≤ N) (hs : 0 < s) : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * er1 s M ≤ 2 * (2 / π) * (0.058 * s ^ 3) * 1.971 := by
  have e : ∀ M ∈ Ico 3 N, (1 / 4 : ℝ) ^ M * er1 s M = 2 * (2 / π) * (0.058 * s ^ 3) * ∑ h ∈ Icc 1 M, (1 / 4) ^ M * Wm M h * (1 / dbl (h - 2)) := fun M _ => by
    rw [er1, mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun h _ => by ring
  rw [sum_congr rfl e, ← mul_sum, swap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a1 := phi1 hN
  have a2 := phi2 hN
  have a3 : ∑ h ∈ Ico 3 N, ∑ M ∈ Ico h N, (1 / 4) ^ M * Wm M h * (1 / dbl (h - 2)) ≤ 1.1548 * (3 / 2) := by
    refine (sum_le_sum fun h hh => ?_).trans ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (three_half hN) (by norm_num)))
    have h3 := (mem_Ico.1 hh).1
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
    have d := dbl_pos j
    rw [← sum_mul, Nat.add_sub_cancel, mul_one_div, div_le_iff₀ d]
    refine (phi_all (j + 2) N).trans (le_of_eq ?_)
    rw [dbl, dbl]; push_cast; ring
  simp only [show (1 : ℕ) - 2 = 0 by rfl, dbl, div_one, mul_one] at a3 ⊢
  linarith

/-- The disagreement, from bounds of its moments. -/
theorem sum2 {f : Cube n → ℝ} {x : ℝ} (H : Setup f v s x) {N : ℕ} (hN : 3 ≤ N) {α d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 0.06) (h1 : AM f v 1 ≤ α)
    (hh : ∀ h, 3 ≤ h → AM f v h ≤ 2 * (d ^ (2 * h + 1) * dbl (h + 1))) :
    ∑ M ∈ Ico 3 N, (1 / 4) ^ M * er2 f v M ≤ 2 * k0 * (0.0412 / 6 * α + 0.09 * d ^ 7) := by
  have k00 : 0 < k0 := by unfold k0; positivity
  have A := H.AM_nonneg
  have e : ∀ M ∈ Ico 3 N, (1 / 4 : ℝ) ^ M * er2 f v M = 2 * k0 * ∑ h ∈ Icc 1 M, (1 / 4) ^ M * Wm M h * (if Odd h then AM f v h / ((2 * h + 1)! : ℝ) else 0) := fun M _ => by
    rw [er2, mul_left_comm, mul_sum, sum_filter]; congr 1; exact sum_congr rfl fun h _ => by split_ifs <;> ring
  rw [sum_congr rfl e, ← mul_sum, swap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a1 : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * Wm M 1 * (if Odd 1 then AM f v 1 / ((2 * 1 + 1)! : ℝ) else 0) ≤ 0.0412 / 6 * α := by
    rw [← sum_mul, ite_eq_left odd_one]
    have : AM f v 1 / ((2 * 1 + 1)! : ℝ) ≤ α / 6 := by norm_num [Nat.factorial]; linarith
    refine (mul_le_mul (phi1 hN) this (div_nonneg (A 1) (by positivity)) (by norm_num)).trans (le_of_eq (by ring))
  have a2 : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * Wm M 2 * (if Odd 2 then AM f v 2 / ((2 * 2 + 1)! : ℝ) else 0) = 0 :=
    sum_eq_zero fun M _ => by rw [ite_eq_right (by decide), mul_zero]
  have a3 : ∑ h ∈ Ico 3 N, ∑ M ∈ Ico h N, (1 / 4) ^ M * Wm M h * (if Odd h then AM f v h / ((2 * h + 1)! : ℝ) else 0) ≤ 0.09 * d ^ 7 := by
    have b : ∀ h ∈ Ico 3 N, ∑ M ∈ Ico h N, (1 / 4) ^ M * Wm M h * (if Odd h then AM f v h / ((2 * h + 1)! : ℝ) else 0) ≤ 2.3096 / 27 * d ^ 7 * (0.0012) ^ (h - 3) := fun h hh' => by
      have h3 := (mem_Ico.1 hh').1
      rw [← sum_mul]
      have c1 : (if Odd h then AM f v h / ((2 * h + 1)! : ℝ) else 0) ≤ 2 * (d ^ (2 * h + 1) * dbl (h + 1)) / ((2 * h + 1)! : ℝ) := by
        split_ifs
        · exact div_le_div_of_nonneg_right (hh h h3) (by positivity)
        · have := dbl_pos (h + 1); positivity
      have c0 : 0 ≤ (if Odd h then AM f v h / ((2 * h + 1)! : ℝ) else 0) := by
        split_ifs
        · exact div_nonneg (A h) (by positivity)
        · exact le_rfl
      refine (mul_le_mul (phi_all h N) c1 c0 (by have := dbl_pos h; positivity)).trans ?_
      -- `(2h-1)!! (2h+1)!! ≤ (2h+1)!`
      have c2 : ∀ h, dbl h * dbl (h + 1) ≤ ((2 * h + 1)! : ℝ) := fun h => by
        induction h with
        | zero => simp [dbl]
        | succ h ih =>
          rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, dbl, dbl]
          have i0 : (0 : ℝ) ≤ h := by positivity
          have := dbl_pos h; have := dbl_pos (h + 1)
          rw [dbl] at ih
          push_cast
          calc (2 * (h : ℝ) + 1) * dbl h * ((2 * (h + 1) + 1) * ((2 * h + 1) * dbl h)) = (2 * h + 1) * (2 * h + 3) * (dbl h * ((2 * h + 1) * dbl h)) := by ring
            _ ≤ (2 * h + 2) * (2 * h + 3) * ((2 * h + 1)! : ℝ) := by gcongr; linarith
            _ = _ := by ring
      have f0 : (0 : ℝ) < ((2 * h + 1)! : ℝ) := by positivity
      have e1 : dbl h * (1 / 3) ^ h * 1.1548 * (2 * (d ^ (2 * h + 1) * dbl (h + 1)) / ((2 * h + 1)! : ℝ)) = 2.3096 * ((1 / 3) ^ h * d ^ (2 * h + 1)) * (dbl h * dbl (h + 1) / ((2 * h + 1)! : ℝ)) := by ring
      have e2 : (1 / 3 : ℝ) ^ h * d ^ (2 * h + 1) = 1 / 27 * d ^ 7 * (d ^ 2 / 3) ^ (h - 3) := by
        obtain ⟨j, rfl⟩ : ∃ j, h = j + 3 := ⟨h - 3, by omega⟩
        rw [Nat.add_sub_cancel, show 2 * (j + 3) + 1 = 2 * j + 7 by ring, pow_add, pow_add, show d ^ 2 / 3 = 1 / 3 * d ^ 2 by ring, mul_pow, pow_mul]; ring
      rw [e1, e2]
      have c3 : (d ^ 2 / 3) ^ (h - 3) ≤ (0.0012 : ℝ) ^ (h - 3) := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      calc _ ≤ 2.3096 * (1 / 27 * d ^ 7 * (0.0012 : ℝ) ^ (h - 3)) * 1 := by
            refine mul_le_mul (by gcongr) ((div_le_one f0).2 (c2 h)) (by have := dbl_pos h; have := dbl_pos (h + 1); positivity) (by positivity)
        _ = _ := by ring
    refine (sum_le_sum b).trans ?_
    rw [← mul_sum, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have g := sum_geo (u := fun i => (0.0012 : ℝ) ^ i) (r := 0.0012) (fun i => by positivity) (by norm_num) (by norm_num) (fun i => by rw [pow_succ]; linarith) (N - 3)
    refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
    have : 0 ≤ d ^ 7 := by positivity
    norm_num; linarith
  rw [a2]; linarith

end
end Every.Band.Small
