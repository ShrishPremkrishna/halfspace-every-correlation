import Below.Small.Dom
import Below.Copy.Predict

/-! # The three integrals of the small range: `J_l`, `E M (U)`, the tail -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy MeasureTheory
open Every.Band.Dual (Hr)
open Every.Erasure.Wide (km km_nn km_quad kmult)
open OP (TI TI_one TI_zero)
open scoped Nat
noncomputable section

theorem jlSmall : JlSmall := by
  intro n v s hs h2 hB hv
  have h := dom_int (a := 0) (C := 1) (C' := 1) hs hB hv 0 (c := 0.045) (by norm_num) le_rfl zero_le_one (q := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => by simp) fun _ _ => le_rfl
  have e : ∫ t in Set.Ioi (0 : ℝ), km (t / Tw s) * exp (-(0.045 * mus v t)) * 1 = ∫ t in Set.Ioi (0 : ℝ), km (t / Tw s) * exp (-((1 - 0.91) * mus v t / 2)) := by
    congr 1; funext t; rw [mul_one, show -((1 - 0.91) * mus v t / 2) = -(0.045 * mus v t) by ring]
  rw [e, TI_zero] at h
  have p0 := pi_pos
  have g : √(π / (0.91 * 0.045)) ≤ 2.7885 * π := by
    rw [sqrt_le_left (by positivity)]
    rw [div_le_iff₀ (by norm_num)]; nlinarith [pi_gt_d4]
  have x := exp_small hs (c := 0.129 * 0.045) (by norm_num) 6
  have x2 : 2.77 / s * (exp (-(0.129 * 0.045 / s ^ 2)) * 1) ≤ 0.012 := by
    calc _ ≤ 2.77 / s * ((6 ! : ℝ) / (0.129 * 0.045) ^ 6 * s ^ (2 * 6) * 1) := by gcongr
      _ = 2.77 * (720 / (0.129 * 0.045) ^ 6) * s ^ 11 := by rw [show ((6 ! : ℕ) : ℝ) = 720 by norm_num [Nat.factorial]]; field_simp
      _ ≤ 2.77 * (720 / (0.129 * 0.045) ^ 6) * 0.02 ^ 11 := by gcongr
      _ ≤ _ := by norm_num
  rw [Jl, one_div, inv_mul_le_iff₀ p0]
  linarith [pi_gt_three]

theorem meanSmall : MeanSmall := by
  intro n v s hs h2 hB hv
  have p0 := pi_pos
  have q0 := sqrt_pos.2 hs
  have q2 : √s ^ 2 = s := sq_sqrt hs.le
  set a := π / (2 * √s) with ha
  have a0 : 0 < a := by positivity
  have a2 : a ^ 2 = π ^ 2 / (4 * s) := by rw [ha, div_pow, mul_pow, q2]; norm_num
  have a3 : 2.467 / s ≤ a ^ 2 := by 
    have p2 : 9.868 ≤ π ^ 2 := by nlinarith [pi_gt_d4]
    rw [a2, div_le_div_iff₀ hs (by positivity)]; linarith [mul_le_mul_of_nonneg_right p2 hs.le]
  have av : ∀ i, |v i| * a ≤ π / 2 := fun i => by
    have : |v i| ≤ √s := abs_le_sqrt (vsq_le hs hB i)
    calc |v i| * a ≤ √s * a := mul_le_mul_of_nonneg_right this a0.le
      _ = π / 2 := by rw [ha]; field_simp
  have h1 := EM_le kmult (Tw_pos hs) (c := π ^ 2 / 6) (fun s hs => km_quad hs) hv a0 av
  have h := dom_int (a := a) (C := 1 / a ^ 3) (C' := 1 / a ^ 2) hs hB hv 1 (c := 1 / 2) (by norm_num) a0.le (by positivity) (q := fun t => 1 / t ^ 2) (fun _ _ => by positivity)
    (fun t ht => by
      have t0 : 0 < t := a0.trans ht
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * a ^ 3 ≤ 1 * t ^ 3 := by gcongr
        _ = _ := by ring) fun t ht => one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ a0.le (le_of_lt ht) 2)
  have e : ∫ t in Set.Ioi a, km (t / Tw s) * exp (-(1 / 2 * mus v t)) * (1 / t ^ 2) = ∫ t in Set.Ioi a, km (t / Tw s) * exp (-(mus v t / 2)) / t ^ 2 := by
    congr 1; funext t; rw [show -(1 / 2 * mus v t) = -(mus v t / 2) by ring]; ring
  rw [e, TI_one (by norm_num)] at h
  have a1 : 11 ≤ a := by
    refine le_of_sq_le_sq (le_trans ?_ a3) a0.le
    rw [le_div_iff₀ hs]; linarith
  have x1 : 1 / a ^ 3 * (exp (-(0.91 * (1 / 2) * a ^ 2)) / (2 * (0.91 * (1 / 2)))) ≤ 0.0002 * s ^ 2 := by
    have g1 : exp (-(0.91 * (1 / 2) * a ^ 2)) ≤ 6 / 1.12 ^ 3 * s ^ 3 := by
      have k1 := Real.pow_div_factorial_le_exp (1.12 / s) (by positivity) 3
      have k2 : exp (-(0.91 * (1 / 2) * a ^ 2)) ≤ exp (-(1.12 / s)) := exp_le_exp.2 (by
        have : 1.12 / s ≤ 0.91 * (1 / 2) * (2.467 / s) := by rw [mul_div_assoc', div_le_div_iff_of_pos_right hs]; norm_num
        linarith)
      refine k2.trans ?_
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) k1
      rw [show ((3 ! : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]]; field_simp
    have g2 : 1 / a ^ 3 ≤ 1 / 11 ^ 3 := by gcongr
    calc _ ≤ 1 / 11 ^ 3 * (6 / 1.12 ^ 3 * s ^ 3 / (2 * (0.91 * (1 / 2)))) := by gcongr
      _ = 1 / 11 ^ 3 * (6 / 1.12 ^ 3 * s / (2 * (0.91 * (1 / 2)))) * s ^ 2 := by ring
      _ ≤ 1 / 11 ^ 3 * (6 / 1.12 ^ 3 * 0.02 / (2 * (0.91 * (1 / 2)))) * s ^ 2 := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have x2 : 2.77 / s * (exp (-(0.129 * (1 / 2) / s ^ 2)) * (1 / a ^ 2)) ≤ 0.0002 * s ^ 2 := by
    have x := exp_small hs (c := 0.129 * (1 / 2)) (by norm_num) 4
    have g : 1 / a ^ 2 ≤ s / 2.467 := by
      rw [one_div, ← inv_div]; exact inv_anti₀ (by positivity) a3
    calc _ ≤ 2.77 / s * ((4 ! : ℝ) / (0.129 * (1 / 2)) ^ 4 * s ^ (2 * 4) * (s / 2.467)) := by gcongr
      _ = 2.77 * (24 / (0.129 * (1 / 2)) ^ 4 / 2.467) * s ^ 6 * s ^ 2 := by rw [show ((4 ! : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]; field_simp
      _ ≤ 2.77 * (24 / (0.129 * (1 / 2)) ^ 4 / 2.467) * 0.02 ^ 6 * s ^ 2 := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have d6 : ∑ i, v i ^ 6 ≤ 0.02 * s ^ 2 := by
    calc _ ≤ ∑ i, 0.02 * v i ^ 4 := sum_le_sum fun i _ => by
          rw [show v i ^ 6 = v i ^ 2 * v i ^ 4 by ring]; exact mul_le_mul_of_nonneg_right ((vsq_le hs hB i).trans h2) (by positivity)
      _ = _ := by rw [← mul_sum, ← hB, B4]
  have k1 : k0 ≤ 0.798 := by
    rw [k0]; exact (sqrt_le_left (by norm_num)).2 (by rw [div_le_iff₀ p0]; linarith [pi_gt_d4])
  have k00 : 0 ≤ k0 := by rw [k0]; positivity
  have w : π ^ 2 / 6 / Tw s ^ 2 = 2.27 ^ 2 / 24 * s ^ 2 := by rw [Tw]; field_simp; norm_num
  have K : 2 / π ≤ 0.64 := by rw [div_le_iff₀ p0]; linarith [pi_gt_d4]
  have m1 : k0 * (2.27 ^ 2 / 24 * s ^ 2 + s ^ 2 / 12 + 0.105 * (0.02 * s ^ 2)) ≤ 0.798 * (2.27 ^ 2 / 24 * s ^ 2 + s ^ 2 / 12 + 0.105 * (0.02 * s ^ 2)) := by gcongr
  have m2 := mul_le_mul_of_nonneg_left d6 k00
  have m3 : 2 / π * (∫ t in Set.Ioi a, km (t / Tw s) * exp (-(mus v t / 2)) / t ^ 2) ≤ 0.64 * (0.0004 * s ^ 2) :=
    mul_le_mul K (by linarith) (setIntegral_nonneg measurableSet_Ioi fun t _ => div_nonneg (mul_nonneg (km_nn _) (exp_pos _).le) (sq_nonneg t)) (by norm_num)
  rw [w, hB] at h1
  rw [hB]
  refine h1.trans ?_
  nlinarith [sq_nonneg s]

theorem tailSmall : TailSmall := by
  intro n v s hs h2 hB hv c
  have R0 := Rw_pos hs
  have p0 := pi_pos
  have h1 := tail_norm kmult (Tw_pos hs) R0 (τ := 1 / 2) (by norm_num) (by norm_num) v
  have h := dom_int (a := Rw s) (C := s) (C' := 1) hs hB hv 1 (c := 1 / 4) (by norm_num) R0.le zero_le_one (q := fun t => 1 / t) (fun t ht => by have : 0 < t := R0.trans ht; positivity)
    (fun t ht => by
      have t0 : 0 < t := R0.trans ht
      have := pow_le_pow_left₀ R0.le (le_of_lt ht) 2
      rw [Rw_sq hs, div_le_iff₀ hs] at this
      rw [div_le_iff₀ t0]; linarith) fun t ht => by
      have r1 : 1 ≤ Rw s := by rw [Rw, one_le_div (sqrt_pos.2 hs)]; exact sqrt_le_one.2 (by linarith)
      have : 1 ≤ t := r1.trans (le_of_lt ht)
      rw [div_le_one (by linarith)]; exact this
  have e : ∫ t in Set.Ioi (Rw s), km (t / Tw s) * exp (-(1 / 4 * mus v t)) * (1 / t) = ∫ t in Set.Ioi (Rw s), km (t / Tw s) * (exp (-((1 - 1 / 2) * mus v t / 2)) / t) := by
    congr 1; funext t; rw [show -((1 - 1 / 2) * mus v t / 2) = -(1 / 4 * mus v t) by ring]; ring
  rw [e, TI_one (by norm_num), Rw_sq hs] at h
  set I := ∫ t in Set.Ioi (Rw s), km (t / Tw s) * (exp (-((1 - 1 / 2) * mus v t / 2)) / t) with hI
  have I0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (km_nn _) (div_nonneg (exp_pos _).le (R0.trans ht).le)
  have x1 : exp (-(0.91 * (1 / 4) * (1 / s))) ≤ 0.00002 := by
    have g : exp (-(0.91 * (1 / 4) * (1 / s))) ≤ exp (-11) := exp_le_exp.2 (by
      have : 50 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
      linarith)
    have g2 : exp (-11) = exp (-1) ^ 11 := by rw [← exp_natCast_mul]; norm_num
    refine g.trans ?_
    rw [g2]
    calc _ ≤ (0.36788 : ℝ) ^ 11 := by gcongr; linarith [exp_neg_one_lt_d9]
      _ ≤ _ := by norm_num
  have x2 : 2.77 / s * (exp (-(0.129 * (1 / 4) / s ^ 2)) * 1) ≤ 0.00005 * s := by
    have x := exp_small hs (c := 0.129 * (1 / 4)) (by norm_num) 6
    calc _ ≤ 2.77 / s * ((6 ! : ℝ) / (0.129 * (1 / 4)) ^ 6 * s ^ (2 * 6) * 1) := by gcongr
      _ = 2.77 * (720 / (0.129 * (1 / 4)) ^ 6) * s ^ 10 * s := by rw [show ((6 ! : ℕ) : ℝ) = 720 by norm_num [Nat.factorial]]; field_simp
      _ ≤ 2.77 * (720 / (0.129 * (1 / 4)) ^ 6) * 0.02 ^ 10 * s := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have x3 : s * (exp (-(0.91 * (1 / 4) * (1 / s))) / (2 * (0.91 * (1 / 4)))) ≤ 0.00005 * s := by
    calc _ ≤ s * (0.00002 / (2 * (0.91 * (1 / 4)))) := by gcongr
      _ = 0.00002 / (2 * (0.91 * (1 / 4))) * s := by ring
      _ ≤ _ := by gcongr; norm_num
  have K : 2 / π ≤ 0.64 := by rw [div_le_iff₀ p0]; linarith [pi_gt_d4]
  have J : 2 / π * I ≤ 0.64 * (0.0001 * s) := mul_le_mul K (by linarith) I0 (by norm_num)
  have J2 := pow_le_pow_left₀ (by positivity) J 2
  calc _ ≤ 2 * ∑ S : Finset (Fin n), (1 / 2 : ℝ) ^ S.card * (VM km (Tw s) v S - V0 km (Tw s) (Rw s) v S) ^ 2 := by
        rw [mul_sum]
        refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (Mid n c)) fun S _ _ => by positivity)
        have hc := (mem_filter.1 hS).2.1
        rw [← V0_all, ← mul_assoc]
        refine le_of_eq ?_
        congr 1
        obtain ⟨c, hc⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by omega⟩
        rw [hc, Nat.add_sub_cancel, pow_succ]; ring
    _ ≤ 2 * (0.64 * (0.0001 * s)) ^ 2 := by linarith
    _ ≤ _ := by rw [hB]; nlinarith [sq_nonneg s]

end
end Every.Band.Small
