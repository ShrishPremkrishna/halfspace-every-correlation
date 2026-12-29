import Below.Small.ScalA

/-! # Three series in the degree with the weights `4^{-l} a_{2l+1}` -/
namespace Every.Band.Small
open Real Finset Every.Erasure
open scoped Nat
noncomputable section

/-- `t^(k-1) a_k`, `k = 2 l + 1`, without the factor `K`. -/
def gl (l : ℕ) : ℝ := (1 / 4) ^ l * (dbl l / ((2 * l + 1) * (2 ^ l * (l ! : ℝ))))
theorem gl_pos (l : ℕ) : 0 < gl l := by have := dbl_pos l; unfold gl; positivity
theorem gl_eq (l : ℕ) : (1 / 4) ^ l * aj (2 * l + 1) = 2 / π * gl l := by rw [aj_dbl, gl]; ring
theorem gl_step (l : ℕ) : gl (l + 1) ≤ 1 / 4 * gl l := by
  have h := gl_pos l
  have e : gl (l + 1) = 1 / 4 * gl l * ((2 * l + 1) ^ 2 / ((2 * l + 2) * (2 * l + 3))) := by
    have : (l ! : ℝ) ≠ 0 := by positivity
    rw [gl, gl, dbl, Nat.factorial_succ, pow_succ, pow_succ]; push_cast
    rw [show (2 : ℝ) * (l + 1) + 1 = 2 * l + 3 by ring]; field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by positivity)]; nlinarith [show (0 : ℝ) ≤ l by positivity]

/-- A series with a geometric tail from `L` on. -/
theorem series_le {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (L : ℕ) (h : ∀ i, L ≤ i → u (i + 1) ≤ r * u i) (N : ℕ) :
    ∑ i ∈ range N, u i ≤ ∑ i ∈ range L, u i + u L / (1 - r) := by
  have h3 : ∑ i ∈ range N, u i ≤ ∑ i ∈ range (L + N), u i := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => hu i
  have h2 := sum_geo (u := fun i => u (L + i)) (r := r) (fun i => hu _) r0 r1 (fun i => h (L + i) (by omega)) N
  rw [sum_range_add] at h3
  simp only [add_zero] at h2; linarith

theorem gl_val : gl 0 = 1 ∧ gl 1 = 1 / 24 ∧ gl 2 = 3 / 640 ∧ gl 3 = 5 / 7168 ∧ gl 4 = 35 / 294912 ∧ gl 5 = 63 / 2883584 ∧ gl 6 = 231 / 54525952 ∧ gl 7 = 143 / 167772160 ∧ gl 8 = 6435 / 36507222016 := by
  simp only [gl, dbl]; norm_num [Nat.factorial]

theorem num1 (N : ℕ) : ∑ l ∈ range N, gl l * ((2 * l + 1) ^ 2 * (2 * l)) ≤ 1.5402 := by
  have h := series_le (u := fun l => gl l * ((2 * l + 1) ^ 2 * (2 * l))) (r := 1 / 2) (fun i => mul_nonneg (gl_pos i).le (by positivity)) (by norm_num) (by norm_num) 8 (fun i hi => ?_) N
  · obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := gl_val
    refine h.trans ?_
    simp only [sum_range_succ, sum_range_zero, g0, g1, g2, g3, g4, g5, g6, g7, g8]; norm_num
  · have i8 : (8 : ℝ) ≤ i := by exact_mod_cast hi
    have := mul_le_mul (gl_step i) (show ((2 * (i + 1 : ℕ) + 1) ^ 2 * (2 * (i + 1 : ℕ)) : ℝ) ≤ 2 * ((2 * i + 1) ^ 2 * (2 * i)) by
      push_cast; nlinarith [mul_nonneg (sub_nonneg.2 i8) (sub_nonneg.2 i8), mul_nonneg (mul_nonneg (sub_nonneg.2 i8) (sub_nonneg.2 i8)) (sub_nonneg.2 i8)]) (by positivity) (by have := gl_pos i; positivity)
    refine this.trans (le_of_eq ?_); ring

theorem num2 (N : ℕ) : ∑ l ∈ range N, gl l * ((2 * l + 1) ^ 2 * (2 * l) * (2 * l - 1)) ≤ 4.112 := by
  have h := series_le (u := fun l => gl l * ((2 * l + 1) ^ 2 * (2 * l) * (2 * l - 1))) (r := 1 / 2) (fun i => mul_nonneg (gl_pos i).le ?_) (by norm_num) (by norm_num) 8 (fun i hi => ?_) N
  · obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := gl_val
    refine h.trans ?_
    simp only [sum_range_succ, sum_range_zero, g0, g1, g2, g3, g4, g5, g6, g7, g8]; norm_num
  · rcases i with _ | i
    · simp
    · push_cast; have : (0 : ℝ) ≤ 2 * (i + 1) - 1 := by linarith [show (0 : ℝ) ≤ i by positivity]
      positivity
  · obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, (i : ℝ) = 8 + x ∧ 0 ≤ x := ⟨i - 8, by ring, sub_nonneg.2 (by exact_mod_cast hi)⟩
    have := mul_le_mul (gl_step i) (show ((2 * (i + 1 : ℕ) + 1) ^ 2 * (2 * (i + 1 : ℕ)) * (2 * (i + 1 : ℕ) - 1) : ℝ) ≤ 2 * ((2 * i + 1) ^ 2 * (2 * i) * (2 * i - 1)) by
      push_cast; rw [hx]; have := pow_nonneg x0 2; have := pow_nonneg x0 3; have := pow_nonneg x0 4; nlinarith) (by push_cast; rw [hx]; exact mul_nonneg (by positivity) (by linarith)) (by have := gl_pos i; positivity)
    refine this.trans (le_of_eq ?_); ring

theorem num3 (N : ℕ) : ∑ l ∈ range N, gl l * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5)) ≤ 21.556 := by
  have h := series_le (u := fun l => gl l * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5))) (r := 1 / 2) (fun i => mul_nonneg (gl_pos i).le (by positivity)) (by norm_num) (by norm_num) 8 (fun i hi => ?_) N
  · obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := gl_val
    refine h.trans ?_
    simp only [sum_range_succ, sum_range_zero, g0, g1, g2, g3, g4, g5, g6, g7, g8]; norm_num
  · obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, (i : ℝ) = 8 + x ∧ 0 ≤ x := ⟨i - 8, by ring, sub_nonneg.2 (by exact_mod_cast hi)⟩
    have := mul_le_mul (gl_step i) (show ((2 * (i + 1 : ℕ) + 1) * (2 * (i + 1 : ℕ) + 3) * (2 * (i + 1 : ℕ) + 5) : ℝ) ≤ 2 * ((2 * i + 1) * (2 * i + 3) * (2 * i + 5)) by
      push_cast; rw [hx]; have := pow_nonneg x0 2; have := pow_nonneg x0 3; nlinarith) (by positivity) (by have := gl_pos i; positivity)
    refine this.trans (le_of_eq ?_); ring

theorem num1' (N : ℕ) : ∑ l ∈ Ico 2 N, gl l * ((2 * l + 1) ^ 2 * (2 * l)) ≤ 0.7902 := by
  rcases le_or_gt N 2 with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
  have a := num1 N
  rw [← sum_range_add_sum_Ico _ h.le] at a
  simp only [sum_range_succ, sum_range_zero, gl_val.1, gl_val.2.1] at a; norm_num at a ⊢; linarith
theorem num2' (N : ℕ) : ∑ l ∈ Ico 2 N, gl l * ((2 * l + 1) ^ 2 * (2 * l) * (2 * l - 1)) ≤ 3.362 := by
  rcases le_or_gt N 2 with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
  have a := num2 N
  rw [← sum_range_add_sum_Ico _ h.le] at a
  simp only [sum_range_succ, sum_range_zero, gl_val.1, gl_val.2.1] at a; norm_num at a ⊢; linarith

end
end Every.Band.Small
