import Below.Small.Level
import Below.Small.Nums

/-! # The completion cost summed over the degrees -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
open Every.Erasure.Wide (km)
noncomputable section

theorem cAZ_tail {i : ℕ} (h : 4 ≤ i) : cA i = 1.76 ∧ cZ i = 5.28 := by
  constructor
  · unfold cA; split <;> first | omega | rfl
  · unfold cZ; split <;> first | omega | rfl

theorem u1_pos (l : ℕ) : 0 ≤ u1 l := by have := cA_pos l; have := cZ_pos l; unfold u1; positivity
theorem u2_pos (l : ℕ) : 0 ≤ u2 l := by have := cA_pos l; have := cZ_pos l; unfold u2; positivity

theorem u_step {i : ℕ} (h : 8 ≤ i) : u1 (i + 1) ≤ 2 * u1 i ∧ u2 (i + 1) ≤ 2 * u2 i := by
  obtain ⟨a, b⟩ := cAZ_tail (i := i) (by omega)
  obtain ⟨a', b'⟩ := cAZ_tail (i := i + 1) (by omega)
  obtain ⟨x, hx, x0⟩ : ∃ x : ℝ, (i : ℝ) = 8 + x ∧ 0 ≤ x := ⟨i - 8, by ring, sub_nonneg.2 (by exact_mod_cast h)⟩
  have x2 := pow_nonneg x0 2
  have x3 := pow_nonneg x0 3
  have x4 := pow_nonneg x0 4
  have p3 : (2 * ((i : ℝ) + 1) + 1) ^ 3 ≤ 1.4 * (2 * i + 1) ^ 3 := by rw [hx]; nlinarith
  have p4 : (2 * ((i : ℝ) + 1) + 1) ^ 3 * (2 * (i + 1)) ≤ 1.6 * ((2 * i + 1) ^ 3 * (2 * i)) := by rw [hx]; nlinarith
  have q4 : ((2 * ((i : ℝ) + 1) + 1) * (2 * (i + 1) + 3)) ^ 2 ≤ 2 * ((2 * i + 1) * (2 * i + 3)) ^ 2 := by rw [hx]; nlinarith
  have eP : (50 / 47 : ℝ) ^ (2 * (i + 1) + 3) = (50 / 47) ^ (2 * i + 3) * (2500 / 2209) := by rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by ring, pow_add]; norm_num
  have P0 : (0 : ℝ) < (50 / 47) ^ (2 * i + 3) := by positivity
  have r3 := mul_le_mul_of_nonneg_right p3 P0.le
  have r4 := mul_le_mul_of_nonneg_right p4 P0.le
  have n3 : 0 ≤ (2 * (i : ℝ) + 1) ^ 3 * (50 / 47) ^ (2 * i + 3) := by positivity
  have n4 : 0 ≤ (2 * (i : ℝ) + 1) ^ 3 * (2 * i) * (50 / 47) ^ (2 * i + 3) := by positivity
  have m3 : 0 ≤ (2 * (i : ℝ) + 1) ^ 3 := by positivity
  have m4 : 0 ≤ (2 * (i : ℝ) + 1) ^ 3 * (2 * i) := by positivity
  constructor
  · rw [u1, u1, a, b, a', b', eP]; push_cast; linarith
  · rw [u2, u2, a, b, a', b', eP]; push_cast; linarith

theorem sum_u {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i) (h : ∀ i, 8 ≤ i → u (i + 1) ≤ 2 * u i) {N : ℕ} (hN : 1 ≤ N) :
    ∑ l ∈ Ico 1 N, gl l * u l ≤ gl 1 * u 1 + gl 2 * u 2 + gl 3 * u 3 + gl 4 * u 4 + gl 5 * u 5 + gl 6 * u 6 + gl 7 * u 7 + 2 * (gl 8 * u 8) := by
  have q := series_le (u := fun l => gl l * u l) (r := 1 / 2) (fun i => mul_nonneg (gl_pos i).le (h0 i)) (by norm_num) (by norm_num) 8
    (fun i hi => (mul_le_mul (gl_step i) (h i hi) (h0 _) (by have := gl_pos i; positivity)).trans (le_of_eq (by ring))) N
  rw [← sum_range_add_sum_Ico _ hN] at q
  simp only [sum_range_succ, sum_range_zero] at q
  norm_num at q; linarith

theorem sum_u1 {N : ℕ} (hN : 1 ≤ N) : ∑ l ∈ Ico 1 N, gl l * u1 l ≤ 0.86 := by
  refine (sum_u u1_pos (fun i hi => (u_step hi).1) hN).trans ?_
  obtain ⟨-, g1, g2, g3, g4, g5, g6, g7, g8⟩ := gl_val
  rw [g1, g2, g3, g4, g5, g6, g7, g8]
  simp only [u1, cA, cZ]; norm_num
theorem sum_u2 {N : ℕ} (hN : 1 ≤ N) : ∑ l ∈ Ico 1 N, gl l * u2 l ≤ 13.65 := by
  refine (sum_u u2_pos (fun i hi => (u_step hi).2) hN).trans ?_
  obtain ⟨-, g1, g2, g3, g4, g5, g6, g7, g8⟩ := gl_val
  rw [g1, g2, g3, g4, g5, g6, g7, g8]
  simp only [u2, cA, cZ]; norm_num

variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- The completion cost of all degrees. -/
theorem completion_cost (hE : ESquare) (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {N : ℕ} (hN1 : 1 ≤ N) (hN : 2 * N * s ≤ 0.4)
    {θ : ℕ → ℝ} (h0 : ∀ j ∈ Jn N, 0 ≤ θ j) (h1 : ∀ j ∈ Jn N, θ j ≤ 1) :
    ∑ i ∈ Ico 1 N, (1 / 2) ^ (2 * i) * aj (2 * i + 1) * Ek v (2 * i + 1) (fun S => pk (bst 1 N S.card) (gk 0.91 1.16 200 S.card) (Ev km (Tw s) (Rw s) v S - 1) (zP v N θ S)) ≤
      2 / π * (0.86 * s ^ 3 + 13.65 * s ^ 4) := by
  have b : ∀ i ∈ Ico 1 N, (1 / 2) ^ (2 * i) * aj (2 * i + 1) * Ek v (2 * i + 1) (fun S => pk (bst 1 N S.card) (gk 0.91 1.16 200 S.card) (Ev km (Tw s) (Rw s) v S - 1) (zP v N θ S)) ≤
      2 / π * (s ^ 3 * (gl i * u1 i) + s ^ 4 * (gl i * u2 i)) := fun i hi => by
    obtain ⟨i1, i2⟩ := mem_Ico.1 hi
    have e : (1 / 2 : ℝ) ^ (2 * i) * aj (2 * i + 1) = 2 / π * gl i := by rw [← gl_eq, pow_mul]; norm_num
    rw [e]
    have g := gl_pos i
    refine (mul_le_mul_of_nonneg_left (level hE hs s1 hB hv hN h0 h1 i1 i2) (by positivity)).trans (le_of_eq ?_); ring
  refine (sum_le_sum b).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a1 := mul_le_mul_of_nonneg_left (sum_u1 hN1) (show 0 ≤ s ^ 3 by positivity)
  have a2 := mul_le_mul_of_nonneg_left (sum_u2 hN1) (show 0 ≤ s ^ 4 by positivity)
  linarith

end
end Every.Band.Small
