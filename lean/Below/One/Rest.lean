import Below.One.Interfaces
import Below.Copy.SecantSign

/-! # `R_n(q, E)` without the infinite sum, and `R_6(1, 0) < .00274` -/
namespace Every.One
open Real Finset Noise Every.Erasure Band Band.Copy
open Band.Dual hiding aj
noncomputable section

theorem G_half' : G (1 / 2) / (1 / 2) = 2 / 3 := by
  have h : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [G, h]; field_simp; norm_num

/-- `J_z` without its first `N` terms. -/
def rest (z : ℝ) (N : ℕ) : ℝ := Jz z - ∑ i ∈ range N, z ^ (2 * i) * aj (2 * i + 1)

theorem rest_sum {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (N : ℕ) : HasSum (fun i : ℕ => z ^ (2 * (N + i)) * aj (2 * (N + i) + 1)) (rest z N) := by
  have h := aj_sum' h0 h1
  have h2 := (hasSum_nat_add_iff' N).2 h
  have e : (fun i : ℕ => z ^ (2 * (N + i)) * aj (2 * (N + i) + 1)) = fun i => aj (2 * (i + N) + 1) * (z ^ 2) ^ (i + N) := by
    funext i; rw [add_comm N i, ← pow_mul]; ring
  rw [e, rest, Jz]
  convert h2 using 2
  exact sum_congr rfl fun i _ => by rw [← pow_mul]; ring

theorem rest_nonneg {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (N : ℕ) : 0 ≤ rest z N :=
  (rest_sum h0 h1 N).nonneg fun i => mul_nonneg (by positivity) (aj_nonneg _)

/-- `R_n(q, E) = (t/q)^n (E + rest q) - rest t`. -/
theorem Rn_eq {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (N : ℕ) (E : ℝ) : Rn q N E = (1 / 2 / q) ^ (2 * N) * (E + rest q N) - rest (1 / 2) N := by
  have a := (rest_sum h0 h1 N).mul_left ((1 / 2 / q) ^ (2 * N))
  have b := rest_sum (z := 1 / 2) (by norm_num) (by norm_num) N
  have e : (fun i : ℕ => ((1 / 2 / q) ^ (2 * N) * q ^ (2 * (N + i)) - (1 / 2) ^ (2 * (N + i))) * aj (2 * (N + i) + 1)) =
      fun i => (1 / 2 / q) ^ (2 * N) * (q ^ (2 * (N + i)) * aj (2 * (N + i) + 1)) - (1 / 2) ^ (2 * (N + i)) * aj (2 * (N + i) + 1) := by funext i; ring
  rw [Rn, e, (a.sub b).tsum_eq]; ring

theorem Rn_mono {q E E' : ℝ} (h0 : 0 < q) (N : ℕ) (h : E ≤ E') : Rn q N E ≤ Rn q N E' := by
  unfold Rn; have : 0 ≤ (1 / 2 / q) ^ (2 * N) := by positivity
  linarith [mul_le_mul_of_nonneg_left h this]

theorem aj_five : aj 5 = 2 / π * (3 / 40) := by rw [show 5 = 3 + 2 by rfl, aj_step, aj_three]; push_cast; ring

theorem six_small : SixSmall := by
  have e : ∀ z : ℝ, ∑ i ∈ range 3, z ^ (2 * i) * aj (2 * i + 1) = 2 / π * (1 + z ^ 2 / 6 + 3 / 40 * z ^ 4) := fun z => by
    simp only [sum_range_succ, sum_range_zero]
    norm_num [aj_one, aj_three, aj_five]; ring
  have j1 : Jz 1 = 1 := by rw [Jz, G, arcsin_one]; field_simp
  rw [SixSmall, Rn_eq one_pos le_rfl, rest, rest, e, e, j1, show Jz (1 / 2) = 2 / 3 from G_half']
  have k : 2 / π < 0.636621 := by rw [div_lt_iff₀ pi_pos]; nlinarith [pi_gt_d6]
  norm_num; linarith

end
end Every.One
