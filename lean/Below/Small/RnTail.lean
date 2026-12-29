import Below.One.Rest
import Below.Small.ScalA

/-! # `R_n (1, 0) < .0013 B` at `n = 20 + 2 h`, `.01 ≤ 2^h s` -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.One
open Every.Band.Dual hiding aj
open scoped Nat
noncomputable section

theorem rest_ten : rest 1 10 ≤ 0.1142 := by
  have j1 : Jz 1 = 1 := by rw [Jz, G, arcsin_one]; field_simp
  have k : 0.6366 < 2 / π := by rw [lt_div_iff₀ pi_pos]; nlinarith [pi_lt_d6]
  have e : ∑ i ∈ range 10, (1 : ℝ) ^ (2 * i) * aj (2 * i + 1) = 2 / π * ∑ i ∈ range 10, dbl i / ((2 * i + 1) * (2 ^ i * (i ! : ℝ))) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [one_pow, one_mul, aj_dbl]
  have q : (1.3916 : ℝ) ≤ ∑ i ∈ range 10, dbl i / ((2 * i + 1) * (2 ^ i * (i ! : ℝ))) := by
    simp only [sum_range_succ, sum_range_zero, dbl]; norm_num [Nat.factorial]
  rw [rest, j1, e]; nlinarith

theorem rest_anti {N : ℕ} (hN : 10 ≤ N) : rest 1 N ≤ rest 1 10 :=
  sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hN) fun i _ _ => mul_nonneg (by positivity) (aj_nonneg _)) _

theorem Rn_small {s : ℝ} (hs : 0 < s) {h : ℕ} (hh : 0.01 ≤ 2 ^ h * s) : Rn 1 (10 + h) 0 < 0.0013 * s ^ 2 := by
  rw [Rn_eq one_pos le_rfl]
  have r0 := rest_nonneg (z := 1 / 2) (by norm_num) (by norm_num) (10 + h)
  have r1 := (rest_anti (N := 10 + h) (by omega)).trans rest_ten
  have r2 := rest_nonneg one_pos le_rfl (10 + h)
  have p : (0 : ℝ) < 4 ^ h := by positivity
  have e : (1 / 2 / 1 : ℝ) ^ (2 * (10 + h)) = 1 / 4 ^ 10 * (1 / 4 ^ h) := by rw [pow_mul, pow_add, one_div (4 ^ h : ℝ), ← inv_pow]; norm_num
  have q : 1 / 4 ^ h ≤ s ^ 2 / 0.01 ^ 2 := by
    rw [div_le_div_iff₀ p (by norm_num), one_mul]
    have := pow_le_pow_left₀ (by norm_num) hh 2
    rw [mul_pow, ← pow_mul, mul_comm h 2, pow_mul] at this; norm_num at this ⊢; linarith
  rw [e, zero_add]
  have s2 : 0 < s ^ 2 := by positivity
  calc _ ≤ 1 / 4 ^ 10 * (1 / 4 ^ h) * rest 1 (10 + h) := by linarith
    _ ≤ 1 / 4 ^ 10 * (s ^ 2 / 0.01 ^ 2) * 0.1142 := by gcongr
    _ < _ := by norm_num; linarith

theorem cut_small {s : ℝ} (hs : 0 < s) {h : ℕ} (hh : 2 ^ h * s ≤ 0.02) : 2 * ((10 + h : ℕ) : ℝ) * s ≤ 0.4 := by
  have : ((10 + h : ℕ) : ℝ) ≤ 10 * 2 ^ h := by
    have : h + 1 ≤ 2 ^ h := Nat.lt_two_pow_self
    exact_mod_cast (by omega : 10 + h ≤ 10 * 2 ^ h)
  nlinarith

end
end Every.Band.Small
