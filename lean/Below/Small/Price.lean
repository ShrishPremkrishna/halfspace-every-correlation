import Below.Small.Meet
import Below.Copy.Paper

/-! # The price `p_k (e, z)` of one set as a sum of two squares, at `q = 1`, `l = .91`, `ρ = 1.16`, `ν = 200` -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
noncomputable section

/-- `p` grows with `b`. -/
theorem pk_le {b g e z c : ℝ} (b1 : b ≤ 1) (g1 : 1 < g) (hc : 1 / (g - 1) ≤ c) : pk b g e z ≤ (1 + c) * e ^ 2 - 2 * (1 + c) * (e * z) + c * z ^ 2 := by
  have h1 : 0 < g - 1 := sub_pos.2 g1
  have h2 : 0 < g - b := by linarith
  have i1 : pk b g e z = b * ((g * e - z) / (g - b)) ^ 2 - 2 * ((g * e - z) / (g - b)) * z - g * ((g * e - z) / (g - b) - e) ^ 2 := by
    rw [pk]; field_simp; ring
  have i2 : e ^ 2 - 2 * e * z + (e - z) ^ 2 / (g - 1) - (((g * e - z) / (g - b)) ^ 2 - 2 * ((g * e - z) / (g - b)) * z - g * ((g * e - z) / (g - b) - e) ^ 2) =
      ((g - 1) * ((g * e - z) / (g - b)) - (g * e - z)) ^ 2 / (g - 1) := by
    generalize (g * e - z) / (g - b) = F; field_simp; ring
  have i3 : 0 ≤ ((g - 1) * ((g * e - z) / (g - b)) - (g * e - z)) ^ 2 / (g - 1) := by positivity
  have i4 := mul_le_mul_of_nonneg_right b1 (sq_nonneg ((g * e - z) / (g - b)))
  have i5 : (e - z) ^ 2 / (g - 1) ≤ c * (e - z) ^ 2 := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  nlinarith

/-- `2 |e z| ≤ λ e² + z²/λ` at `λ = .28`. -/
theorem young (e z : ℝ) : -2 * (e * z) ≤ 0.28 * e ^ 2 + 1 / 0.28 * z ^ 2 := by
  have : 0.28 * e ^ 2 + 1 / 0.28 * z ^ 2 - -2 * (e * z) = 0.28 * (e + 1 / 0.28 * z) ^ 2 := by ring
  nlinarith [sq_nonneg (e + 1 / 0.28 * z)]

/-- The factors of `e²` and `z²`, by `l`, `k = 2 l + 1`. -/
def cA : ℕ → ℝ | 1 => 0.28 | 2 => 0.28 | 3 => 9.64 | _ => 1.76
def cZ : ℕ → ℝ | 1 => 13.04 | 2 => 6.44 | 3 => 33.42 | _ => 5.28
theorem cA_pos (l : ℕ) : 0 ≤ cA l := by unfold cA; split <;> norm_num
theorem cZ_pos (l : ℕ) : 0 ≤ cZ l := by unfold cZ; split <;> norm_num

theorem gk_inv (k : ℕ) : gk 0.91 1.16 200 k = (1 / (1.16 * (1.82 ^ k / 1.82 ^ 7)) + 1 / 200)⁻¹ := by rw [gk]; norm_num
theorem gk_ge {k : ℕ} (hk : 9 ≤ k) : 3.7 + 0.03 ≤ gk 0.91 1.16 200 k := by
  rw [gk_inv]
  have h : (1.82 : ℝ) ^ 9 ≤ 1.82 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : 1 / (1.16 * (1.82 ^ k / 1.82 ^ 7)) ≤ 1 / (1.16 * (1.82 ^ 9 / 1.82 ^ 7 : ℝ)) := by gcongr
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  refine (add_le_add_left h2 _).trans ?_
  norm_num

theorem bst_three {N k : ℕ} (hk : k < 7) : bst 1 N k = 0 := by
  rw [bst, ite_eq_right]; rw [mem_Jn]; omega

theorem gk_gt {N k : ℕ} : bst 1 N k < gk 0.91 1.16 200 k := by
  rcases lt_or_ge k 7 with h | h
  · rw [bst_three h, gk_inv]; positivity
  refine (bst_le (by norm_num) N k).trans_lt ?_
  rcases Nat.lt_or_ge k 9 with h2 | h2
  · rcases (by omega : k = 7 ∨ k = 8) with rfl | rfl <;> · rw [gk_inv]; norm_num
  · linarith [gk_ge h2]

/-- One set. -/
theorem price {l : ℕ} (hl : 1 ≤ l) (N : ℕ) (e z : ℝ) : pk (bst 1 N (2 * l + 1)) (gk 0.91 1.16 200 (2 * l + 1)) e z ≤ cA l * e ^ 2 + cZ l * z ^ 2 := by
  have y := young e z
  have z0 := sq_nonneg z
  have e0 := sq_nonneg e
  rcases Nat.lt_or_ge l 4 with h | h
  · interval_cases l
    · rw [bst_three (by norm_num), gk_inv, pk, cA, cZ]; norm_num at y ⊢; linarith
    · rw [bst_three (by norm_num), gk_inv, pk, cA, cZ]; norm_num at y ⊢; linarith
    · have q := pk_le (e := e) (z := z) (c := 6.525) (bst_le (q := 1) (by norm_num) N 7) (g := gk 0.91 1.16 200 7) (by rw [gk_inv]; norm_num) (by rw [gk_inv]; norm_num)
      refine q.trans ?_
      rw [cA, cZ]; norm_num at y ⊢; linarith
  · have g0 := gk_ge (k := 2 * l + 1) (by omega)
    have q := pk_le (e := e) (z := z) (c := 0.37) (bst_le (q := 1) (by norm_num) N (2 * l + 1)) (g := gk 0.91 1.16 200 (2 * l + 1)) (by linarith)
      (by rw [div_le_iff₀ (by linarith)]; linarith)
    have a : cA l = 1.76 := by unfold cA; split <;> first | omega | rfl
    have b : cZ l = 5.28 := by unfold cZ; split <;> first | omega | rfl
    refine q.trans ?_
    rw [a, b]; norm_num at y ⊢; linarith

end
end Every.Band.Small
