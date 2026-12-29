import Band.Basic

/-! # The last square as a proposition, and the end point 1/2 -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

/-- The last square, for one direction. Proved in `Last.lean`. -/
def Square : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r W : ℝ), 0 < r → r < 1 → 0 < nx a → Joint r (BB a) W →
  2 * k0 * sig r * (nx a - k0) ≤ stab r (sgn a) - G r + W * BB a

theorem G_half : G (1 / 2) = 1 / 3 := by
  rw [G, show (1 : ℝ) / 2 = sin (π / 6) by rw [sin_pi_div_six], arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp; norm_num

theorem sqrt_quarter : √((1 - 1 / 2) / 2 : ℝ) = 1 / 2 := by
  rw [show ((1 - 1 / 2) / 2 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- The end point `r = 1/2`, by the mask alone. -/
theorem at_half (h1 : LevelOne) (hm : Mask) (ha : Strict a) : G (1 / 2) < stab (1 / 2) (sgn a) := by
  by_contra! hc
  have hx := h1 n a ha
  have x0 : 0 < nx a := k0_pos.trans_le hx
  have hB := BB_pos x0
  obtain ⟨y, L, hL, hu, hp, hg⟩ := hm n a (1 / 2) (BB a) 1 le_rfl (by norm_num) ⟨ha, hc⟩ le_rfl (dir_sq_le_one x0)
  have h2 := hg (1 / 4) (by norm_num)
  rw [Gam, sqrt_quarter, G_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h2
  rw [stab_split, G_half] at hc
  have hy : y ≤ k0 := by linarith [mul_nonneg (show 0 ≤ u0 (1 / 2) 1 from le_max_left _ _) hB.le]
  have h3 : (nx a - y) ^ 2 + L ≤ 0 := by linarith
  have h4 : L = 0 := by nlinarith [sq_nonneg (nx a - y)]
  have h5 : nx a - y = 0 := by nlinarith [sq_nonneg (nx a - y)]
  have h6 : k0 - y = 0 := by linarith
  rw [h4, h6, zero_div, mul_zero, sub_zero, mul_zero] at hp
  have hU : 0 < U0 (1 / 2) := mul_pos k0_pos (by norm_num)
  rw [max_eq_right hU.le] at hp
  have : 0 < 1 / 2 * BB a * U0 (1 / 2) ^ 2 := by positivity
  linarith

end
end Every.Band
