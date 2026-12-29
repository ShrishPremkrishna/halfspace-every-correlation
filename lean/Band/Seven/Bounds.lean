import Band.Seven.Step
import Band.Seven.Phi

/-! # Rational bounds on a cell `[l, u]` of `r` for the terms of the test -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {r l u : ℝ}

theorem K_lo : (0.6366197723675 : ℝ) ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; nlinarith [pi_lt_d20]
theorem K_hi : 2 / π ≤ (0.6366197723677 : ℝ) := by rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d20]
theorem k_lo : (0.7978845608 : ℝ) ≤ k0 := le_sqrt_of_sq_le ((by norm_num : (0.7978845608 : ℝ) ^ 2 ≤ 0.6366197723675).trans K_lo)
theorem k_hi : k0 ≤ (0.7978845609 : ℝ) := sqrt_le_iff.2 ⟨by norm_num, K_hi.trans (by norm_num)⟩

/-- `F_*` at the right end. -/
def Fup (u M : ℝ) : ℝ := 1 + (u / (1 - u) - 1) * min M ((2 * u - 1) / (2 * u)) - u / (1 - u) * min M ((2 * u - 1) / (2 * u)) ^ 2

theorem Fst_pos {M : ℝ} (h2 : 1 / 2 < r) (h1 : r < 1) (hM : 0 ≤ M) : 0 < Fst r M := by
  have hv0 : 0 ≤ (2 * r - 1) / (2 * r) := div_nonneg (by linarith) (by linarith)
  have hv1 : (2 * r - 1) / (2 * r) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have a : 0 ≤ ust r M := le_min hM hv0
  have b : ust r M ≤ 1 / 2 := (min_le_right _ _).trans hv1
  have c : 0 < r / (1 - r) := div_pos (by linarith) (by linarith)
  have e : Fst r M = (1 - ust r M) + r / (1 - r) * (ust r M * (1 - ust r M)) := by unfold Fst; ring
  rw [e]
  have := mul_nonneg c.le (mul_nonneg a (show 0 ≤ 1 - ust r M by linarith))
  linarith

theorem Fst_le {M : ℝ} (h2 : 1 / 2 < r) (hu : r ≤ u) (h1 : u < 1) (hM : 0 ≤ M) : Fst r M ≤ Fup u M := by
  have hv0 : 0 ≤ (2 * r - 1) / (2 * r) := div_nonneg (by linarith) (by linarith)
  have hv1 : (2 * r - 1) / (2 * r) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have a : 0 ≤ ust r M := le_min hM hv0
  have b : ust r M ≤ 1 / 2 := (min_le_right _ _).trans hv1
  have aM : ust r M ≤ M := min_le_left _ _
  have hρ : r / (1 - r) ≤ u / (1 - u) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hρ0 : 0 < u / (1 - u) := div_pos (by linarith) (by linarith)
  have hv : 2 * (u / (1 - u)) * ((2 * u - 1) / (2 * u)) = u / (1 - u) - 1 := by
    have : 1 - u ≠ 0 := by linarith
    have : u ≠ 0 := by linarith
    field_simp; ring
  unfold Fst Fup
  generalize ust r M = s at *
  generalize u / (1 - u) = ρ at *
  generalize r / (1 - r) = ρ' at *
  generalize (2 * u - 1) / (2 * u) = v at *
  have h3 : 1 + (ρ' - 1) * s - ρ' * s ^ 2 ≤ 1 + (ρ - 1) * s - ρ * s ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg a (show 0 ≤ 1 - s by linarith))]
  refine h3.trans ?_
  rw [← hv]
  rcases le_total M v with h | h
  · rw [min_eq_left h]; nlinarith [mul_nonneg hρ0.le (mul_nonneg (sub_nonneg.2 aM) (show 0 ≤ 2 * v - M - s by linarith))]
  · rw [min_eq_right h]; nlinarith [mul_nonneg hρ0.le (sq_nonneg (s - v))]

/-- Lower bounds of `U_0/κ` and `u_0/κ` on the cell, from `p ∈ [(1-u)/2, (1-l)/2]`. -/
def Ulo (l : ℝ) : ℝ := 1 - 1 / (2 * (1 - 15 * max 0 ((1 - l) / 2 - 1 / 6) ^ 2))
def ulo (l u M : ℝ) : ℝ := (1 - 3 * ((1 - l) / 2)) / (24 * ((1 - l) / 2)) - 0.0021 * M / ((1 - u) / 2) ^ 2

theorem U0_ge (hl : l ≤ r) (h2 : 1 / 2 ≤ l) (h1 : r < 1) : k0 * Ulo l ≤ U0 r := by
  unfold U0 Ulo
  have k0p : 0 ≤ k0 := sqrt_nonneg _
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) k0p
  have a : max 0 ((1 - r) / 2 - 1 / 6) ≤ max 0 ((1 - l) / 2 - 1 / 6) := max_le_max le_rfl (by linarith)
  have b : max 0 ((1 - l) / 2 - 1 / 6) ≤ 1 / 12 := max_le (by norm_num) (by linarith)
  have c : 0 ≤ max 0 ((1 - r) / 2 - 1 / 6) := le_max_left _ _
  generalize max 0 ((1 - r) / 2 - 1 / 6) = x at *
  generalize max 0 ((1 - l) / 2 - 1 / 6) = y at *
  have : y ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ (c.trans a) b 2
  exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

theorem u0_ge {M : ℝ} (hM : 0 ≤ M) (hl : l ≤ r) (hu : r ≤ u) (h1 : u < 1) : k0 * ulo l u M ≤ u0 r M := by
  have k0p : 0 ≤ k0 := sqrt_nonneg _
  refine le_trans ?_ (le_max_right _ _)
  have p0 : 0 < (1 - r) / 2 := by linarith
  have e : k0 / ((1 - r) / 2) * ((1 - 3 * ((1 - r) / 2)) / 24 - 0.0021 * M / ((1 - r) / 2)) =
      k0 * ((1 / ((1 - r) / 2) - 3) / 24 - 0.0021 * M * (1 / ((1 - r) / 2)) ^ 2) := by
    have : 1 - r ≠ 0 := by linarith
    field_simp
  have e2 : ulo l u M = (1 / ((1 - l) / 2) - 3) / 24 - 0.0021 * M * (1 / ((1 - u) / 2)) ^ 2 := by
    have : 1 - l ≠ 0 := by linarith
    have : 1 - u ≠ 0 := by linarith
    unfold ulo; field_simp
  rw [e, e2]
  refine mul_le_mul_of_nonneg_left ?_ k0p
  have a : 1 / ((1 - l) / 2) ≤ 1 / ((1 - r) / 2) := one_div_le_one_div_of_le p0 (by linarith)
  have b : 1 / ((1 - r) / 2) ≤ 1 / ((1 - u) / 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / ((1 - r) / 2)) b 2
  have d := mul_le_mul_of_nonneg_left c (show 0 ≤ 0.0021 * M by positivity)
  linarith

/-- The tangent of the square at `s`. -/
def Plo (a β s w U v : ℝ) : ℝ := (a - 2 * β * s * w) * v + 2 * β * s * U - β * s ^ 2

theorem price_ge {C M η a β s w U v : ℝ} (ha : a ≤ (1 / 4 + η / 2) * k0 / gg r η) (hβ : β ≤ r / (4 * gg r η * (2 * r - 1) * Fst r M)) (hβ0 : 0 ≤ β) (hs : 0 ≤ s)
    (hw : C + (1 - r) / r ≤ w) (hU : U ≤ U0 r) (hv : v ≤ u0 r M) (hq : 0 ≤ a - 2 * β * s * w) : Price r C M η (Plo a β s w U v) := by
  intro x hx
  have x0 : 0 ≤ x := (le_max_left _ _).trans hx
  have h3 := mul_le_mul_of_nonneg_right ha x0
  have m0 := le_max_left 0 (U0 r - (C + (1 - r) / r) * x)
  have h4 : U - w * x ≤ max 0 (U0 r - (C + (1 - r) / r) * x) := le_trans (by nlinarith [mul_le_mul_of_nonneg_right hw x0]) (le_max_right _ _)
  generalize max 0 (U0 r - (C + (1 - r) / r) * x) = m at *
  have h5 := mul_le_mul_of_nonneg_right hβ (sq_nonneg m)
  have h6 : β * (2 * s * (U - w * x) - s ^ 2) ≤ β * m ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hβ0
    nlinarith [sq_nonneg (m - s), mul_le_mul_of_nonneg_left h4 hs]
  have h7 := mul_le_mul_of_nonneg_left (hv.trans hx) hq
  unfold Plo
  nlinarith

/-! ## The fee -/

def expS (y : ℝ) : ℝ := ∑ i ∈ range 10, y ^ i / i.factorial
theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 / expS y := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by unfold expS; rw [sum_range_succ']; simp; positivity) (sum_le_exp_of_nonneg hy 10)

/-- Upper bound of `Jm (m^2)`. -/
def Jup (m : ℝ) : ℝ := 0.7978845609 * (0.6366197724 ^ 5 * (1 / expS (1.2337 / m ^ 2)) / m) + (1 + 28.4 * m ^ 2 * 0.1013212) / 45

theorem pi_sq_inv : 1 / π ^ 2 ≤ 0.1013212 := by rw [div_le_iff₀ (by positivity)]; linarith [pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2]
theorem Jm_le {m : ℝ} (hm : 0 < m) : Jm (m ^ 2) ≤ Jup m := by
  have h1 : exp (-(π ^ 2 / (8 * m ^ 2))) ≤ 1 / expS (1.2337 / m ^ 2) := by
    refine (exp_le_exp.2 (neg_le_neg ?_)).trans (exp_neg_le (by positivity))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_gt_d6, sq_nonneg m, mul_nonneg (sq_nonneg m) (show 0 ≤ π ^ 2 - 9.8696 by nlinarith [pi_gt_d6])]
  have h2 : (2 / π) ^ 5 ≤ 0.6366197724 ^ 5 := pow_le_pow_left₀ (by positivity) (K_hi.trans (by norm_num)) 5
  have h3 : 28.4 * m ^ 2 / π ^ 2 ≤ 28.4 * m ^ 2 * 0.1013212 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left pi_sq_inv (by positivity)
  unfold Jm Jup
  rw [sqrt_sq hm.le]
  have h4 : (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * m ^ 2))) ≤ 0.6366197724 ^ 5 * (1 / expS (1.2337 / m ^ 2)) := mul_le_mul h2 h1 (exp_pos _).le (by positivity)
  have h5 := div_le_div_of_nonneg_right h4 hm.le
  have h6 := mul_le_mul k_hi h5 (by positivity) (by norm_num)
  linarith

/-- `feeX` with `J` and `W` in place of `Jm M`, `Wm7 M`. -/
def Xup (b e c M J W : ℝ) : ℝ :=
  4 * e / 5 - 2 * c / 3 + (6 * J - 2 / 15) * L3 b e c + (120 * (J * W) - 8 / 3) * L5 e c + (112 + 5040 * (J * W ^ 2)) * L7 c
  + (b / 3 - 2 * e + 2 * c + A2 b e c M / 2) + (3 * e / 2 - 5 * c + 25 * c ^ 2 / (24 * e)) + 25 * c / 8

theorem feeX_le {b e c m : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hc : 0 ≤ c) (hm : 0 < m) : feeX b e c (m ^ 2) ≤ Xup b e c (m ^ 2) (Jup m) (4 * m ^ 2 * 0.1013212) := by
  have hJ := Jm_le hm
  have hJ0 : 0 ≤ Jm (m ^ 2) := by unfold Jm k0; positivity
  have hW : Wm7 (m ^ 2) ≤ 4 * m ^ 2 * 0.1013212 := by
    unfold Wm7; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left pi_sq_inv (by positivity)
  have hW0 : 0 ≤ Wm7 (m ^ 2) := by unfold Wm7; positivity
  have l3 : 0 ≤ L3 b e c := by unfold L3; positivity
  have l5 : 0 ≤ L5 e c := by unfold L5; positivity
  have l7 : 0 ≤ L7 c := by unfold L7; positivity
  have a := mul_le_mul_of_nonneg_right hJ l3
  have b' := mul_le_mul_of_nonneg_right (mul_le_mul hJ hW hW0 (hJ0.trans hJ)) l5
  have c' := mul_le_mul_of_nonneg_right (mul_le_mul hJ (pow_le_pow_left₀ hW0 hW 2) (by positivity) (hJ0.trans hJ)) l7
  unfold feeX Xup
  nlinarith

end
end Every.Band
