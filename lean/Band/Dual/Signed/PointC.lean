import Band.Dual.Signed.Parts
import Band.Dual.Signed.PointB

/-! # `PtLow` and `PtUp`: `Signed` in the range `x ^ 4 * B4 v ≤ Yo ^ 2 * C`, no hypotheses -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C x : ℝ}

theorem Ag_one (v : Fin n → ℝ) (x : ℝ) : Ag 1 v x = AA (sq2 v) x fun S => Gb (sq2 v) (x ^ 2) S - 1 := by
  unfold Ag; simp only [GX_Gb]
theorem Rf_one (v : Fin n → ℝ) (x : ℝ) : Rf 1 v x = L1 (sq2 v) x := by rw [Rf, L1, B4_eq]; ring

/-- What the range gives. -/
theorem range_facts (hC : C ≤ 0.005) (hB : B4 v ≤ C) (hx : x ^ 4 * B4 v ≤ Yo ^ 2 * C) :
    (∀ i, sq2 v i ≤ √C) ∧ (∀ i, sq2 v i * x ^ 2 ≤ 1) ∧ B4 v * x ^ 2 ≤ 0.0708 ∧ B4 v * (x ^ 2) ^ 2 ≤ 0.99 := by
  have B0 := B4_nonneg v
  have C0 : 0 ≤ C := B0.trans hB
  have hY : Yo ^ 2 = 50625 / 256 := by unfold Yo; norm_num
  rw [hY] at hx
  have b2 (i : Fin n) : sq2 v i ^ 2 ≤ B4 v := by
    rw [← B4_eq]; exact single_le_sum (f := fun i => sq2 v i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  have h2 : B4 v * (x ^ 2) ^ 2 ≤ 0.99 := by nlinarith
  refine ⟨fun i => le_sqrt_of_sq_le ((b2 i).trans hB), fun i => ?_, ?_, h2⟩
  · refine le_of_sq_le_sq ?_ zero_le_one
    have := mul_le_mul_of_nonneg_right (b2 i) (sq_nonneg (x ^ 2))
    rw [mul_pow]; linarith
  · refine le_of_sq_le_sq ?_ (by norm_num)
    have a1 := mul_le_mul_of_nonneg_left hx B0
    have a2 := mul_le_mul hB hC C0 C0
    have a3 := mul_le_mul_of_nonneg_right hB C0
    have a4 : C * C ≤ 0.005 * 0.005 := mul_le_mul hC hC C0 (by norm_num)
    have : (B4 v * x ^ 2) ^ 2 = B4 v * (x ^ 4 * B4 v) := by ring
    rw [this]; norm_num at a4 ⊢; linarith

theorem ptLow : PtLow := by
  intro n v C x hC hS _ hx
  obtain ⟨-, r2, -, -⟩ := range_facts hC hS.2 hx
  have b0 (i : Fin n) : 0 ≤ sq2 v i := sq_nonneg _
  have p := point_low (x := x) fac9 b0 hS.1 r2
  rw [Ag_one, Rf_one]
  refine le_trans ?_ p
  rw [B4_eq, D6_eq, low1]
  have y0 := sq_nonneg x
  have N0 := (exp_pos (x ^ 2 / 2)).le
  have d := D6_le hS.2
  have q := mul_le_mul_of_nonneg_right hS.2 (B4_nonneg v)
  generalize exp (x ^ 2 / 2) = N at *
  generalize x ^ 2 = y at *
  have k1 := mul_le_mul_of_nonneg_left d (show 0 ≤ N * (0.035 * y ^ 3 + y ^ 2 / 3) by positivity)
  have k2 := mul_le_mul_of_nonneg_left q (show 0 ≤ N * ((y ^ 2 + y ^ 3) / 6 + 0.17 * y ^ 3 / 3) by positivity)
  linear_combination k1 + k2

theorem ptUp : PtUp := by
  intro n v C x hC hS _ hx
  obtain ⟨r1, r2, r3, r4⟩ := range_facts hC hS.2 hx
  have b0 (i : Fin n) : 0 ≤ sq2 v i := sq_nonneg _
  have s1 : √C ≤ 1 := sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
  have p := point_up (x := x) fac9 b0 hS.1 r1 s1 r2 (by rw [B4_eq]; exact r3) (by rw [B4_eq]; exact r4)
  rw [Ag_one, Rf_one]
  refine p.trans ?_
  rw [B4_eq, D6_eq]
  have y0 := sq_nonneg x
  have q := mul_le_mul_of_nonneg_right hS.2 (B4_nonneg v)
  have k := mul_le_mul_of_nonneg_left q (show 0 ≤ exp (x ^ 2 / 2) * (0.126 * (x ^ 2) ^ 3 + (x ^ 2) ^ 4 / 288) by positivity)
  linear_combination k

end
end Every.Band.Dual.Sig
