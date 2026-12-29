import Band.Seven.Abs

/-! # The seventh absolute moment -/
namespace Every.Band
open Real Finset Noise MeasureTheory Every.Erasure Every.Erasure.Wide
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}
variable (hv : ∑ i, v i ^ 2 = 1)
include hv

set_option maxHeartbeats 1600000 in
theorem abs7 {m M : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) (hj : ∃ i, |v i| = m) (hM : m ^ 2 ≤ M) (hM2 : M ≤ 2) :
    (Ex fun x => |lin v x| ^ 7) / k0 ≤ 48 - 140 * (∑ i, v i ^ 4) + (112 + 5040 * Jm M * Wm7 M ^ 2) * (∑ i, v i ^ 6)
      + 2520 * (1 / 144 + 2 * M / 540 + 3 * M ^ 2 / 2025) * (∑ i, v i ^ 4) ^ 2 := by
  have T4 := Tl_int hv hm h hj hM hM2
  have T6 := Tl_int2 hm hM T4
  have T8 := Tl_int2 hm hM T6
  have pt := fun {t : ℝ} (ht : 0 < t) => pointwise hv hm h hM ht
  have m3 := RC_mean v 3
  have g1 : HI (fun t => GR 1 t / t ^ 2) √(π / 2) := by have := GR_int 1; generalize √(π / 2) = S at *; norm_num [dbl] at this; exact this
  have g2 : HI (fun t => GR 2 t / t ^ 4) (√(π / 2) / 3) := by have := GR_int 2; generalize √(π / 2) = S at *; norm_num [dbl] at this; exact this
  have g4 : HI (fun t => GR 4 t / t ^ 8) (√(π / 2) / 105) := by have := GR_int 4; generalize √(π / 2) = S at *; norm_num [dbl] at this; exact this
  have k1 : 2 / π * √(π / 2) = k0 := k0_half2
  have k2 := tauM_eq (M := M)
  have k3 : 0 < k0 := by unfold k0; positivity
  have rc := fun t => RC4_mean hv t
  generalize ∑ i, v i ^ 4 = B at *
  generalize ∑ i, v i ^ 6 = D at *
  generalize tauM M = τ at *
  generalize Jm M = J at *
  generalize Wm7 M = W at *
  have hp := pi_pos
  have G1 : ∀ t, GR 1 t = 1 - exp (-t ^ 2 / 2) := fun t => by rw [← exp_form]; simp [GR]
  have G2 : ∀ t, GR 2 t = exp (-t ^ 2 / 2) - 1 + t ^ 2 / 2 := fun t => by rw [← exp_form]; simp [GR, sum_range_succ]; ring
  have R := (((g4.sub (g2.mul (B / 12))).add (g1.mul (D / 45))).add (((Mo0.mul (1 / 144)).add (Mo2.mul (2 * M / 540))).add (Mo4.mul (M ^ 2 / 2025)) |>.mul (B ^ 2 / 2))).add ⟨T8.1, rfl⟩
  have hle := m3.le R fun t ht => by
    have := pt ht
    simp only [Mo]
    rw [show 3 + 1 = 4 by rfl, rc, G1, G2, div_le_iff₀ (by positivity)]
    generalize Tl m v t = T at *
    generalize exp (-t ^ 2 / 2) = N at *
    have e : (GR 4 t / t ^ 8 - B / 12 * ((N - 1 + t ^ 2 / 2) / t ^ 4) + D / 45 * ((1 - N) / t ^ 2) + B ^ 2 / 2 * (1 / 144 * (t ^ 0 * N) + 2 * M / 540 * (t ^ 2 * N) + M ^ 2 / 2025 * (t ^ 4 * N)) + T / t ^ (4 + 2 + 2)) * t ^ (2 * 3 + 2) =
      GR 4 t + B * t ^ 4 / 12 - (30 * B - 16 * D) * t ^ 6 / 720 - (N * (B * t ^ 4 / 12 + D * t ^ 6 / 45) - B ^ 2 / 2 * (N * (t ^ 4 / 12 + M * t ^ 6 / 45) ^ 2) - T) := by field_simp; ring
    refine le_trans ?_ (le_of_eq e.symm); linarith
  have h2 := mul_le_mul_of_nonneg_left (hle.trans (add_le_add_right T8.2 _)) (show 0 ≤ 2 / π * 5040 by positivity)
  rw [div_le_iff₀ k3]
  have e1 : ∀ E : ℝ, 2 / π * 5040 * (π / 2 / (2 * 3 + 1).factorial * E) = E := fun E => by norm_num [Nat.factorial]; field_simp
  rw [e1] at h2
  refine h2.trans (le_of_eq ?_)
  linear_combination (5040 * (1 / 105 - B / 36 + D / 45 + B ^ 2 / 2 * (1 / 144 + 2 * M / 540 + M ^ 2 / 2025 * 3))) * k1 + 5040 * W ^ 2 * D * k2


end
end Every.Band
