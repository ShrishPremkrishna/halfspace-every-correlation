import Band.Seven.Abs

/-! # The fifth absolute moment -/
namespace Every.Band
open Real Finset Noise MeasureTheory Every.Erasure Every.Erasure.Wide
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}
variable (hv : ∑ i, v i ^ 2 = 1)
include hv

set_option maxHeartbeats 1600000 in
theorem abs5 {m M : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) (hj : ∃ i, |v i| = m) (hM : m ^ 2 ≤ M) (hM2 : M ≤ 2) :
    8 - 10 * (∑ i, v i ^ 4) + (8 / 3 - 120 * Jm M * Wm7 M) * (∑ i, v i ^ 6) - 60 * (1 / 144 + 6 * M / 540 + 15 * M ^ 2 / 2025) * (∑ i, v i ^ 4) ^ 2 ≤ (Ex fun x => |lin v x| ^ 5) / k0 := by
  have T4 := Tl_int hv hm h hj hM hM2
  have T6 := Tl_int2 hm hM T4
  have pt := fun {t : ℝ} (ht : 0 < t) => pointwise hv hm h hM ht
  have m2 := RC_mean v 2
  have g1 : HI (fun t => GR 1 t / t ^ 2) √(π / 2) := by have := GR_int 1; generalize √(π / 2) = S at *; norm_num [dbl] at this; exact this
  have g3 : HI (fun t => GR 3 t / t ^ 6) (√(π / 2) / 15) := by have := GR_int 3; generalize √(π / 2) = S at *; norm_num [dbl] at this; exact this
  have k1 : 2 / π * √(π / 2) = k0 := k0_half2
  have k2 := tauM_eq (M := M)
  have k3 : 0 < k0 := by unfold k0; positivity
  have rc := fun t => RC3_mean hv t
  generalize ∑ i, v i ^ 4 = B at *
  generalize ∑ i, v i ^ 6 = D at *
  generalize tauM M = τ at *
  generalize Jm M = J at *
  generalize Wm7 M = W at *
  have hp := pi_pos
  have G1 : ∀ t, GR 1 t = 1 - exp (-t ^ 2 / 2) := fun t => by rw [← exp_form]; simp [GR]
  have R := (((g3.sub (g1.mul (B / 12))).add (Mo0.mul (D / 45))).sub (((Mo2.mul (1 / 144)).add (Mo4.mul (2 * M / 540))).add (Mo6.mul (M ^ 2 / 2025)) |>.mul (B ^ 2 / 2))).sub ⟨T6.1, rfl⟩
  have hle := R.le m2 fun t ht => by
    have := pt ht
    simp only [Mo]
    rw [show 2 + 1 = 3 by rfl, rc, G1, le_div_iff₀ (by positivity)]
    generalize Tl m v t = T at *
    generalize exp (-t ^ 2 / 2) = N at *
    have e : (GR 3 t / t ^ 6 - B / 12 * ((1 - N) / t ^ 2) + D / 45 * (t ^ 0 * N) - B ^ 2 / 2 * (1 / 144 * (t ^ 2 * N) + 2 * M / 540 * (t ^ 4 * N) + M ^ 2 / 2025 * (t ^ 6 * N)) - T / t ^ (4 + 2)) * t ^ (2 * 2 + 2) =
      GR 3 t - B * t ^ 4 / 12 + (N * (B * t ^ 4 / 12 + D * t ^ 6 / 45) - B ^ 2 / 2 * (N * (t ^ 4 / 12 + M * t ^ 6 / 45) ^ 2) - T) := by field_simp; ring
    refine (le_of_eq e).trans ?_; linarith
  have h2 := mul_le_mul_of_nonneg_left ((sub_le_sub_left T6.2 _).trans hle) (show 0 ≤ 2 / π * 120 by positivity)
  rw [le_div_iff₀ k3]
  have e1 : ∀ E : ℝ, 2 / π * 120 * (π / 2 / (2 * 2 + 1).factorial * E) = E := fun E => by norm_num [Nat.factorial]; field_simp
  rw [e1] at h2
  refine le_trans (le_of_eq ?_) h2
  linear_combination -(120 * (1 / 15 - B / 12 + D / 45 - B ^ 2 / 2 * (1 / 144 + 2 * M / 540 * 3 + M ^ 2 / 2025 * 15))) * k1 + 120 * W * D * k2

end
end Every.Band
