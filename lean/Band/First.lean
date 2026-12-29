import Band.Interfaces

/-! # The level-one theorem from the bound `W_0 + W_1 ≥ 2/π` for every halfspace

For a strict homogeneous sign the mean is zero, so the first coefficients alone have at least this weight. -/
namespace Every.Band
open Real Finset Noise Every.Erasure

/-- The bound for the mean and the first coefficients of every halfspace. -/
def FirstTwo : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
  2 / π ≤ (Ex (threshold a s b)) ^ 2 + ∑ i, (Ex fun x => threshold a s b x * sg (x i)) ^ 2

theorem levelOne_of_first (H : FirstTwo) : LevelOne := fun n a ha => by
  have h := H n a 0 1 (Or.inl rfl)
  have e : threshold a 0 1 = sgn a := funext fun x => by simp [threshold, sgn, ha x]
  have z : Ex (sgn a) = 0 := by
    rw [← coeff_empty]
    exact coeff_odd (fun x => by simp only [sgn]; rw [lin_opp, Real.sign_neg]) (by simp)
  rw [e, z] at h
  rw [k0, nx]
  refine sqrt_le_sqrt (h.trans (le_of_eq ?_))
  rw [zero_pow two_ne_zero, zero_add]
  exact sum_congr rfl fun i _ => by rw [coeff_single]

end Every.Band
