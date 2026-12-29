import Band.Need.Form

/-! # The statement of the polar bound for the inverse noise norm

`Every.Need.DD ρ l v` is the spectral sum `∑ ρ^|A| ψ̂(A)²` of the test function; `ρ = 1/r`, `l = (1-r²)/r²`. -/
noncomputable section
namespace Band
open Real

/-- The coefficient of `B = ∑ v i ^ 4` in the expansion. -/
def Jr (r : ℝ) : ℝ := 2/π*(r/√(1-r^2))*r^2*(1-2*r^2)/6

/-- The inverse bound at `r`, for every finite unit vector with `∑ v i ^ 4 ≤ C`. -/
def Polar (r C R : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ (v : Fin n → ℝ), ∑ i, v i^2 = 1 → ∑ i, v i^4 ≤ C →
    Every.Need.DD (1/r) ((1-r^2)/r^2) v ≤ 2/π*arcsin r+(Jr r+R)*∑ i, v i^4

lemma Polar.mono {r C R C' R' : ℝ} (h : Polar r C R) (hC : C' ≤ C) (hR : R ≤ R') : Polar r C' R' := by
  intro n v hv hB
  have h0 : 0 ≤ ∑ i, v i^4 := Finset.sum_nonneg fun i _ => by positivity
  have := mul_le_mul_of_nonneg_right hR h0
  linarith [h v hv (hB.trans hC)]

end Band
