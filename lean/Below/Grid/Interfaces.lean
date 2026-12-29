import Below.Grid.Defs

/-! # The parts of the proof for middle fourth sums, as `Prop`s -/
namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small Wide
open scoped Nat
noncomputable section

/-- The scalar part. `θ` is indexed by the degree; `scal f v j - G_j` is `A_j`. -/
def ScalarPrice : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (d : ℝ), Strict a → k0 ≤ nx a → Dir (dir a) (√(BB a)) d → (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a →
  ∀ (N : ℕ) (P : ℝ), (N = 4 ∧ P = 0.00382 ∨ N = 5 ∧ √(BB a) ≤ 0.1 ∧ P = 0.0046 ∨ N = 6 ∧ √(BB a) ≤ 0.045 ∧ P = 0.0046) →
  ∀ θ : ℕ → ℝ, (∀ j ∈ Jn N, 0 ≤ θ j ∧ θ j ≤ bst 0.9 N j) →
  ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (scal (sgn a) (dir a) j - Erasure.aj j) ≤ P * BB a + 0.05 * (nx a - k0)

/-- The integrals. -/
def Damped : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s d H R : ℝ), Dir v s d → 0 < H → H ≤ 1 → (1 - d) / (1 - s) ≤ H ^ 2 → 0 < R →
  EM km (LH H s) v ≤ k0 + m0D H s d * s ^ 2 ∧ Jl km (LH H s) 0.91 v ≤ J0D H s ∧
  ∀ N, ∑ S ∈ Mid n (2 * N), (1 / 2) ^ (S.card - 1) * (VM km (LH H s) v S - (1 + (Ev km (LH H s) R v S - 1)) * Hr v S) ^ 2 ≤ TtD H R s ^ 2 * s ^ 2

/-- The range of `u`, `v'`, the two bounds of `1 + e_S` and the coefficients of `C_S`. -/
def Envelope : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s d : ℝ), Dir v s d → ∀ (S : Finset (Fin n)) (k : ℕ), S.card = k → 1 ≤ k →
  (0 ≤ uS v s S ∧ uS v s S ^ 2 / k ≤ wS v s S ∧ wS v s S ≤ uS v s S ^ 2 ∧ wS v s S ≤ 1 ∧ wS v s S ^ 2 ≤ uS v s S * d) ∧
  (∀ H R, 0 < H → 0 < R → s * R ^ 2 ≤ 3.42 → 2.27 * H * s * R ≤ 1.6 →
    evLo R s ((2.27 * H * s) ^ 2) (s ^ 3 * d) k (uS v s S) (wS v s S) ≤ Ev km (LH H s) R v S ∧ Ev km (LH H s) R v S ≤ evHi R s ((2.27 * H * s) ^ 2) k (uS v s S) (wS v s S)) ∧
  ∀ h, |PowerSeries.coeff h (Cs v S)| ≤ ec s (s * uS v s S) h

/-- The moments, with the improvements used in the rows. -/
def Moments6 : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s d : ℝ), Dir v s d → ∀ k, 3 ≤ k → ∀ i : Fin 6,
  (i ≠ 4 → lo6 s d k i ≤ Ek v k fun S => six k s (uS v s S) (wS v s S) i) ∧ (Ek v k fun S => six k s (uS v s S) (wS v s S) i) ≤ hi6 s d k i ∧
  (i ≠ 4 → 0 ≤ Ek v k fun S => six k s (uS v s S) (wS v s S) i)

end
end Every.Band.Grid
