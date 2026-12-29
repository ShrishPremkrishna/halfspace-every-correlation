import Below.Small.CoefS
import Below.Copy.Interfaces
import Wide.StarMult

/-! # Where the integrals and the completion meet

The width is `w = 2.27 s`, `T = 2 π / w`, the cut is `R = 1/√s`, `l = .91`. `e_S = Ev km T R v S - 1`, `k = |S|`. -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
open Every.Band.Dual (Hr)
open Every.Erasure.Wide (km)
noncomputable section

/-- `T = 2 π / (2.27 s)` and `R = 1/√s`. -/
def Tw (s : ℝ) : ℝ := 2 * π / (2.27 * s)
def Rw (s : ℝ) : ℝ := 1 / √s

/-- The bound for `e_S`, both signs in one square: `L² + u² a²`, `L = .25 k (k + 2) s²`, `u² = (k/3)² (50/47)^(k+2)`. -/
def ESquare : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s : ℝ), 0 < s → s ≤ 0.02 → B4 v = s ^ 2 → ∑ i, v i ^ 2 = 1 →
  ∀ (l : ℕ) (S : Finset (Fin n)), 1 ≤ l → S.card = 2 * l + 1 → (2 * l + 1) * s ≤ 0.4 →
    (Ev km (Tw s) (Rw s) v S - 1) ^ 2 ≤ (0.25 * ((2 * l + 1) * (2 * l + 3)) * s ^ 2) ^ 2 + ((2 * l + 1) / 3) ^ 2 * (50 / 47) ^ (2 * l + 3) * aS v S ^ 2
/-- The mean of the majorant. -/
def MeanSmall : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s : ℝ), 0 < s → s ≤ 0.02 → B4 v = s ^ 2 → ∑ i, v i ^ 2 = 1 →
  EM km (Tw s) v ≤ k0 + 0.24 * B4 v
/-- The integrals `J_l`. -/
def JlSmall : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s : ℝ), 0 < s → s ≤ 0.02 → B4 v = s ^ 2 → ∑ i, v i ^ 2 = 1 →
  Jl km (Tw s) 0.91 v ≤ 1.4
/-- The tail beyond `R`, every cutoff `c`. -/
def TailSmall : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s : ℝ), 0 < s → s ≤ 0.02 → B4 v = s ^ 2 → ∑ i, v i ^ 2 = 1 → ∀ c : ℕ,
  ∑ S ∈ Mid n c, (1 / 2) ^ (S.card - 1) * (VM km (Tw s) v S - (1 + (Ev km (Tw s) (Rw s) v S - 1)) * Hr v S) ^ 2 ≤ 0.0001 ^ 2 * B4 v

end
end Every.Band.Small
