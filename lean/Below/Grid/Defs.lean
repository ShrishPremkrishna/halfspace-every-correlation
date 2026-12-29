import Below.Copy.Interfaces
import Below.One.Interfaces
import Below.Small.CoefS
import Wide.StarMult

/-! # Notation for middle fourth sums

`v` is a unit vector, `B = B4 v = s²`, `D = D6 v = s³ d`. For a set `S` of `k` coordinates `u = a_S / s`, `v' = b_S / B` (`aS`, `bS` of Below/Small/CoefS).
The multiplier is `km`; at the width `w = 2.27 H s` its frequency is `L = 2 π / w`. -/
namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small Wide
open scoped Nat
noncomputable section
variable {n : ℕ}

structure Dir (v : Fin n → ℝ) (s d : ℝ) : Prop where
  unit : ∑ i, v i ^ 2 = 1
  s0 : 0 < s
  s1 : s ≤ 0.13
  B : B4 v = s ^ 2
  D : D6 v = s ^ 3 * d

/-- `u` and `v'`. -/
def uS (v : Fin n → ℝ) (s : ℝ) (S : Finset (Fin n)) : ℝ := aS v S / s
def wS (v : Fin n → ℝ) (s : ℝ) (S : Finset (Fin n)) : ℝ := bS v S / s ^ 2

/-! ## The moments -/

/-- `P_j^+`: the upper bound of the probability that `j` draws are distinct. -/
def av (s d : ℝ) (j : ℕ) : ℝ := min 1 (1 - j.choose 2 * s ^ 2 + 2 * j.choose 3 * (s ^ 3 * d) + 3 * j.choose 4 * (s ^ 2) ^ 2)
/-- The upper bound of `[u] / (k s)` and `[v'] / (k s d)`. -/
def cU (s d : ℝ) (k : ℕ) : ℝ :=
  min (1 - (1 - (1 - s) ^ (k - 1)) * d) (av s d (k - 1) - (k - 1) * s * d * max 0 ((1 - s) ^ (k - 2) - (k - 2).choose 2 * s ^ 2))
/-- The six functions; the fifth in the form affine in `v'`. -/
def six (k : ℕ) (s u w : ℝ) : Fin 6 → ℝ :=
  ![1, u, w, u ^ 2 - w, (1 - 2 / k ^ 2) * u ^ 3 - (3 - 4 / k) * (u * w), (u - k * s) ^ 2]
/-- Their bounds. The lower ones may be replaced by zero. The fifth has only an upper bound. -/
def lo6 (s d : ℝ) (k : ℕ) : Fin 6 → ℝ :=
  ![1 - k.choose 2 * s ^ 2, k * s * (1 - (k - 1) * s * d - (k - 1).choose 2 * s ^ 2), k * s * d * (1 - (k - 1) * s - (k - 1).choose 2 * s ^ 2),
    k * (k - 1) * s ^ 2 * ((1 - d) * (1 - (k - 2).choose 2 * s ^ 2) - 2 * (k - 2) * s * d), 0, 0]
def hi6 (s d : ℝ) (k : ℕ) : Fin 6 → ℝ :=
  ![av s d k, k * s * cU s d k, k * s * d * cU s d k, k * (k - 1) * s ^ 2 * (1 - d ^ 2) * av s d (k - 2), k * (k - 1) * (k - 2) * s ^ 3 * av s d (k - 3), k * s * (d - s)]

/-! ## The integrals and the predictor -/

/-- `L = 2 π / (2.27 H s)`. -/
def LH (H s : ℝ) : ℝ := 2 * π / (2.27 * H * s)
def mu0 (H s t : ℝ) : ℝ := t ^ 2 * max (Sc (s ^ 2 * t ^ 2)) ((1 - s) * Sc (H ^ 2 * s ^ 2 * t ^ 2))
/-- `J_0`, `m_0`, `T`. The multiplier vanishes from `L` on. -/
def J0D (H s : ℝ) : ℝ := 1 / π * ∫ t in Set.Ioi (0 : ℝ), km (t / LH H s) * exp (-((1 - 0.91) * mu0 H s t / 2))
def m0D (H s d : ℝ) : ℝ := k0 * ((2.27 * H) ^ 2 / 24 + 1 / 12 + 0.105 * (s * d)) +
  2 / π / s ^ 2 * ∫ t in Set.Ioi (π / (2 * √s)), km (t / LH H s) * exp (-(mu0 H s t / 2)) / t ^ 2
def TtD (H R s : ℝ) : ℝ := √2 * (2 / π) / s * ∫ t in Set.Ioi R, km (t / LH H s) * exp (-(mu0 H s t / 4)) / t

/-- `J_i'`, `a = s u`. -/
def Ji (R : ℝ) (k i : ℕ) (a : ℝ) : ℝ := k0 / ((k - 2)‼ : ℕ) * ∫ x in (0 : ℝ)..R, x ^ (k - 1 + 2 * i) * exp (-(x ^ 2 / 2)) * exp (a * x ^ 2 / 3)
/-- The two bounds of `1 + e_S`; `c = w²`, `Q` any bound of the sum of the cubes off `S`. -/
def evLo (R s c Q : ℝ) (k : ℕ) (u w : ℝ) : ℝ := Ji R k 0 (s * u) - c * Ji R k 1 (s * u) / 24 - (s ^ 2 * (1 - w) / 12 + 0.008 * (s ^ 2 * w)) * Ji R k 2 (s * u) - 0.041 * Q * Ji R k 3 (s * u)
def evHi (R s c : ℝ) (k : ℕ) (u w : ℝ) : ℝ :=
  Ji R k 0 (s * u) - c * Ji R k 1 (s * u) / 40 - s ^ 2 * (1 - w) * (Ji R k 2 (s * u) - c * Ji R k 3 (s * u) / 40) / 12 + (s ^ 2 * (1 - w)) ^ 2 * Ji R k 4 (s * u) / 288

/-- The coefficients of `exp (∑ L_i y^i)`, `L_i = s^i |[z^i] F_0| + a s^(i-1) |[z^i] T_0|`. -/
def Lc (s a : ℝ) (i : ℕ) : ℝ := s ^ i * |PowerSeries.coeff i F0s| + a * s ^ (i - 1) * |PowerSeries.coeff i T0s|
def exc (Λ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (∑ i : Fin (j + 1), ((i : ℕ) + 1) * Λ (i + 1) * exc Λ (j - i)) / (j + 1)
decreasing_by omega
def ec (s a : ℝ) : ℕ → ℝ := exc (Lc s a)

end
end Every.Band.Grid
