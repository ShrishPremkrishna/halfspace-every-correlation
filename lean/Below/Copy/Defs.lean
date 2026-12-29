import Wide.StarLemma
import Band.Dual.Interfaces
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Exp

/-! # Definitions for the square on a noisy copy and its Hermite projections

`v` is the first direction, `b_i = v_i²`, `B = B4 v`, `D = ∑ v_i ^ 6`, `κ = k0`, `H = Hr v`, `G_i = Erasure.aj (2 i + 1)`. A majorant is given by its multiplier `m` on `[0, 1]`
(`Wide.Mult`; the one of the paper is `Wide.km`, `Wide.kmult`), at the frequency `T = 2 π / w`. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual MeasureTheory
open scoped PowerSeries
open scoped Nat
noncomputable section
variable {n : ℕ}

/-! ## The square -/

/-- `μ (t) = ∑ sin² (t v_i)`. -/
def mus (v : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, sin (t * v i) ^ 2
/-- The damped integral `J`. -/
def Jl (m : ℝ → ℝ) (T l : ℝ) (v : Fin n → ℝ) : ℝ := 1 / π * ∫ t in Set.Ioi (0 : ℝ), m (t / T) * exp (-((1 - l) * mus v t / 2))
/-- `E M (U)` for the majorant `M` with the multiplier `m`. -/
def EM (m : ℝ → ℝ) (T : ℝ) (v : Fin n → ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - m (t / T) * ∏ i, cos (t * v i)) / t ^ 2
/-- The coefficients `V` of `M' (U)`. -/
def VM (m : ℝ → ℝ) (T : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  2 / π * ∫ t in Set.Ioi (0 : ℝ), m (t / T) * (Noise.coeff (fun x => sin (t * lin v x)) S / t)
/-- `S` of the paper: the squared cardinal sine of `√y` up to `y = π²`, zero beyond. -/
def Sc (y : ℝ) : ℝ := if y ≤ π ^ 2 then sinc √y ^ 2 else 0

/-! ## The Hermite tests -/

/-- `F_0 (y) = e^(y/2) cos √y` and `T_0 (y) = e^(y/2) sinc √y` as power series. -/
def F0s : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) * PowerSeries.mk fun i => (-1) ^ i / ((2 * i)! : ℝ)
def T0s : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) * PowerSeries.mk fun i => (-1) ^ i / ((2 * i + 1)! : ℝ)
/-- `C_S (y)`. -/
def Cs (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ⟦X⟧ := ∏ i, PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s)
/-- `He_j (u) / j!`. -/
def hj (j : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range (j / 2 + 1), (-1 / 2) ^ i / (i ! : ℝ) * (u ^ (j - 2 * i) / ((j - 2 * i)! : ℝ))
/-- `κ P_j`, `P_j = (-1)^((j-1)/2) (j-2)!! He_j / j!`; `Φ_j = Ph j (lin v x)`. -/
def Ph (j : ℕ) (u : ℝ) : ℝ := k0 * (-1) ^ ((j - 1) / 2) * ((j - 2)‼ : ℕ) * hj j u

/-! ## The truncated predictor -/

/-- `V⁰`: the coefficients of `M' (U)` integrated up to the frequency `R` only. -/
def V0 (m : ℝ → ℝ) (T R : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  2 / π * ∫ t in Set.Ioc (0 : ℝ) R, m (t / T) * (Noise.coeff (fun x => sin (t * lin v x)) S / t)
/-- `1 + e_S`, the factor of `V⁰` against `H`. -/
def Ev (m : ℝ → ℝ) (T R : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  k0 / ((S.card - 2)‼ : ℕ) * ∫ t in Set.Ioc (0 : ℝ) R, m (t / T) * (t ^ (S.card - 1) * ((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i)))

/-- `z_S`: the linear terms of all the levels above `|S|`. `u j ≥ 0` is the multiplier of the level `j`, `w k > 0` the weight of the degree `k`. -/
def zS (v : Fin n → ℝ) (J : Finset ℕ) (u w : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ J with S.card < j, u j / w S.card * (((j - 2)‼ : ℕ) / ((S.card - 2)‼ : ℕ)) * PowerSeries.coeff ((j - S.card) / 2) (Cs v S)
/-- The scalar part of the Hermite test at the level `j`, with the linear term of the first degree. -/
def scal (f : Cube n → ℝ) (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  2 * (Ex fun x => f x * Ph j (lin v x)) - 2 * (∑ S, Hr v S * Noise.coeff (fun x => Ph j (lin v x)) S) + (∑ S : Finset (Fin n) with S.card = j, Hr v S ^ 2) -
    2 * ∑ i, (Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph j (lin v x)) {i}

/-! ## The interpolation and all degrees together; the paper has `n = 2 N` for the cutoff -/

/-- The sets with `3 ≤ |S| < c`. -/
def Mid (n c : ℕ) : Finset (Finset (Fin n)) := univ.filter fun S => 3 ≤ S.card ∧ S.card < c
/-- The odd degrees `7 ≤ j < 2 N`. -/
def Jn (N : ℕ) : Finset ℕ := (Ico 3 N).image fun i => 2 * i + 1
/-- `β_j`, `b_j^*`, `R_n (q, E)` (the sums over `j > n` in closed form) and `P_n`. -/
def bet (q : ℝ) (N j : ℕ) : ℝ := 1 - (1 / 2 / q) ^ (2 * N + 1 - j)
def bst (q : ℝ) (N j : ℕ) : ℝ := if j ∈ Jn N then bet q N j / bet q N 7 else 0
def Rn (q : ℝ) (N : ℕ) (E : ℝ) : ℝ := (1 / 2 / q) ^ (2 * N) * E +
  ((1 / 2 / q) ^ (2 * N) * (G q / q - ∑ i ∈ range N, Erasure.aj (2 * i + 1) * q ^ (2 * i)) - (G (1 / 2) / (1 / 2) - ∑ i ∈ range N, Erasure.aj (2 * i + 1) * (1 / 2) ^ (2 * i)))
def Pn (f : Cube n → ℝ) (N : ℕ) (θ : ℕ → ℝ) : ℝ := ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (lev f j - Erasure.aj j)
/-- `[φ]_k`: the mean over `k` independent draws of law `b_i = v_i²`, zero on collisions, `φ` of the unordered set otherwise. -/
def Ek (v : Fin n → ℝ) (k : ℕ) (F : Finset (Fin n) → ℝ) : ℝ := (k ! : ℝ) * ∑ S ∈ Erasure.lev n k, (∏ i ∈ S, v i ^ 2) * F S
/-- `z_S`. -/
def zP (v : Fin n → ℝ) (N : ℕ) (θ : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ Jn N with S.card < j, θ j * (1 / 2) ^ (j - S.card) * (((j - 2)‼ : ℕ) / ((S.card - 2)‼ : ℕ)) * PowerSeries.coeff ((j - S.card) / 2) (Cs v S)
/-- `g_k`. -/
def gk (l ρ ν : ℝ) (k : ℕ) : ℝ := (1 / (ρ * ((2 * l) ^ k / (2 * l) ^ 7)) + 1 / ν)⁻¹
/-- `p_k (e, z)`. -/
def pk (b g e z : ℝ) : ℝ := b * e ^ 2 - 2 * e * z + (b * e - z) ^ 2 / (g - b)

end
end Every.Band.Copy
