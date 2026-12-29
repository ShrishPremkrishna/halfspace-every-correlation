import Below.Copy.Defs

/-! # The interpolation, the square on a noisy copy, the Hermite tests and the completion, as `Prop`s; the proofs are collected in `Below/Copy/Final.lean`

The constants are free: `t`, `q`, `N`, the width, `l`, the completion `g`. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual OP Wide
open scoped Nat
noncomputable section

/-- The interpolation. Both bounds of (1.1) and failure at `r`; the paper has `t = 1/2`, `q = .9`, `n = 2 N`, `j = 2 i + 1`. `Dq` is any upper bound `≥ 0` of the difference at `q`; at `q = 1` it is 0. -/
def Secant : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r t q Dq : ℝ) (N : ℕ), k0 ≤ nx a → 7 / (3 * π) ≤ nx a ^ 2 + lev (sgn a) 3 →
  0 < r → r < t → t < q → q ≤ 1 → stab r (sgn a) ≤ G r → 3 ≤ N → 0 ≤ Dq → stab q (sgn a) / q - G q / q ≤ Dq →
  stab t (sgn a) / t - G t / t ≤ (t / q) ^ (2 * N) * Dq + (∑' i : ℕ, ((t / q) ^ (2 * N) * q ^ (2 * (N + i)) - t ^ (2 * (N + i))) * Erasure.aj (2 * (N + i) + 1)) +
    ∑ i ∈ Ico 3 N, (1 - (t / q) ^ (2 * (N - i))) * t ^ (2 * i) * max (lev (sgn a) (2 * i + 1) - Erasure.aj (2 * i + 1)) 0

/-- One square in all degrees, for every multiplier, every direction and every `|f| ≤ 1`. -/
def CopySquare : Prop := ∀ (m : ℝ → ℝ), Mult m → ∀ (T l : ℝ), 0 < T → 0 < l → l ≤ 1 → ∀ (n : ℕ) (v : Fin n → ℝ) (f : Cube n → ℝ), (∀ x, |f x| ≤ 1) →
  ∑ S, l ^ S.card * (coeff f S - VM m T v S) ^ 2 ≤ 4 * Jl m T l v * (EM m T v - Ex fun x => f x * lin v x)

/-- The damping. In the second bound `M` is `M s` of the paper, at least the largest `v_i²`. -/
def Damping : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → ∀ t : ℝ, t ^ 2 * Sc (B4 v * t ^ 2) ≤ mus v t ∧
  ∀ M : ℝ, (∀ i, v i ^ 2 ≤ M) → B4 v < M → (1 - B4 v / M) * t ^ 2 * Sc ((B4 v * M - ∑ i, v i ^ 6) / (M - B4 v) * t ^ 2) ≤ mus v t

/-- The second bound with `B = s²`, `D = s³ d`, `h = H²`. -/
def DampingD : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (s d h : ℝ), ∑ i, v i ^ 2 = 1 → 0 < s → s < 1 → B4 v = s ^ 2 → ∑ i, v i ^ 6 = s ^ 3 * d → (1 - d) / (1 - s) ≤ h →
  ∀ t : ℝ, (1 - s) * t ^ 2 * Sc (h * s ^ 2 * t ^ 2) ≤ mus v t

/-- The coefficients of the Hermite tests, every odd `j`. -/
def Projections : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → ∀ j, Odd j → ∀ S : Finset (Fin n),
  coeff (fun x => Ph j (lin v x)) S = if S.card ≤ j then Hr v S * (((j - 2)‼ : ℕ) / ((S.card - 2)‼ : ℕ)) * PowerSeries.coeff ((j - S.card) / 2) (Cs v S) else 0

/-- The Hermite test, every odd `j`, every `f`. -/
def LevelSplit : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → ∀ (f : Cube n → ℝ) (j : ℕ), Odd j →
  lev f j = 2 * (Ex fun x => f x * Ph j (lin v x)) - 2 * (∑ S, Hr v S * coeff (fun x => Ph j (lin v x)) S) + (∑ S : Finset (Fin n) with S.card = j, Hr v S ^ 2) +
    (∑ S : Finset (Fin n) with S.card = j, (coeff f S - Hr v S) ^ 2) - 2 * ∑ S : Finset (Fin n) with S.card < j, (coeff f S - Hr v S) * coeff (fun x => Ph j (lin v x)) S

/-- The predictor `V⁰ = (1 + e) H` with `1 + e_S = Ev`, and its Gaussian form in the one-coordinate factors `Tl 1`, `Fl 1` of `Band/Dual/Interfaces`. -/
def Predictor : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (m : ℝ → ℝ) (T R : ℝ) (S : Finset (Fin n)), V0 m T R v S = (1 + (Ev m T R v S - 1)) * Hr v S ∧
  (∑ i, v i ^ 2 = 1 → ∀ t : ℝ, (∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i) =
    exp (-t ^ 2 / 2) * ((∏ i ∈ S, Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2)))

/-- The tail `V - V⁰`. `T_*² s²` of the paper is `τ⁻¹` times the right side at `τ = 1/2`. -/
def TailNorm : Prop := ∀ (m : ℝ → ℝ), Mult m → ∀ (T R τ : ℝ), 0 < T → 0 < R → 0 ≤ τ → τ ≤ 1 → ∀ (n : ℕ) (v : Fin n → ℝ),
  ∑ S, τ ^ S.card * (VM m T v S - V0 m T R v S) ^ 2 ≤ (2 / π * ∫ t in Set.Ioi R, m (t / T) * (exp (-((1 - τ) * mus v t / 2)) / t)) ^ 2

/-- The mean of the majorant, `1 - m s ≤ c s²` (`c = π²/6` for `km`; then `c / T² = w²/24`), any `L` with `|v_i| L ≤ π/2`. -/
def MeanBound : Prop := ∀ (m : ℝ → ℝ), Mult m → ∀ (T L c : ℝ), 0 < T → 0 < L → (∀ s, 0 < s → 1 - m s ≤ c * s ^ 2) → ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 →
  (∀ i, |v i| * L ≤ π / 2) → EM m T v ≤ k0 * (1 + c / T ^ 2 + B4 v / 12 + 0.105 * ∑ i, v i ^ 6) + 2 / π * ∫ t in Set.Ioi L, m (t / T) * exp (-(mus v t / 2)) / t ^ 2

/-- The interpolation at `n = 2 N`: under failure there are multipliers `0 ≤ θ ≤ b^*` with `δ ≤ R_n + β_7 P_n`. -/
def SecantPick : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r q E : ℝ) (N : ℕ), k0 ≤ nx a → 7 / (3 * π) ≤ nx a ^ 2 + lev (sgn a) 3 → 0 < r → r < 1 / 2 → 1 / 2 < q → q ≤ 1 →
  stab r (sgn a) ≤ G r → 3 ≤ N → 0 ≤ E → stab q (sgn a) / q - G q / q ≤ E →
  ∃ θ : ℕ → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ bst q N j) ∧ stab (1 / 2) (sgn a) / (1 / 2) - G (1 / 2) / (1 / 2) ≤ Rn q N E + bet q N 7 * Pn (sgn a) N θ

/-- `R_6 (1, 0) < .00274`. -/
def RnSix : Prop := Rn 1 3 0 < 0.00274

/-- The coefficients `a_{jh}` of `Φ_j`, and `D_j = A_j + ‖F_j‖² - 2 ∑_{3 ≤ k < j} ⟨F_k, (Φ_j)_k⟩` with `A_j = scal f v j - G_j`. -/
def HermiteSum : Prop := ∀ (m : ℕ) (u : ℝ), Ph (2 * m + 1) u =
  k0 * ∑ h ∈ range (m + 1), (-1) ^ h * ((2 * m + 1 - 2)‼ : ℕ) / ((2 * h + 1)! * 2 ^ (m - h) * (m - h)! : ℝ) * u ^ (2 * h + 1)
def LevelScal : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → ∀ (f : Cube n → ℝ) (j : ℕ), Odd j → 3 ≤ j →
  lev f j = scal f v j + (∑ S : Finset (Fin n) with S.card = j, (coeff f S - Hr v S) ^ 2) - 2 * ∑ S ∈ Mid n j, (coeff f S - Hr v S) * coeff (fun x => Ph j (lin v x)) S

/-- All degrees together, at `n = 2 N`, for every multiplier `m` and every `|f| ≤ 1`; `T = 2 π / w`, `ξ = E f U - κ`. -/
def LevelsFromCopy : Prop := ∀ (m : ℝ → ℝ), Mult m → ∀ (T l q ρ ν m0 J0 Tt : ℝ) (N : ℕ), 0 < T → 0 < l → l ≤ 1 → 1 / 2 < q → 0 < ρ → 0 < ν → 0 ≤ J0 →
  (∀ k, 3 ≤ k → k < 2 * N → bst q N k < gk l ρ ν k) → ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → ∀ f : Cube n → ℝ, (∀ x, |f x| ≤ 1) →
  ∀ θ : ℕ → ℝ, (∀ j ∈ Jn N, θ j ≤ bst q N j) → ∀ e : Finset (Fin n) → ℝ, EM m T v ≤ k0 + m0 * B4 v → Jl m T l v ≤ J0 →
  ∑ S ∈ Mid n (2 * N), (1 / 2) ^ (S.card - 1) * (VM m T v S - (1 + e S) * Hr v S) ^ 2 ≤ Tt ^ 2 * B4 v →
  Pn f N θ ≤ (∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (scal f v j - Erasure.aj j)) +
    4 * ρ * J0 / (64 * l ^ 7) * (m0 * B4 v - ((Ex fun x => f x * lin v x) - k0)) + ν * Tt ^ 2 * B4 v +
    ∑ i ∈ Ico 1 N, (1 / 2) ^ (2 * i) * Erasure.aj (2 * i + 1) * Ek v (2 * i + 1) fun S => pk (bst q N S.card) (gk l ρ ν S.card) (e S) (zP v N θ S)

end
end Every.Band.Copy
