import Erasure.Halfspace

/-!
# The parts of the proof for 1/2 ≤ r ≤ 9/10 

Every input as a `Prop`, no proofs. `K = 2/π`, `k0 = √(2/π)` (`κ`), `G r = 2/π * arcsin r`, `B4 v = ∑ v i ^ 4`, `stab r f = ∑ r^|A| (coeff f A)^2`.
`a` are the weights of a strict homogeneous sign: `∀ x, lin a x ≠ 0`. Its signs are arbitrary (no orientation).
-/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ}

/-! ## A sign and its first coefficients -/

/-- The strict homogeneous sign. -/
def sgn (a : Fin n → ℝ) (x : Cube n) : ℝ := Real.sign (lin a x)
/-- `x`, the norm of the first coefficients. -/
def nx (a : Fin n → ℝ) : ℝ := √(∑ i, coeff (sgn a) {i} ^ 2)
/-- `v`, the first coefficients divided by `x`. -/
def dir (a : Fin n → ℝ) (i : Fin n) : ℝ := coeff (sgn a) {i} / nx a
/-- `B` of a sign. The maximum `m` is always used as `∀ i, |dir a i| ≤ m` or `∀ i, dir a i ^ 2 ≤ M`. -/
def BB (a : Fin n → ℝ) : ℝ := B4 (dir a)
/-- `W_j`, the squared weight of level `j`. -/
def lev (f : Cube n → ℝ) (j : ℕ) : ℝ := ∑ A : Finset (Fin n) with A.card = j, coeff f A ^ 2
def Strict (a : Fin n → ℝ) : Prop := ∀ x, lin a x ≠ 0
/-- The inequality fails for this sign. -/
def Failure (r : ℝ) (a : Fin n → ℝ) : Prop := Strict a ∧ stab r (sgn a) ≤ G r

/-- The level-one theorem: `x ≥ κ`. -/
def LevelOne : Prop := ∀ (n : ℕ) (a : Fin n → ℝ), Strict a → k0 ≤ nx a
/-- The start: no large first coefficient. -/
def SmallMax : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r : ℝ), 1 / 2 < r → r ≤ 9 / 10 → Failure r a → ∀ i, |dir a i| ≤ 0.628

/-! ## The inverse bound -/

def sig (r : ℝ) : ℝ := r / √(1 - r ^ 2)
/-- `ψ(y) = 2 Φ(σ y) - 1` by its sine integral, `l = σ^(-2) = 1/r^2 - 1`. The same text as `Every.Need.psi`. -/
def psi (l y : ℝ) : ℝ := 2 / π * ∫ t in Set.Ioi (0 : ℝ), exp (-(l * t ^ 2 / 2)) * (sin (t * y) / t)
def ell (r : ℝ) : ℝ := (1 / r) ^ 2 - 1
/-- `D_r(v)`. It is `Every.Need.DD (1/r) ((1/r)^2-1) v`, for which there is `Every.Need.form`. -/
def DD (r : ℝ) (v : Fin n → ℝ) : ℝ := ∑ A, (1 / r) ^ A.card * coeff (fun x => psi (ell r) (lin v x)) A ^ 2
def JJ (r : ℝ) : ℝ := 2 / π * sig r * r ^ 2 * (1 - 2 * r ^ 2) / 6

/-- The inverse bound. -/
def Polar (r C R : ℝ) : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → B4 v ≤ C → DD r v ≤ G r + (JJ r + R) * B4 v

/-! ## The mean of `χ`, and the sum with the inverse bound -/

/-- `χ(y) = κσ|y| - |ψ(y)|`. -/
def chi (r y : ℝ) : ℝ := k0 * sig r * |y| - |psi (ell r) y|
/-- `E χ(N)`, `N` standard normal. -/
def chiN (r : ℝ) : ℝ := 2 / π * sig r - G r
/-- The mean of `χ`. -/
def ChiBound (r C Xi : ℝ) : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → B4 v ≤ C →
  2 * ((Ex fun x => chi r (lin v x)) - chiN r) ≤ (-JJ r + 2 * k0 * sig r * Xi) * B4 v
/-- The inverse bound and the mean of `χ` together, with `Ω = R + 2κσΞ`. -/
def Joint (r C W : ℝ) : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → B4 v ≤ C →
  DD r v - G r + 2 * ((Ex fun x => chi r (lin v x)) - chiN r) ≤ W * B4 v

/-! ## The mask

`p = (1-r)/2`, `t = 2p = 1-r`, `Δ = 2r-1`. The predictor of the mask gives a number `y = Q_1·v` and a loss `L`, both independent of `g`. -/

def tail (t : ℝ) (f : Cube n → ℝ) : ℝ := ∑ A : Finset (Fin n) with 3 ≤ A.card, t ^ (A.card - 2) * coeff f A ^ 2
/-- `Γ = G(√p)/√p`. -/
def Gam (r : ℝ) : ℝ := G √((1 - r) / 2) / √((1 - r) / 2)
def U0 (r : ℝ) : ℝ := k0 * (1 - 1 / (2 * (1 - 15 * max 0 ((1 - r) / 2 - 1 / 6) ^ 2)))
def u0 (r M : ℝ) : ℝ := max 0 (k0 / ((1 - r) / 2) * ((1 - 3 * ((1 - r) / 2)) / 24 - 0.0021 * M / ((1 - r) / 2)))
def ust (r M : ℝ) : ℝ := min M ((2 * r - 1) / (2 * r))
def Fst (r M : ℝ) : ℝ := 1 + (r / (1 - r) - 1) * ust r M - r / (1 - r) * ust r M ^ 2

/-- The mask inequality with the price of the mask before it is minimized. Division by `B` is allowed: `B > 0`.
Without the failure it is false: one bit at `r = 1/2` has `y = √p`, no tail, and `Gam = 2/3 > 1/2` for large `g`. -/
def Mask : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r C M : ℝ), 1 / 2 ≤ r → r ≤ 9 / 10 → Failure r a → BB a ≤ C → (∀ i, dir a i ^ 2 ≤ M) →
  ∃ y L : ℝ, 0 ≤ L ∧ u0 r M * BB a ≤ k0 - y ∧
    r * BB a * max 0 (U0 r - (C + (1 - r) / r) * ((k0 - y) / BB a)) ^ 2 ≤ (1 - r) * Fst r M * L ∧
    ∀ g > 0, Gam r ≤ nx a * y + g * tail (1 - r) (sgn a) + (1 - r) / (4 * g) * (2 / 3 - y ^ 2 - L)

/-- `g = 1/4 + η(r - 1/2)`. -/
def gg (r η : ℝ) : ℝ := 1 / 4 + η * (r - 1 / 2)
/-- `P` is at most the price of the mask. From `Mask`, `x ≥ κ`: the loss of `δ`, `L` in `Mask` is at least `(2r-1) B P`. -/
def Price (r C M η P : ℝ) : Prop := ∀ u, u0 r M ≤ u →
  P ≤ (1 / 4 + η / 2) * k0 / gg r η * u + r / (4 * gg r η * (2 * r - 1) * Fst r M) * max 0 (U0 r - (C + (1 - r) / r) * u) ^ 2

/-! ## The degree-seven test -/

def L3 (b e c : ℝ) : ℝ := b / 3 + e / 2 + 5 * c / 8
def L5 (e c : ℝ) : ℝ := e / 20 + c / 8
def L7 (c : ℝ) : ℝ := c / 168
/-- The moment constant. -/
def Jm (M : ℝ) : ℝ := k0 * ((2 / π) ^ 5 * exp (-(π ^ 2 / (8 * M))) / √M) + (1 + 28.4 * M / π ^ 2) / 45
def Wm7 (M : ℝ) : ℝ := 4 * M / π ^ 2
def A2 (b e c M : ℝ) : ℝ := (e + 11 * M * c / 3) ^ 2 / b
def feeX (b e c M : ℝ) : ℝ :=
  4 * e / 5 - 2 * c / 3 + (6 * Jm M - 2 / 15) * L3 b e c + (120 * Jm M * Wm7 M - 8 / 3) * L5 e c + (112 + 5040 * Jm M * Wm7 M ^ 2) * L7 c
  + (b / 3 - 2 * e + 2 * c + A2 b e c M / 2) + (3 * e / 2 - 5 * c + 25 * c ^ 2 / (24 * e)) + 25 * c / 8
def feeZ (b e c M C : ℝ) : ℝ :=
  -5 * c / 6 + 3 * (3 / 144 + 30 * M / 540 + 105 * M ^ 2 / 2025) * L3 b e c + 60 * (1 / 144 + 6 * M / 540 + 15 * M ^ 2 / 2025) * L5 e c
  + 2520 * (1 / 144 + 2 * M / 540 + 3 * M ^ 2 / 2025) * L7 c
  + (-e + 2 * c * (5 / 6 + 5 / 8) + A2 b e c M - 5 * e * c * max 0 (1 - C - 2 * M) / (4 * b) + 25 * c ^ 2 / (96 * b))
  + (9 * e / 8 + 25 * c ^ 2 / (6 * e)) + 75 * c / 16
def feeH (b e c M : ℝ) : ℝ :=
  34 * c / 21 + 2 * e + 15 * c / 2 - 3 * e / 2 - 25 * c / 4 - 2 * c * (7 * (1 - M) + 5 * (2 - M)) / 6 - A2 b e c M * (2 - M)
  - 25 * c ^ 2 / e * ((4 - 6 * M) / 24 + 1 / 6)
/-- The fee from upper bounds `X, H, Z` of `feeX, feeH, feeZ`: `∑ v^6 ≤ M B`, `2 M ∑ v^6 - M^2 B ≤ ∑ v^8 ≤ M ∑ v^6`.
It is not monotone in `H`, so `Seven` has all upper bounds and not only the three numbers themselves. -/
def fee7 (M C X H Z : ℝ) : ℝ := M * max 0 (X + M * (H + min 0 H)) - min 0 H * M ^ 2 + C * max 0 Z

/-- The degree-seven test, for every strict homogeneous sign. -/
def Seven : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (b e c M C X H Z : ℝ), Strict a → 0 < b → 0 < e → 0 < c → L5 e c ^ 2 ≤ 4 * L3 b e c * L7 c →
  BB a ≤ C → (∀ i, dir a i ^ 2 ≤ M) → M ≤ 0.628 ^ 2 → feeX b e c M ≤ X → feeH b e c M ≤ H → feeZ b e c M C ≤ Z →
  b / 6 + 3 * e / 40 + 5 * c / 112 + (b * (1 - 2 * BB a / 3) + 3 * e / 4 + 5 * c / 8) * (nx a / k0 - 1) - fee7 M C X H Z * BB a ≤
    (b * lev (sgn a) 3 + e * lev (sgn a) 5 + c * lev (sgn a) 7) / (2 / π)

/-! ## The step with the inverse bound, `η = .05` -/

/-- `E = G(r)/r`. -/
def EE (r : ℝ) : ℝ := G r / r
/-- `S`, the constant of the two tests, for `r > 1/2`. -/
def SS (r : ℝ) : ℝ := (EE r - 2 / 3) / (2 * (2 * r - 1)) + (2 / 3 - Gam r) / (2 * r - 1)
def stA (r : ℝ) : ℝ := (r ^ 2 + (1 - r) ^ 2 - 0.55 * (1 - r) ^ 3) / r ^ 4
def stB (r : ℝ) : ℝ := gg r 0.05 * (1 - r) / r ^ 2
def stL (r : ℝ) : ℝ := √(1 - r ^ 2) * (stA r + stB r) / 2
/-- The bound on `e_3`, `h` the bound on `max |v i|`. -/
def e3 (r h : ℝ) : ℝ := k0 / √6 * ((1 / ((1 - 2 * r ^ 2 * h ^ 2) * √(1 - 2 * r ^ 2 * h ^ 2)) - 1) / h + 2.55 * h * r ^ 4)
  + 2 / π * sig r ^ 2 * exp (-(π ^ 2 / (8 * h ^ 2 * sig r ^ 2))) / (r ^ 3 * (π / 2) ^ 2) + 0.002

/-- The step with the inverse bound: `h = C^(1/4)`, `P` any lower bound of the price at `M = h^2`, `W` any number with `Joint` at `C`. -/
def Fifteen : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r C h P W : ℝ), 3 / 5 ≤ r → r ≤ 9 / 10 → Failure r a → BB a ≤ C →
  0 < h → h ^ 4 = C → h < 0.416 → Price r C (h ^ 2) 0.05 P → Joint r C W →
  2 / π * (π / (2 * h * r) + 1 / (π / (2 * h * r))) * exp (-((π / (2 * h * r)) ^ 2 / 2)) / (√6 * h ^ 2) ≤ 0.002 →
  0 < stA r → stB r < stL r * r ^ 2 → 2 * stL r / r < 5 * k0 * (stA r + stB r - 25 * stB r / 3) →
  (P - stB r * e3 r h ^ 2 / (1 - stB r / (stL r * r ^ 2)) - stL r / r * W) * BB a ≤
    SS r - 0.55 * (2 / 3 - 2 / π) / (4 * gg r 0.05) - stA r / 2 * (EE r - 2 / π) + stB r * (2 / π) / 6
      + 4 * stB r * k0 * (5 + 1 / 5) * exp (-(25 / 2))

/-! ## The ten rows -/

/-- Closed interval `[l, u]`; caps `C0, C1, C2`; `c` a slope for the last comparison, which has the finer rows of `Band/Dual`. -/
structure Row where
  l : ℚ
  u : ℚ
  C0 : ℚ
  C1 : ℚ
  C2 : ℚ
  c : ℚ

def rows : List Row :=
  [⟨0.5, 0.6, 0.005, 0.005, 0.005, 0.0077⟩, ⟨0.6, 0.65, 0.01, 0.0048, 0.004, 0.0112⟩, ⟨0.65, 0.707, 0.011, 0.0048, 0.004, 0.0112⟩,
   ⟨0.707, 0.75, 0.015, 0.0048, 0.004, 0.0112⟩, ⟨0.75, 0.8, 0.021, 0.0048, 0.003, 0.0114⟩, ⟨0.8, 0.83, 0.024, 0.0045, 0.00245, 0.0123⟩,
   ⟨0.83, 0.85, 0.025, 0.0039, 0.00205, 0.0123⟩, ⟨0.85, 0.875, 0.026, 0.0033, 0.00165, 0.0123⟩, ⟨0.875, 0.89, 0.026, 0.0028, 0.0013, 0.0123⟩,
   ⟨0.89, 0.9, 0.026, 0.0025, 0.0011, 0.0123⟩]

/-- `r > 1/2` in the row and a failure imply `B ≤ C` for the cap `C` of the row. -/
def Cap (C : Row → ℚ) : Prop := ∀ w ∈ rows, ∀ (n : ℕ) (a : Fin n → ℝ) (r : ℝ), 1 / 2 < r → (w.l : ℝ) ≤ r → r ≤ w.u → Failure r a → BB a ≤ (C w : ℝ)
/-- The caps from the degree-seven test. -/
def Cap0 : Prop := Cap Row.C0
/-- The caps after the step with the inverse bound. -/
def Cap2 : Prop := Cap Row.C2

/-! ## The result -/

/-- Every halfspace, every threshold, either value on the ties. -/
def BandBound : Prop := ∀ r : ℝ, 1 / 2 ≤ r → r ≤ 9 / 10 → ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → G r < stab r (threshold a s b)

end
end Every.Band
