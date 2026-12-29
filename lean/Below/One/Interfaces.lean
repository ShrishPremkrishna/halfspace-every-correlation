import Below.Copy.Defs

/-! # The parts of the proof for `0 < r ≤ 1/2`, as `Prop`s

`n = 2 N` is the cutoff, `t = 1/2`, `B = BB a`, `s = √(BB a)`. Multipliers `θ`, `bst` are functions of the **degree** `j`, as in `Below/Copy/Interfaces.lean`.
The join is `half_of` in `Below/One/Join.lean`. -/
namespace Every.One
open Real Finset Noise Every.Erasure Band Band.Copy
open Band.Dual hiding aj
noncomputable section
variable {n : ℕ}

/-! ## The result and its two inputs -/

/-- The weight through degree three, `firstFourLevels` of `Challenge.lean` in the words of `Gauss/Defs.lean`. For a sign without ties it is the second bound of (1.1). -/
def LevelThree : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
  7 / (3 * π) < ∑ A : Finset (Fin n) with A.card ≤ 3, coeff (threshold a s b) A ^ 2
/-- The theorem for `0 < r ≤ 1/2`. -/
def HalfBound : Prop := ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → G r < stab r (threshold a s b)

/-! ## The setting -/

/-- `s`. -/
def ss (a : Fin n → ℝ) : ℝ := √(BB a)
/-- (1.1) for a strict homogeneous sign. -/
structure Lev (a : Fin n → ℝ) : Prop where
  strict : Strict a
  one : k0 ≤ nx a
  three : 7 / (3 * π) ≤ nx a ^ 2 + lev (sgn a) 3
/-- Failure below one half. -/
structure Fails (r : ℝ) (a : Fin n → ℝ) : Prop extends Lev a where
  pos : 0 < r
  lt : r < 1 / 2
  fail : stab r (sgn a) ≤ G r
/-- `δ = S_t(f)/t - J_t`. The same text as `Tilt.dl`. -/
def del (a : Fin n → ℝ) : ℝ := stab (1 / 2) (sgn a) / (1 / 2) - 2 / 3

/-! ## The remainder at one half -/

/-- `L_*(s)`. -/
def Lst (s : ℝ) : ℝ := if s < 0.002 then 0.057 * s ^ 2 else if s ≤ 0.28 then (0.074 - 0.14 * max 0 (s - 0.13)) * s ^ 2 else 0.00274
/-- The remainder at one half. No failure is assumed. -/
def TiltBound : Prop := ∀ (n : ℕ) (a : Fin n → ℝ), Strict a → k0 ≤ nx a → Lst (ss a) < del a

/-! ## The interpolation (`Copy.Secant`) in the notation of the statements -/

/-- The odd degrees `7 ≤ j < 2 N`. -/
def JJ (N : ℕ) : Finset ℕ := (range (2 * N)).filter fun j => Odd j ∧ 7 ≤ j
/-- `β_j`. -/
def bet (q : ℝ) (N j : ℕ) : ℝ := 1 - (1 / 2 / q) ^ (2 * N + 1 - j)
/-- `b*_j`. -/
def bst (q : ℝ) (N j : ℕ) : ℝ := if j ∈ JJ N then bet q N j / bet q N 7 else 0
/-- `R_n(q, E)`. -/
def Rn (q : ℝ) (N : ℕ) (E : ℝ) : ℝ :=
  (1 / 2 / q) ^ (2 * N) * E + ∑' i : ℕ, ((1 / 2 / q) ^ (2 * N) * q ^ (2 * (N + i)) - (1 / 2) ^ (2 * (N + i))) * aj (2 * (N + i) + 1)
/-- `P_n`, with multipliers `θ`. -/
def Pn (f : Cube n → ℝ) (N : ℕ) (θ : ℕ → ℝ) : ℝ := ∑ j ∈ JJ N, (1 / 2) ^ (j - 1) * θ j * (lev f j - aj j)
/-- The multipliers allowed at `q`, `N`. -/
def Allowed (q : ℝ) (N : ℕ) (θ : ℕ → ℝ) : Prop := ∀ j ∈ JJ N, 0 ≤ θ j ∧ θ j ≤ bst q N j
/-- `R_6(1, 0) < .00274`. -/
def SixSmall : Prop := Rn 1 3 0 < 0.00274

/-! ## The upper bound at 9/10. `q = .9`, `p = 1/20`, `e = √p` -/

def y0 (s : ℝ) : ℝ := k0 - 0.126 * s ^ 2 / (1 / 20)
def hh (s : ℝ) : ℝ := (s ^ 2 * k0 + √(s ^ 3 * (2 / π - y0 s ^ 2))) / (1 / 20)
def ww (s : ℝ) : ℝ := k0 / 6 * (3 * y0 s - √(3 + 17 * s ^ 2) - (1 + 1 / 20) * hh s) - √((1 - y0 s ^ 2) * (0.02 + (1 / 20) ^ 2 * (1 - 2 / π)))
/-- `E_q(s)`. -/
def E9 (s : ℝ) : ℝ := 2 * √(1 / 20) / 0.9 * (Jz √(1 / 20) - k0 * y0 s - 1 / 20 * ww s)
/-- The upper bound. -/
def UpperNine : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r : ℝ), Fails r a → ss a ≤ 0.28 → stab 0.9 (sgn a) / 0.9 - Jz 0.9 ≤ E9 (ss a)
/-- The shape of `E_q`. -/
def NineShape : Prop := (∀ s, 0 ≤ s → s ≤ 0.28 → 0 < E9 s) ∧ MonotoneOn E9 (Set.Icc 0 0.28)
/-- Large fourth sums. -/
def NineLarge : Prop := ∀ s, 0.13 ≤ s → s ≤ 0.28 → Rn 0.9 3 (E9 s) < (0.074 - 0.14 * (s - 0.13)) * s ^ 2

/-! ## Small fourth sums. `q = 1`, `N = 10 + h` -/

/-- Small fourth sums, with room: the paper has `.0512` and `.0724`, the join needs less than `.057` and `.074`. -/
def SmallTop : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (h : ℕ), Strict a → k0 ≤ nx a → 0.01 ≤ 2 ^ h * ss a → 2 ^ h * ss a ≤ 0.02 →
  Rn 1 (10 + h) 0 < 0.0013 * BB a ∧ ∀ θ, Allowed 1 (10 + h) θ →
    Pn (sgn a) (10 + h) θ + Rn 1 (10 + h) 0 < (if ss a ≤ 0.002 then 0.056 else 0.073) * BB a

/-! ## Middle fourth sums. `q = .9`; the rows of the paper have `N = 6, 5, 4` -/

def GridTop : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (r : ℝ), Fails r a → 0.02 ≤ ss a → ss a ≤ 0.13 →
  ∃ N, 4 ≤ N ∧ ∀ θ, Allowed 0.9 N θ → Rn 0.9 N (E9 (ss a)) + bet 0.9 N 7 * Pn (sgn a) N θ < 0.074 * BB a

/-! ## The normal of the sign. `α` is any strict unit normal of the same sign, `v = dir a` -/

structure Nrm (a α : Fin n → ℝ) : Prop where
  strict : Strict α
  unit : ∑ i, α i ^ 2 = 1
  same : ∀ x, sgn α x = sgn a x
/-- `|α - v|`. -/
def gapv (a α : Fin n → ℝ) : ℝ := √(∑ i, (α i - dir a i) ^ 2)
/-- `A = 1 - f sign U`. -/
def Ad (a : Fin n → ℝ) (x : Cube n) : ℝ := 1 - sgn a x * Real.sign (lin (dir a) x)
/-- There is one. -/
def Normal : Prop := ∀ (n : ℕ) (a : Fin n → ℝ), Strict a → 0 < nx a → ∃ α, Nrm a α
/-- The hypotheses are on `E |U|`, which is at most `E M (U)` (`Copy.EM_ge`). -/
def NormalFar : Prop := ∀ (n : ℕ) (a α : Fin n → ℝ), Nrm a α → k0 ≤ nx a →
  nx a * (1 - gapv a α ^ 2 / 2) = (Ex fun x => |lin α x|) ∧ 1 / √2 ≤ (Ex fun x => |lin α x|) ∧
  (ss a ≤ 0.13 → (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a → gapv a α < 0.49)
def NormalNear : Prop := ∀ (n : ℕ) (a α : Fin n → ℝ), Nrm a α → k0 ≤ nx a → ss a ≤ 0.02 →
  (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.24 * BB a → gapv a α ≤ 3 * ss a
def Disagree : Prop := ∀ (n : ℕ) (a α : Fin n → ℝ), Nrm a α → 0 < nx a →
  (Ex fun x => Ad a x * |lin (dir a) x|) = (Ex fun x => |lin (dir a) x|) - nx a ∧
  ∀ x, 0 ≤ Ad a x ∧ Ad a x ≤ 2 ∧ (0 < Ad a x → |lin (dir a) x| ≤ |lin (fun i => α i - dir a i) x|)

end
end Every.One
