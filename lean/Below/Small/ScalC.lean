import Below.Small.ScalB

/-! # The scalar part of one level: the orders zero and two cancel -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure Every.Band.Copy
open Every.Band.Dual (Hr)
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- What is known of a sign (or of any `|f| ≤ 1`) in the direction `v` of its first coefficients. -/
structure Setup (f : Cube n → ℝ) (v : Fin n → ℝ) (s x : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ 0.02
  four : B4 v = s ^ 2
  max : ∀ i, v i ^ 2 ≤ s
  unit : ∑ i, v i ^ 2 = 1
  first : ∀ i, Noise.coeff f {i} = x * v i
  low : k0 ≤ x
  dis : ∀ y, 0 ≤ Af f v y

theorem Setup.mean {f : Cube n → ℝ} {x : ℝ} (H : Setup f v s x) : (Ex fun y => f y * lin v y) = x := by
  rw [Ex_mul_lin, dot]
  have : ∀ i, v i * (Ex fun y => f y * sg (y i)) = x * v i ^ 2 := fun i => by rw [← coeff_single, H.first]; ring
  simp only [this]; rw [← mul_sum, H.unit, mul_one]

theorem Setup.AM_nonneg {f : Cube n → ℝ} {x : ℝ} (H : Setup f v s x) (h : ℕ) : 0 ≤ AM f v h :=
  (Ex_const (n := n) (0 : ℝ)).symm.le.trans (Ex_mono fun y => mul_nonneg (H.dis y) (by positivity))

/-- The four errors of the level `2 M + 1`. -/
def er1 (s : ℝ) (M : ℕ) : ℝ := 2 * (2 / π) * (0.058 * s ^ 3) * ∑ h ∈ Icc 1 M, Wm M h / dbl (h - 2)
def er2 (f : Cube n → ℝ) (v : Fin n → ℝ) (M : ℕ) : ℝ := 2 * k0 * ∑ h ∈ (Icc 1 M).filter Odd, Wm M h / ((2 * h + 1)! : ℝ) * AM f v h
def er3 (s : ℝ) (m : ℕ) : ℝ := 2 / 3 * Rm (m + 2) (m + 1) * (2 * m + 3) * s ^ 2 * ((2 * m + 2) * s + (2 * m + 2) * (2 * m + 1) / 2 * s ^ 2)
def er4 (s : ℝ) (m : ℕ) : ℝ := 2 * ∑ l ∈ range m, Rm (m + 2) l * (0.4 * s ^ (m + 2 - l))

theorem lev_le {f : Cube n → ℝ} {x : ℝ} (H : Setup f v s x) {m : ℕ} (hms : (2 * m + 5) * s ≤ 0.4) :
    scal f v (2 * (m + 2) + 1) - aj (2 * (m + 2) + 1) ≤ er1 s (m + 2) + er2 f v (m + 2) + er3 s m + er4 s m + 2 * k0 * (x - k0) * (Wm (m + 2) 0 + dbl (m + 2) * (0.4 * s ^ (m + 2))) := by
  have a := test_f (ξ := x - k0) H.pos H.le H.four H.max H.unit (by rw [H.mean]; ring) H.AM_nonneg (m := m + 1) (by push_cast; linarith [H.pos])
  have b := test_H_le H.pos H.four H.max H.unit hms
  have c := test_one H.low H.first H.pos H.le H.four H.max H.unit (m := m + 2) (by omega)
  have e : aj (2 * (m + 2) + 1) * ((m + 2) * (2 * m + 5)) * s ^ 2 - 2 / 3 * Rm (m + 2) (m + 1) * (2 * m + 3) * s ^ 2 + Rm (m + 2) m / 6 * s ^ 2 -
      s ^ 2 / 6 * (2 / π * (dbl (m + 2) / ((2 * (m + 1 : ℕ) - 1) * (2 ^ (m + 1) * ((m + 1)! : ℝ))))) = 0 := by
    rw [Rm_eq, Rm_eq, aj_dbl, Nat.factorial_succ (m + 1), Nat.factorial_succ m, pow_succ 2 (m + 1), pow_succ 2 m]
    have h1 : (m ! : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) * m + 1 ≠ 0 := by positivity
    have h3 : (2 : ℝ) * (m + 1) - 1 ≠ 0 := by intro h; exact h2 (by linarith)
    push_cast
    rw [show (2 : ℝ) * (m + 1) - 1 = 2 * m + 1 by ring, show (2 : ℝ) * (m + 2) + 1 = 2 * m + 5 by ring, show (2 : ℝ) * (m + 1) + 1 = 2 * m + 3 by ring]
    field_simp; ring
  unfold scal er1 er2 er3 er4
  rw [show m + 1 + 1 = m + 2 by ring] at a
  linarith

end
end Every.Band.Small
