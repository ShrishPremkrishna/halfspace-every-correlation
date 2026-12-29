import Band.Dual.Signed.Contract

/-!
# `Signed`: its parts, as `Prop`s without proofs 

`y = x²`, `N = exp (x²/2)`, `B = B4 v`, `D = D6 v`, `m = 1` on the ordinary cube and `m = mm r` on the sparse one.
The range `x ≤ U_0 (C/B)^(1/4)` is written `x ^ 4 * B4 v ≤ Yo ^ 2 * C`. It gives `v i ^ 2 * x ^ 2 ≤ √C * Yo` and `B4 v * x ^ 2 ≤ C * Yo`.
-/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure MeasureTheory
noncomputable section
variable {n : ℕ}

/-- `𝒜 (G_S - 1)`. -/
def Ag (m : ℝ) (v : Fin n → ℝ) (x : ℝ) : ℝ := AA (sq2 v) x fun S => GX m v S ∅ x - 1
/-- Its main term. -/
def Rf (m : ℝ) (v : Fin n → ℝ) (x : ℝ) : ℝ := (m - 3) * B4 v * ((x ^ 2) ^ 2 * F0 x / 24 - x ^ 2 * exp (x ^ 2 / 2) / 6)

/-- `Signed`, lower; per `N B`. It is used at the single weight for all `y`, at the pair `pA` for `y ≤ .51`. -/
def low1 (C y : ℝ) : ℝ := 0.035 * √C * y ^ 3 + √C * y ^ 2 / 3 + C * (y ^ 2 + y ^ 3) / 6 + 0.17 * C * y ^ 3 / 3
def PtLow : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (C x : ℝ), C ≤ 0.005 → Small C v → 0 < x → x ^ 4 * B4 v ≤ Yo ^ 2 * C →
  Rf 1 v x - exp (x ^ 2 / 2) * (B4 v * low1 C (x ^ 2)) ≤ Ag 1 v x
/-- `Signed`, upper. -/
def PtUp : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (C x : ℝ), C ≤ 0.005 → Small C v → 0 < x → x ^ 4 * B4 v ≤ Yo ^ 2 * C →
  Ag 1 v x ≤ Rf 1 v x + exp (x ^ 2 / 2) * (B4 v * (C * (0.126 * (x ^ 2) ^ 3 + (x ^ 2) ^ 4 / 288)) -
    D6 v * ((1 - √C) / 6 * ((x ^ 2) ^ 2 - (1 - √C) * √C / 4 * (x ^ 2) ^ 3)))

/-- `Signed`, per `N B`. -/
def upm (m C y : ℝ) : ℝ := ((m - 3) / 6 + bT m) * √C * y ^ 2 + (m - 3) / 6 * C * (y ^ 2 + y ^ 3) / 2 + (m / 6) ^ 2 * C * y ^ 3 / 2 +
  0.0375 * √C * y ^ 3 + 0.56 * (m / 24) ^ 2 * C * y ^ 4
def lowm (m C y : ℝ) : ℝ := 0.225 * 1.002 * √C * y ^ 2 + 0.002 * ((m - 3) / 6) * y + (m - 3) / 6 / 4 * y ^ 2
/-- `Signed`: upper for `x` in the range, lower for `y ≤ .51`. -/
def PtMark : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (m C x : ℝ), 4 ≤ m → m ≤ 20 → C ≤ 0.005 → m * √C * Yo ≤ 9.8 → m * C ≤ 0.033 → Small C v → 0 < x →
  (x ^ 4 * B4 v ≤ Yo ^ 2 * C → Ag m v x ≤ Rf m v x + exp (x ^ 2 / 2) * (B4 v * upm m C (x ^ 2))) ∧
  (x ^ 2 ≤ 0.51 → Rf m v x - exp (x ^ 2 / 2) * (B4 v * lowm m C (x ^ 2)) ≤ Ag m v x)

/-- Every `x > 0`: Cauchy with `Erasure.H_norm` and the coefficients of `sin (x U)`, `sin (x V)`. -/
def TailPt : Prop := (∀ (n : ℕ) (v : Fin n → ℝ) (m x : ℝ), ∑ i, v i ^ 2 = 1 → 1 ≤ m → 0 < x →
    |AA (sq2 v) x fun S => GX m v S ∅ x| ≤ exp (x ^ 2 / 2) / (k0 * x)) ∧
  ∀ x : ℝ, 0 < x → F0 x ≤ exp (x ^ 2 / 2) / (k0 * x)
/-- The majorant of the tail, per `N B`; `a = |m-3|/6`. -/
def tlg (C a e x : ℝ) : ℝ := 2.51 * x ^ 3 / (C * Yo ^ 2) + a * (x ^ 2 + x ^ 4 / 4) + e * x ^ 4
/-- Its integral from `U_0`, at the three weights. -/
def TailInt : Prop := ∀ (r C a e : ℝ) (M : Mo), Dom r C → Wts r M → 0 ≤ a → 0 ≤ e →
  IntegrableOn (fun x : ℝ => tlg C a e x * exp (x ^ 2 / 2) * M.W x) (Set.Ioi (15 / 4)) ∧
  k0 * Ko * (∫ x in Set.Ioi (15 / 4 : ℝ), tlg C a e x * exp (x ^ 2 / 2) * M.W x) ≤ M.st C a e
def TailAll : Prop := TailPt ∧ TailInt

end
end Every.Band.Dual.Sig
