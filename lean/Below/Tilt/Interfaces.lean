import Band.Dual.Frame

/-!
# The tilt inequality at one half, as `Prop`s without proofs

The statements are for free parameters.
`f = sgn α` is a strict homogeneous sign, `coeff f {i} = x * v i`, `∑ v i ^ 2 = 1`. The ternary law has density `1/4`; `V = zq (1/4) v I x = ∑ 2 v_i X_i 1_{i ∈ I}`.
The tilt is any vector `0 ≤ a i ≤ 1/2`; the paper has `a i = h * v i ^ 2 / √(B4 v)`. The test is `(V - c V³) ∏ (1 + a_i Z_i / √3)`; `c = 0` is the linear test.
Coefficients on the sparse cube are `cq (1/4) F S T` (basis `Y_S Z_T`). `z ^ (S.card - 1)` is `1` at `S = ∅`, where all coefficients in use vanish.
-/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual
noncomputable section
variable {n : ℕ}

/-- `δ = S_t(f)/t - J_t` at `t = 1/2`. -/
def dl (α : Fin n → ℝ) : ℝ := stab (1 / 2) (sgn α) / (1 / 2) - 2 / 3
/-- The likelihood ratio of the tilted mask: `i` is revealed with probability `(1 + a i)/4`. -/
def rho (a : Fin n → ℝ) (I : Finset (Fin n)) : ℝ := ∏ i, if i ∈ I then 1 + a i else 1 - a i / 3
/-- The test. -/
def test (c : ℝ) (v a : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : ℝ := (zq (1 / 4) v I x - c * zq (1 / 4) v I x ^ 3) * rho a I
/-- The squared dual norm. The weights of the space are `(1/2)^(|S|-1) (1/3)^|T|`. -/
def dual (F : Finset (Fin n) → Cube n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, 2 ^ (S.card - 1) * 3 ^ T.card * cq (1 / 4) F S T ^ 2
/-- The pairing with the pure embedding of `f`. -/
def pairf (α : Fin n → ℝ) (F : Finset (Fin n) → Cube n → ℝ) : ℝ := ∑ S : Finset (Fin n), coeff (sgn α) S * cq (1 / 4) F S ∅

/-! ## The three vectors -/

def Triple : Prop := ∀ (n : ℕ) (α : Fin n → ℝ), Strict α →
  ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * coeff (sgn α) S ^ 2 = 2 / 3 + dl α ∧
  ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * coeff (sgn α) S * cq (1 / 4) (vis α) S ∅ = 2 / 3 - dl α / 2 ∧
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, (1 / 2) ^ (S.card - 1) * (1 / 3) ^ T.card * cq (1 / 4) (vis α) S T ^ 2 ≤ 2 / 3 ∧
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, (1 / 2) ^ (S.card - 1) * (1 / 3) ^ T.card *
    ((if T = ∅ then coeff (sgn α) S else 0) - cq (1 / 4) (vis α) S T) ^ 2 ≤ 2 * dl α

/-! ## Any test: projection on `f`, then Cauchy -/

/-- `P ≤ ⟨f, F⟩`, `E g F ≤ Q`, `dual F ≤ U`, `δ ≤ D`. -/
def Gate : Prop := ∀ (n : ℕ) (α : Fin n → ℝ) (F : Finset (Fin n) → Cube n → ℝ) (s : Tri.Vec n (Fin 3) → ℝ) (P Q U D : ℝ), Strict α → Vis F s →
  0 ≤ P → P ≤ pairf α F → (EQ (1 / 4) fun I x => vis α I x * F I x) ≤ Q → dual F ≤ U → dl α ≤ D →
  0 ≤ U - P ^ 2 / (2 / 3 + D) ∧ P * (1 - 3 * D / (2 * (2 / 3 + D))) - Q ≤ √(2 * D * (U - P ^ 2 / (2 / 3 + D)))

/-! ## The cubic test -/

/-- `L`, the variance of `V` under the tilt; `M`, that of `W = ∑ v_i (1 + a_i) X_i`. -/
def LL (v a : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2 * (1 + a i)
def MM (v a : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2 * (1 + a i) ^ 2
/-- The coefficient of `x` in the pairing. -/
def lx (c : ℝ) (v a : Fin n → ℝ) : ℝ := LL v a + c * (3 * LL v a * (MM v a - LL v a) - ∑ i, v i ^ 4 * ((1 + a i) * (1 - 3 * a i) + 2 * (1 + a i) ^ 3))
def Pairing : Prop := ∀ (n : ℕ) (α v a : Fin n → ℝ) (c x : ℝ), (∀ i, coeff (sgn α) {i} = x * v i) →
  pairf α (test c v a) = x * lx c v a - c * Ex fun y => sgn α y * lin (fun i => v i * (1 + a i)) y ^ 3
/-- One coordinate of the dual norm. -/
def wi (a : ℝ) : ℝ := (1 + a) ^ 2 / (1 + a ^ 2)
def Ai (a : ℝ) : ℝ := (1 + a) * (1 + 3 * a) / (1 + a ^ 2)
def Di (a : ℝ) : ℝ := ((3 - a) * (1 + a) / (1 + a ^ 2)) ^ 2
/-- The dual norm of the cubic test. -/
def UU (c : ℝ) (v a : Fin n → ℝ) : ℝ := (∏ i, (1 + a i ^ 2)) *
  (∑ i, v i ^ 2 * wi (a i) * ((1 - 3 * c * ∑ j, v j ^ 2 * Ai (a j) - c * v i ^ 2 * (4 - 3 * Ai (a i))) ^ 2 +
      9 * c ^ 2 * (∑ j, v j ^ 4 * Di (a j) - v i ^ 4 * Di (a i))) +
    24 * c ^ 2 * ((∑ i, v i ^ 2 * wi (a i)) ^ 3 - 3 * (∑ i, v i ^ 2 * wi (a i)) * ∑ i, (v i ^ 2 * wi (a i)) ^ 2 + 2 * ∑ i, (v i ^ 2 * wi (a i)) ^ 3))
def DualNorm : Prop := ∀ (n : ℕ) (v a : Fin n → ℝ) (c : ℝ), dual (test c v a) = UU c v a

/-- The loss of the coordinates with `a i > 1/3` in the characteristic function of `V` under the tilt. -/
def qq (v a : Fin n → ℝ) : ℝ := ∑ i, v i ^ 4 * ((1 + a i) * max 0 (3 * a i - 1))
/-- The price of the change of sign of `V - c V³`, by the mean of `cosh (V/√c)`. It is 0 at `c = 0`. -/
def tl (c : ℝ) (v a : Fin n → ℝ) : ℝ :=
  if c = 0 then 0 else 4 * √c * (0.7358 + 1.6241 * c + 1.3443 * c ^ 2) * exp (-(1 / (2 * c)) + (LL v a - 1) / (2 * c) + B4 v / (24 * c ^ 2))
def gg (c : ℝ) (v a : Fin n → ℝ) : ℝ :=
  k0 * (√(LL v a) * (1 - 2 * c * LL v a) + qq v a * (1 + 6 * c * LL v a) / (24 * √(LL v a) ^ 3)) + tl c v a
def Visible : Prop := ∀ (n : ℕ) (α v a : Fin n → ℝ) (c : ℝ), ∑ i, v i ^ 2 = 1 → (∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) → 0 ≤ c →
  (EQ (1 / 4) fun I x => vis α I x * test c v a I x) ≤ gg c v a

/-! ## The result -/

/-- The bound of the pairing from below, in units of `κ`; `Y` is any bound of the third moment of `W` in units of `κ` (`ThirdGain`; at `c = 0` it does not matter). -/
def ff (c Y : ℝ) (v a : Fin n → ℝ) : ℝ := lx c v a - c * Y
/-- The gain in the third moment: `s ≤ .28`, tilt one half. -/
def ThirdGain : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → 0 < B4 v → √(B4 v) ≤ 0.28 →
  let a := fun i => v i ^ 2 / (2 * √(B4 v))
  (Ex fun y => |lin (fun i => v i * (1 + a i)) y| ^ 3) ≤ k0 * (2 * √(MM v a) ^ 3 - 0.28 * ∑ i, v i ^ 4 * (1 + a i) ^ 4)
/-- One inequality between `δ`, `v`, the tilt and `c`. -/
def TiltIneq : Prop := ∀ (n : ℕ) (α v a : Fin n → ℝ) (c x Y D : ℝ), Strict α → (∀ i, coeff (sgn α) {i} = x * v i) → ∑ i, v i ^ 2 = 1 → k0 ≤ x →
  (∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) → 0 ≤ c → (Ex fun y => |lin (fun i => v i * (1 + a i)) y| ^ 3) ≤ k0 * Y → 0 ≤ lx c v a → 0 ≤ ff c Y v a → dl α ≤ D →
  0 ≤ UU c v a - (k0 * ff c Y v a) ^ 2 / (2 / 3 + D) ∧
    k0 * ff c Y v a * (1 - 3 * D / (2 * (2 / 3 + D))) - gg c v a ≤ √(2 * D * (UU c v a - (k0 * ff c Y v a) ^ 2 / (2 / 3 + D)))
end
end Every.Tilt
