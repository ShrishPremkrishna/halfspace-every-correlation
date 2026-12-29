import Band.Seven.Bounds

/-! # The rational check of one cell of `r`, and what it gives

A cell has rational bounds `q1 ≥ φ(u²)`, `q2` for `φ((1-p)/2)`, `q3 ≤ φ(l²)` (`p` the left point of the secant, below `l`), and a list of steps; a step takes a cap `C` of `B` to a smaller cap `D`. -/
namespace Every.Band
open Real Finset Noise Every.Erasure

/-- One step: weights `b, e, c`, slope `η`, `m` with `m^4 ≥ C`, tangent point `s`, new cap `D`. -/
structure Stp where
  m : ℚ
  h : ℚ
  b : ℚ
  e : ℚ
  c : ℚ
  s : ℚ
  D : ℚ

structure Zell where
  l : ℚ
  u : ℚ
  p : ℚ
  q1 : ℚ
  q2 : ℚ
  q3 : ℚ
  L : List Stp

namespace Q
/-- Units: `m, h, s` 1/10^4, weights 1/10^6, `D` 1/10^5; `l, u, p` 1/10^5, `q` 1/10^10. -/
def st (m h b e c s D : ℕ) : Stp := ⟨m / 10 ^ 4, h / 10 ^ 4, b / 10 ^ 6, e / 10 ^ 6, c / 10 ^ 6, s / 10 ^ 4, D / 10 ^ 5⟩
def zl (l u p q1 q2 q3 : ℕ) (L : List Stp) : Zell := ⟨l / 10 ^ 5, u / 10 ^ 5, p / 10 ^ 5, q1 / 10 ^ 10, q2 / 10 ^ 10, q3 / 10 ^ 10, L⟩
def Kl : ℚ := 0.6366197723675
def Ku : ℚ := 0.6366197723677
def kl : ℚ := 0.7978845608
/-- `sin z / z` cut, by Horner, in `z^2`. -/
def sinc (N : ℕ) (z : ℚ) : ℚ := ∑ i ∈ range N, (-1) ^ i * z ^ i / (2 * i + 1).factorial
def f7 (b e c : ℚ) : ℚ := (b + 3 * e / 4 + 5 * c / 8) / 2
def L3 (b e c : ℚ) : ℚ := b / 3 + e / 2 + 5 * c / 8
def L5 (e c : ℚ) : ℚ := e / 20 + c / 8
def L7 (c : ℚ) : ℚ := c / 168
def A2 (b e c M : ℚ) : ℚ := (e + 11 * M * c / 3) ^ 2 / b
def expS (y : ℚ) : ℚ := ∑ i ∈ range 10, y ^ i / i.factorial
def Jup (m : ℚ) : ℚ := 0.7978845609 * (0.6366197724 ^ 5 * (1 / expS (1.2337 / m ^ 2)) / m) + (1 + 28.4 * m ^ 2 * 0.1013212) / 45
def Xup (b e c M J W : ℚ) : ℚ :=
  4 * e / 5 - 2 * c / 3 + (6 * J - 2 / 15) * L3 b e c + (120 * (J * W) - 8 / 3) * L5 e c + (112 + 5040 * (J * W ^ 2)) * L7 c
  + (b / 3 - 2 * e + 2 * c + A2 b e c M / 2) + (3 * e / 2 - 5 * c + 25 * c ^ 2 / (24 * e)) + 25 * c / 8
def feeZ (b e c M C : ℚ) : ℚ :=
  -5 * c / 6 + 3 * (3 / 144 + 30 * M / 540 + 105 * M ^ 2 / 2025) * L3 b e c + 60 * (1 / 144 + 6 * M / 540 + 15 * M ^ 2 / 2025) * L5 e c
  + 2520 * (1 / 144 + 2 * M / 540 + 3 * M ^ 2 / 2025) * L7 c
  + (-e + 2 * c * (5 / 6 + 5 / 8) + A2 b e c M - 5 * e * c * max 0 (1 - C - 2 * M) / (4 * b) + 25 * c ^ 2 / (96 * b))
  + (9 * e / 8 + 25 * c ^ 2 / (6 * e)) + 75 * c / 16
def feeH (b e c M : ℚ) : ℚ :=
  34 * c / 21 + 2 * e + 15 * c / 2 - 3 * e / 2 - 25 * c / 4 - 2 * c * (7 * (1 - M) + 5 * (2 - M)) / 6 - A2 b e c M * (2 - M)
  - 25 * c ^ 2 / e * ((4 - 6 * M) / 24 + 1 / 6)
def fee7 (M C X H Z : ℚ) : ℚ := M * max 0 (X + M * (H + min 0 H)) - min 0 H * M ^ 2 + C * max 0 Z
def Fup (u M : ℚ) : ℚ := 1 + (u / (1 - u) - 1) * min M ((2 * u - 1) / (2 * u)) - u / (1 - u) * min M ((2 * u - 1) / (2 * u)) ^ 2
def Ulo (l : ℚ) : ℚ := 1 - 1 / (2 * (1 - 15 * max 0 ((1 - l) / 2 - 1 / 6) ^ 2))
def ulo (l u M : ℚ) : ℚ := (1 - 3 * ((1 - l) / 2)) / (24 * ((1 - l) / 2)) - 0.0021 * M / ((1 - u) / 2) ^ 2
def Plo (a β s w U v : ℚ) : ℚ := (a - 2 * β * s * w) * v + 2 * β * s * U - β * s ^ 2
def gg (r η : ℚ) : ℚ := 1 / 4 + η * (r - 1 / 2)

/-- `α = (1/4 + η/2) κ/g` and `β` at the ends of the cell. -/
def alo (u h : ℚ) : ℚ := (1 / 4 + h / 2) * kl / gg u h
def blo (l u h M : ℚ) : ℚ := l / (4 * gg u h * (2 * u - 1) * Fup u M)
/-- Upper bound of `S`. -/
def Shi (z : Zell) : ℚ := (Ku * z.q1 - 2 / 3) / (2 * z.u - 1) / 2 + if 1 / 2 < z.p then (2 / 3 - Kl * z.q2) / (2 * z.p - 1) else (Ku * z.q2 - 2 / 3) / (1 - 2 * z.p)
def gap (z : Zell) (t : Stp) : ℚ :=
  Shi z - (1 / 4 + t.h / 2) * (2 / 3 - Ku) / (2 * gg z.u t.h) - f7 t.b t.e t.c * (Kl * (z.q3 - 1)) - Kl * (t.b / 6 + 3 * t.e / 40 + 5 * t.c / 112)
def fee (z : Zell) (C : ℚ) (t : Stp) : ℚ :=
  fee7 (t.m ^ 2) C (Xup t.b t.e t.c (t.m ^ 2) (Jup t.m) (4 * t.m ^ 2 * 0.1013212)) (feeH t.b t.e t.c (t.m ^ 2)) (feeZ t.b t.e t.c (t.m ^ 2) C)
    + (2 * z.u - 1) * t.b ^ 2 * C / (9 * (1 / 2 - (2 * z.u - 1) * f7 t.b t.e t.c))
def rate (z : Zell) (C : ℚ) (t : Stp) : ℚ :=
  Plo (alo z.u t.h) (blo z.l z.u t.h (t.m ^ 2)) t.s (C + (1 - z.l) / z.l) (kl * Ulo z.l) (kl * ulo z.l z.u (t.m ^ 2)) - Ku * fee z C t

/-- The conditions on the numbers of the step. -/
def SOK (z : Zell) (C : ℚ) (t : Stp) : Prop :=
  (0 < t.m ∧ t.m ≤ 0.628 ∧ (t.m = 0.628 ∨ C ≤ t.m ^ 4) ∧ 0 ≤ t.h ∧ 0 < t.b ∧ 0 < t.e ∧ 0 < t.c ∧ 0 ≤ t.s ∧ 0 ≤ C) ∧
  L5 t.e t.c ^ 2 ≤ 4 * L3 t.b t.e t.c * L7 t.c ∧ 0 < 1 / 2 - (2 * z.u - 1) * f7 t.b t.e t.c ∧
  t.b + f7 t.b t.e t.c * z.u ^ 2 ≤ (1 + z.l) / 4 - t.h * (1 - z.l) / 2 ∧
  t.e + f7 t.b t.e t.c * z.u ^ 4 ≤ z.l ^ 2 * ((1 + z.l) / 4) + (1 - z.u) / 4 - t.h * (1 - z.l) ^ 3 / 2 ∧
  t.c + f7 t.b t.e t.c * z.u ^ 6 ≤ z.l ^ 2 * (z.l ^ 2 * ((1 + z.l) / 4) + (1 - z.u) / 4) + (1 - z.u) ^ 3 / 4 - t.h * (1 - z.l) ^ 5 / 2 ∧
  0 ≤ alo z.u t.h - 2 * blo z.l z.u t.h (t.m ^ 2) * t.s * (C + (1 - z.l) / z.l) ∧ 0 < rate z C t ∧ gap z t ≤ rate z C t * t.D
instance (z : Zell) (C : ℚ) (t : Stp) : Decidable (SOK z C t) := by unfold SOK; infer_instance

def chain (z : Zell) : ℚ → List Stp → ℚ → Prop
  | C, [], T => C ≤ T
  | C, t :: L, T => SOK z C t ∧ chain z t.D L T
instance dch (z : Zell) : ∀ (C : ℚ) (L : List Stp) (T : ℚ), Decidable (chain z C L T)
  | _, [], _ => inferInstanceAs (Decidable (_ ≤ _))
  | _, t :: L, T => @instDecidableAnd _ _ _ (dch z t.D L T)

/-- The numbers of the cell. -/
def ZOK (z : Zell) : Prop :=
  (1 / 2 ≤ z.l ∧ z.l < z.u ∧ z.u ≤ 9 / 10 ∧ -1 < z.p ∧ z.p ≤ z.l ∧ z.p ≠ 1 / 2) ∧
  (0 ≤ z.q1 ∧ z.q1 ^ 2 * z.u ^ 2 ≤ 2.46 ∧ 1 ≤ z.q1 * sinc 8 (z.q1 ^ 2 * z.u ^ 2)) ∧
  (0 ≤ z.q2 ∧ z.q2 ^ 2 * ((1 - z.p) / 2) ≤ 2.46 ∧
    if 1 / 2 < z.p then z.q2 * sinc 7 (z.q2 ^ 2 * ((1 - z.p) / 2)) ≤ 1 else 1 ≤ z.q2 * sinc 8 (z.q2 ^ 2 * ((1 - z.p) / 2))) ∧
  (1 ≤ z.q3 ∧ z.q3 ^ 2 * z.l ^ 2 ≤ 2.46 ∧ z.q3 * sinc 7 (z.q3 ^ 2 * z.l ^ 2) ≤ 1)
instance (z : Zell) : Decidable (ZOK z) := by unfold ZOK; infer_instance

/-- The cells go from `l` to `u` without a gap, and each ends below `T`. -/
def cover (T : ℚ) : ℚ → List Zell → ℚ → Prop
  | l, [], u => u ≤ l
  | l, z :: L, u => (z.l ≤ l ∧ ZOK z ∧ chain z (0.628 ^ 2) z.L T) ∧ cover T z.u L u
instance dcov (T : ℚ) : ∀ (l : ℚ) (L : List Zell) (u : ℚ), Decidable (cover T l L u)
  | _, [], _ => inferInstanceAs (Decidable (_ ≤ _))
  | _, z :: L, u => @instDecidableAnd _ _ _ (dcov T z.u L u)
end Q
end Every.Band
