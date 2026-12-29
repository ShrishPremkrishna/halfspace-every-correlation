import Band.Dual.Numbers
import Common.Law

/-!
# The parts of the two-square step, as `Prop`s without proofs

`K = Ko`, `κ = k0`, `U = lin v x` on the cube, `V = zq p v I x` on the sparse cube, `B = B4 v`, `D = ∑ v i ^ 6`, `C` the cap of `B`.
The numbers on the right are those of `Numbers.lean`: the short estimates of the errors.
In truncated subtraction `z ^ (S.card - 1)` is `1` at `S = ∅`; there and at even `S` all coefficients below are zero.
-/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure OP MeasureTheory
open scoped Nat
noncomputable section
variable {n : ℕ}

/-! ## Definitions -/

/-- `h_z(x) = (2Φ(z u_z x) - 1)/z`. -/
def hz (z y : ℝ) : ℝ := psi (ell z) y / z
/-- `H_S = κ (-1)^((j-1)/2) (j-2)!! ∏_{i ∈ S} v i`, `j = |S|` odd. -/
def Hr (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if Odd S.card then k0 * (-1) ^ ((S.card - 1) / 2) * ((S.card - 2)‼ : ℕ) * ∏ i ∈ S, v i else 0
/-- The mask characters `Z_T`. -/
def ZS (p : ℝ) (T I : Finset (Fin n)) : ℝ := ∏ i ∈ T, ((if i ∈ I then 1 else 0) - p) / √(p * (1 - p))
/-- The coefficient of `Y_S Z_T` on the sparse cube, `S`, `T` disjoint. -/
def cq (p : ℝ) (F : Finset (Fin n) → Cube n → ℝ) (S T : Finset (Fin n)) : ℝ := EQ p fun I x => F I x * (YS p S I x * ZS p T I)
/-- `h_z(U)` and `h_z(V)`. -/
def ho (z : ℝ) (v : Fin n → ℝ) (x : Cube n) : ℝ := hz z (lin v x)
def hs (p z : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : ℝ := hz z (zq p v I x)
/-- The error of `h_z` from `H_z`, on the cube and (pure coefficients) on the sparse cube. -/
def eo (z : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := coeff (ho z v) S - z ^ (S.card - 1) * Hr v S
def es (p z : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := cq p (hs p z v) S ∅ - z ^ (S.card - 1) * Hr v S
/-- `a` of the lower part. In the upper part `a' = eo (dd r) v`. -/
def ea (r : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := eo (dd r) v S - 2 * dd r * eo r v S
/-- `b`, pure. -/
def eb (r : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := es (pp r) (dd r) v S - 2 * be r * es (pp r) (1 / 2) v S
/-- `b`, mixed: the coefficients of `M = h_d(V) - 2β h_t(V)`. -/
def ex (r : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) : ℝ :=
  cq (pp r) (fun I x => hs (pp r) (dd r) v I x - 2 * be r * hs (pp r) (1 / 2) v I x) S T
def D6 (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 6
/-- `L_z = J_z - ‖H‖_z²`. -/
def Lz (z : ℝ) (v : Fin n → ℝ) : ℝ := Jz z - ∑ S, z ^ (S.card - 1) * Hr v S ^ 2
/-- `E χ_z(U) - E χ_z(N)` and `E χ_z(V) - E χ_z(N)`, `χ_z = chi z / z`. -/
def xo (z : ℝ) (v : Fin n → ℝ) : ℝ := ((Ex fun x => chi z (lin v x)) - chiN z) / z
def xs (p z : ℝ) (v : Fin n → ℝ) : ℝ := ((EQ p fun I x => chi z (zq p v I x)) - chiN z) / z

/-- Directions with `B ≤ C`. -/
def Small (C : ℝ) (v : Fin n → ℝ) : Prop := ∑ i, v i ^ 2 = 1 ∧ B4 v ≤ C

/-! ## Moments of the weights -/

/-- The three weights in use. -/
def Wts (r : ℝ) (M : Mo) : Prop := (r ≤ 0.635 ∧ M = pA r) ∨ M = pT r ∨ M = oneM (dd r)
def Moment : Prop := ∀ r, 1 / 2 < r → r ≤ 9 / 10 → ∀ M, Wts r M →
  (∀ q, 0 ≤ q → q * M.Z < 1 → ∀ i : ℕ,
    IntegrableOn (fun x : ℝ => x ^ (2 * i) * exp (q * x ^ 2 / 2) * M.W x) (Set.Ioi 0) ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * exp (q * x ^ 2 / 2) * M.W x) = M.sg q i ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-M.W x)) ≤ M.ng q i) ∧
  ∀ x : ℝ, 0.51 ≤ x ^ 2 → 0 ≤ M.W x

/-! ## One coordinate, `w = v i ^ 2 * x ^ 2` -/

def Fl (m w : ℝ) : ℝ := exp (w / 2) * (1 - (1 - cos √(m * w)) / m)
def Tl (m w : ℝ) : ℝ := exp (w / 2) * sinc √(m * w)
/-- `Fac9`, without the constant .13. -/
def Fac9 : Prop := ∀ w, 0 ≤ w → w ≤ 1 → 0 ≤ Fl 1 w ∧ Fl 1 w ≤ 1 ∧ 1 - Fl 1 w ≤ w ^ 2 / 12 + 0.035 * w ^ 3 ∧ 1 - Fl 1 w ≤ 0.17 * w ^ 2 ∧
  1 ≤ Tl 1 w ∧ Tl 1 w ≤ exp (w / 3) ∧ w / 3 ≤ Tl 1 w - Fl 1 w ∧ Tl 1 w - Fl 1 w ≤ exp (w / 2) * w / 3
/-- Everywhere, and up to `m w = 9.8`. -/
def Fac10 : Prop := ∀ m w, 4 ≤ m → m ≤ 20 → 0 ≤ w →
  (1 ≤ Fl m w ∧ log (Fl m w) ≤ m * w ^ 2 / 24 ∧ log (Fl m w) ≤ (m - 3) / 24 * w ^ 2 + 0.0375 * w ^ 3 ∧
    0 ≤ 1 - Tl m w / Fl m w ∧ 1 - Tl m w / Fl m w ≤ (m - 3) / 6 * w + 0.225 * w ^ 2 ∧
    (m - 3) / 6 * w - m ^ 2 * w ^ 2 / 120 ≤ 1 - Tl m w / Fl m w) ∧
  (m * w ≤ 9.8 → 0 ≤ Tl m w ∧ Tl m w ≤ 1 ∧ 1 - Tl m w ≤ (m - 3) / 6 * w + 0.10 * w ^ 2 ∧
    (m - 3) / 6 * w - bT m * w ^ 2 ≤ 1 - Tl m w / Fl m w)
def Factors : Prop := Fac9 ∧ Fac10

/-- `G_S`, on the cube with `m = 1`, `T = ∅`; on the sparse cube with `m = 1/p`, `T` the mask positions. -/
def GX (m : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) (x : ℝ) : ℝ := ∏ i, if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else
  if i ∈ T then -(exp (v i ^ 2 * x ^ 2 / 2) * √(1 / m * (1 - 1 / m)) * (1 - cos √(m * (v i ^ 2 * x ^ 2)))) else Fl m (v i ^ 2 * x ^ 2)
/-- The right side of `Coef`. -/
def cof (m z : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) : ℝ :=
  (-1) ^ ((S.card - 1) / 2) * Ko * (∏ i ∈ S, v i) * ∫ x in Set.Ioi (0 : ℝ), 1 / z * exp (-x ^ 2 / (2 * z ^ 2)) * x ^ (S.card - 1) * GX m v S T x
def Coef : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (z : ℝ) (S T : Finset (Fin n)), ∑ i, v i ^ 2 = 1 → 0 < z → z < 1 → Odd S.card → Disjoint S T →
  coeff (ho z v) S = cof 1 z v S ∅ ∧ ∀ p, 0 < p → p < 1 → cq p (hs p z v) S T = cof (1 / p) z v S T

/-! ## Norms -/

/-- Ordinary pair at the two weights of the lower part, ordinary single weight in the upper part, sparse pair at weight 2. -/
def PureA : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C q : ℝ), Dom r C → r ≤ 0.635 → Small C v → 1 ≤ q → q ≤ 1 / r →
  ∑ S : Finset (Fin n) with 3 ≤ S.card, q ^ (S.card - 1) * ea r v S ^ 2 ≤ (Dl r * nO (pA r) C q) ^ 2 * B4 v ∧
  ∑ i, ea r v {i} ^ 2 ≤ (Dl r * nO1 (pA r) C q) ^ 2 * B4 v
def PureD : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → 0.635 ≤ r → Small C v →
  ∑ S : Finset (Fin n) with 3 ≤ S.card, (1 / (2 * pp r)) ^ (S.card - 1) * eo (dd r) v S ^ 2 ≤ nO (oneM (dd r)) C (1 / (2 * pp r)) ^ 2 * B4 v ∧
  ∑ i, eo (dd r) v {i} ^ 2 ≤ nO1 (oneM (dd r)) C (1 / (2 * pp r)) ^ 2 * B4 v
def PureT : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → Small C v →
  ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * eb r v S ^ 2 ≤ (Dl r * nS (pT r) (mm r) C 2) ^ 2 * B4 v
def Pure : Prop := PureA ∧ PureD ∧ PureT
/-- The mixed coefficients on the sparse cube. -/
def Mixed : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → Small C v →
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r v S T ^ 2 ≤
    (Dl r * nX r C) ^ 2 * B4 v
/-- The error of the single function `h_r` on the levels from 3 on. -/
def Large : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → 0.635 ≤ r → Small C v →
  ∑ S : Finset (Fin n) with 3 ≤ S.card, eo r v S ^ 2 ≤ nL r C ^ 2 * B4 v

/-! ## Collisions, signed contraction, scalar remainders -/

/-- `Draws`, summed. -/
def DrawsA : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → r ≤ 0.635 → Small C v →
  Lz (dd r) v - dd r * Lz r v - be r * Lz (1 / 2) v ≤
    (cz (dd r) - dd r * cz r - be r * cz (1 / 2)) * B4 v + Dl r * (l3 r * D6 v + C * l4 r * B4 v)
def DrawsD : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → 0.635 ≤ r → Small C v →
  Lz (dd r) v - be r * Lz (1 / 2) v ≤ (cz (dd r) - be r * cz (1 / 2)) * B4 v + lH r C * B4 v
def Draws : Prop := DrawsA ∧ DrawsD
/-- The pairings with the reference vector. -/
def SignedA : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → r ≤ 0.635 → Small C v →
  -∑ S, Hr v S * ea r v S ≤ -((nz (dd r) - 2 * dd r * nz r) + 6 * (cz (dd r) - 2 * dd r * cz r)) / 12 * B4 v +
    Dl r * (sA r C * B4 v - sA' r C * D6 v)
def SignedD : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → 0.635 ≤ r → Small C v →
  -∑ S, Hr v S * eo (dd r) v S ≤ -(nz (dd r) + 6 * cz (dd r)) / 12 * B4 v + sD r C * B4 v
def SignedT : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → Small C v →
  -∑ S, Hr v S * eb r v S ≤ (mm r - 3) * ((nz (dd r) - 2 * be r * nz (1 / 2)) + 6 * (cz (dd r) - 2 * be r * cz (1 / 2))) / 24 * B4 v +
    Dl r * sT r C * B4 v
def Signed : Prop := SignedA ∧ SignedD ∧ SignedT
/-- The means of `χ`. -/
def ScalarA : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → r ≤ 0.635 → Small C v →
  -xo (dd r) v + 2 * dd r * xo r v ≤ (nz (dd r) - 2 * dd r * nz r) / 12 * B4 v + Dl r * fA r C * B4 v
def ScalarD : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → 0.635 ≤ r → Small C v →
  -xo (dd r) v ≤ nz (dd r) / 12 * B4 v + fD r C * B4 v
def ScalarT : Prop := ∀ (n : ℕ) (v : Fin n → ℝ) (r C : ℝ), Dom r C → Small C v →
  -xs (pp r) (dd r) v + 2 * be r * xs (pp r) (1 / 2) v ≤
    -(mm r - 3) * (nz (dd r) - 2 * be r * nz (1 / 2)) / 24 * B4 v + Dl r * gT r C * B4 v
def Scalar : Prop := ScalarA ∧ ScalarD ∧ ScalarT

/-! ## The rows, the last slopes and the arithmetic -/

/-- The eleven rows: cap `C` and slope `c`, `up` for the upper part. -/
structure DRow where
  l : ℚ
  u : ℚ
  C : ℚ
  c : ℚ
  up : Bool
def drows : List DRow :=
  [⟨0.5, 0.6, 0.005, 0.007475, false⟩, ⟨0.6, 0.635, 0.004, 0.007671, false⟩, ⟨0.635, 0.65, 0.004, 0.007671, true⟩,
   ⟨0.65, 0.707, 0.004, 0.00922, true⟩, ⟨0.707, 0.75, 0.004, 0.011121, true⟩, ⟨0.75, 0.8, 0.003, 0.01137, true⟩,
   ⟨0.8, 0.83, 0.00245, 0.012258, true⟩, ⟨0.83, 0.85, 0.00205, 0.012057, true⟩, ⟨0.85, 0.875, 0.00165, 0.012086, true⟩,
   ⟨0.875, 0.89, 0.0013, 0.011546, true⟩, ⟨0.89, 0.9, 0.0011, 0.011242, true⟩]
/-- The slopes for the last comparison. -/
def SlopeD : Prop := ∀ w ∈ drows, ∀ r : ℝ, (w.l : ℝ) ≤ r → r ≤ w.u → ∃ W : ℝ, Joint r w.C W ∧ W < 2 * k0 * sig r * (w.c : ℝ)
/-- The certificate: 68 cells. -/
def Arithmetic : Prop := ∀ w ∈ drows, ∀ r : ℝ, 1 / 2 < r → (w.l : ℝ) ≤ r → r ≤ w.u →
  0.001 < if w.up then gapH r w.C w.c else gapL r w.C w.c

end
end Every.Band.Dual
