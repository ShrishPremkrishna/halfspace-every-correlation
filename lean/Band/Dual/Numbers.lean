import Band.Interfaces

/-!
# The numbers of the two-square step

The bounds of the errors, on the reals, with minima and maxima in place of the branches. The lower part is used for `r ≤ .635`, the upper part from there on.
All prices are per `B`, or per `B Δ` with `Δ = 2r-1` where the text says so. A moment `I_k` has `k = 2i` and the argument `i`; a degree is `j = 2l+1` and has the argument `l`.
-/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure
open scoped Nat
noncomputable section

/-! ## Parameters: `p`, `d = α`, `m`, `Δ`, `η`, `u_d`, `β`, and `n_z`, `c_z`, `J_z` -/
def Ko : ℝ := 2 / π
/-- `Y_0 = U_0²`, `U_0 = 15/4`. -/
def Yo : ℝ := (15 / 4) ^ 2
def pp (r : ℝ) : ℝ := (1 - r) / 2
def dd (r : ℝ) : ℝ := √(pp r)
def mm (r : ℝ) : ℝ := 1 / pp r
def Dl (r : ℝ) : ℝ := 2 * r - 1
def et (r : ℝ) : ℝ := r / (2 * (1 - pp r))
def uz (z : ℝ) : ℝ := 1 / √(1 - z ^ 2)
def ud (r : ℝ) : ℝ := 1 / √(1 - pp r)
def be (r : ℝ) : ℝ := ud r * √(3 / 4) / 2
def nz (z : ℝ) : ℝ := Ko * z ^ 2 * (1 - 2 * z ^ 2) * uz z
def cz (z : ℝ) : ℝ := Ko * z ^ 2 * uz z ^ 3 / 2
def Jz (z : ℝ) : ℝ := G z / z

/-- Where the numbers are used: `C` is a cap of `B`. In every row of `rows` it holds with `C = C2`. -/
structure Dom (r C : ℝ) : Prop where
  lo : 1 / 2 < r
  hi : r ≤ 9 / 10
  pos : 0 < C
  cap : C ≤ 0.005
  /-- `m s Y_0 ≤ 9.8`; also `s Y_0 ≤ 1` by `cap`. -/
  far : mm r * √C * Yo ≤ 9.8
  mC : mm r * C ≤ 0.033
  mix : C * (mm r / 24 + (1 + (mm r - 1) / et r) / 8) * Yo ^ 2 ≤ 2.46

/-! ## Weights and their moments

`W` is the weight; `sg q i` is the signed moment `I_{2i}(q; W)`, `ng q i` bounds that of the negative part. `tl q s` is `𝒯(q)` of `Pure`.
`st C a e` is the tail of the signed terms: `a = |l-3|/6`, `e` the coefficient of `y²` (`s/6` on the ordinary cube, 0 on the sparse one). -/
structure Mo where
  Z : ℝ
  W : ℝ → ℝ
  sg : ℝ → ℕ → ℝ
  ng : ℝ → ℕ → ℝ
  tl : ℝ → ℝ → ℝ
  st : ℝ → ℝ → ℝ → ℝ

/-- `I_{2i}(q; |W|)`, upper bound. -/
def Mo.ab (M : Mo) (q : ℝ) (i : ℕ) : ℝ := M.sg q i + 2 * M.ng q i
/-- `I_{2i}(q; W_+)`, upper bound. -/
def Mo.ps (M : Mo) (q : ℝ) (i : ℕ) : ℝ := M.sg q i + M.ng q i

/-- `∫_{U_0}^∞ x^j e^{-A x²/2}` is at most `e^{-A Y_0/2}/A` times this. -/
def hj (A : ℝ) : ℕ → ℝ
  | 0 => 4 / 15
  | 1 => 1
  | j + 2 => (15 / 4) ^ (j + 1) + (j + 1) * hj A j / A
def gj (C a e A : ℝ) (j : ℕ) : ℝ := 2.51 / (C * Yo ^ 2) * hj A (3 + j) + a * (hj A (2 + j) + hj A (4 + j) / 4) + e * hj A (4 + j)

/-- The pair `z` against `d`: `L = u_d/u_z`, `h = (z²-p)/Δ`. -/
def sgP (z p L h q : ℝ) : ℕ → ℝ
  | 0 => k0 * (q - 1) * h / ((1 - q * z ^ 2) * (1 - q * p) * (1 - p) * (L / √(1 - q * z ^ 2) + 1 / √(1 - q * p)))
  | i + 1 => (2 * i + 1) * z ^ 2 / (1 - q * z ^ 2) * sgP z p L h q i +
      k0 * ((2 * i + 1)‼ : ℕ) * (p / (1 - q * p)) ^ i / √(1 - q * p) * h / ((1 - q * z ^ 2) * (1 - q * p))
def HP (z p L h : ℝ) : ℝ := h / (√p * z * (1 - p) * (z + √p * L))
def XP (z p L h : ℝ) : ℝ := 2 * p * z ^ 2 * HP z p L h * z / (L * h)
/-- The bound does not depend on `q` (`e^{-Ey/(2p)} ≤ 1`). -/
def ngP (z p L h : ℝ) (_q : ℝ) (i : ℕ) : ℝ :=
  2 * Ko * HP z p L h * √(XP z p L h) * XP z p L h ^ i / ((2 * i + 1) * (2 * i + 3))
def tlP (z p L h D q s : ℝ) : ℝ :=
  let A := 1 / z ^ 2 - q
  let v := L / z * exp (-A * Yo / 2) / A
  2 * Ko * min (v * h / (2 * p * z ^ 2) * (Yo + 2 / A)) (v / D) / (Yo * s)
def stP (z p L h D C a e : ℝ) : ℝ :=
  let A := 1 / z ^ 2 - 1
  k0 * Ko * L / z * exp (-Yo * A / 2) / A * min (gj C a e A 2 * h / (2 * p * z ^ 2)) (gj C a e A 0 / D)
def pairM (z p L h D : ℝ) : Mo where
  Z := z ^ 2
  W x := (L / z * exp (-x ^ 2 / (2 * z ^ 2)) - 1 / √p * exp (-x ^ 2 / (2 * p))) / D
  sg := sgP z p L h
  ng := ngP z p L h
  tl := tlP z p L h D
  st := stP z p L h D

/-- The ordinary pair `r` against `d`: `a = h_d - 2α h_r` less its reference is `-Δ` times `Coef` with this weight. Used for `r ≤ .635`. -/
def pA (r : ℝ) : Mo := pairM r (pp r) (2 * dd r) ((1 + r) / 2) (Dl r)
/-- The sparse pair `1/2` against `d`. -/
def pT (r : ℝ) : Mo := pairM (1 / 2) (pp r) (2 * be r) (1 / 4) (Dl r)
/-- A single weight `z`. -/
def oneM (z : ℝ) : Mo where
  Z := z ^ 2
  W x := 1 / z * exp (-x ^ 2 / (2 * z ^ 2))
  sg q i := k0 / √(1 - q * z ^ 2) * (z ^ 2 / (1 - q * z ^ 2)) ^ i * ((2 * i - 1)‼ : ℕ)
  ng _ _ := 0
  tl q s := let A := 1 / z ^ 2 - q; 2 * Ko * (1 / z * exp (-A * Yo / 2) / A) / (Yo * s)
  st C a e := let A := 1 / z ^ 2 - 1; k0 * Ko / z * exp (-Yo * A / 2) / A * gj C a e A 0

/-! ## Norms -/
/-- `A_*`. -/
def As (s : ℝ) : ℝ := 1 + s * (exp (2 * Yo * s / 3) - 1)
/-- `(8A² + 8W/7) q^{j-1}/j!` on the ordinary cube, `j = 2l+1`, in place of `U_j² = (A + √W)²`. -/
def tO (M : Mo) (C q : ℝ) (l : ℕ) : ℝ :=
  (8 * (0.17 * √C * M.ab 0 (l + 2)) ^ 2 + 8 / 7 * (M.ab (4 * √C / 3) (l + 1) / 3) ^ 2 *
    ((2 * l + 1) * √C * As √C ^ (2 * l) + (2 * l + 1) * (2 * l) * C * As √C ^ (2 * l - 1))) * q ^ (2 * l) / ((2 * l + 1)! : ℕ)
/-- Degrees at least three, and degree one, on the ordinary cube. -/
def nO (M : Mo) (C q : ℝ) : ℝ := √(∑ l ∈ range 12, tO M C q (l + 1) + 8 * tO M C q 13) + M.tl q √C
def nO1 (M : Mo) (C q : ℝ) : ℝ := √(tO M C q 0) + M.tl q √C
/-- The sparse cube, `m = 1/p`. -/
def tS (M : Mo) (m C q : ℝ) (l : ℕ) : ℝ :=
  (8 * (√C * m / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 2)) ^ 2 + 8 / 7 * (M.ab 0 (l + 1) * (m - 3) / 6 + M.ab 0 (l + 2) * 0.10 * √C) ^ 2 *
    ((2 * l + 1) * √C + (2 * l + 1) * (2 * l) * C)) * q ^ (2 * l) / ((2 * l + 1)! : ℕ)
/-- All degrees, on the sparse cube. -/
def nS (M : Mo) (m C q : ℝ) : ℝ := √(∑ l ∈ range 13, tS M m C q l + 8 * tS M m C q 13) + M.tl q √C
/-- `e` and `q` of `Mixed`. -/
def eX (r C : ℝ) : ℝ := C * (mm r / 24 + (1 + (mm r - 1) / et r) / 8)
def qX (r C : ℝ) : ℝ := 2 * √C * max 0 (1 / 2 - mm r / 12)
def tX (r C : ℝ) (l : ℕ) : ℝ :=
  ((pT r).ab (qX r C) (l + 1) + eX r C * (pT r).ab (qX r C) (l + 3) + 1.6 * eX r C ^ 2 * (pT r).ab (qX r C) (l + 5)) ^ 2 * 2 ^ (2 * l) / ((2 * l + 1)! : ℕ)
/-- `Mixed`: the right side. -/
def nX (r C : ℝ) : ℝ :=
  √((∑ l ∈ range 9, tX r C l + 4 * tX r C 9) * (mm r - 1) / et r) / 2 + (pT r).tl (1 + (1 - pp r) / r) √C * √(1 / 2)
/-- `Large`, without the factor `2p/r²`. -/
def nL (r C : ℝ) : ℝ := k0 * r ^ 2 * uz r ^ 3 / 3 * √(√C + 3 * C * r ^ 2 * uz r ^ 2)

/-! ## The signed terms. `sA` and `sT` per `B Δ`, `sD` per `B`; `sA' ` is the saving per `D Δ` -/
/-- The first line of `Signed` without the constant .13, integrated; `N i` a bound of the moments used. -/
def s15 (C : ℝ) (N : ℕ → ℝ) : ℝ :=
  0.035 * √C * N 3 + √C * N 2 / 3 + C * (N 2 + N 3) / 6 + 0.17 * C * N 3 / 3
def sA (r C : ℝ) : ℝ :=
  k0 * (s15 C ((pA r).ng 1) + C * (0.126 * (pA r).ps 1 3 + (pA r).ps 1 4 / 288)) + (pA r).st C (1 / 3) (√C / 6)
def sA' (r C : ℝ) : ℝ := k0 * ((1 - √C) / 6 * ((pA r).sg 1 2 - (1 - √C) * √C * (pA r).ps 1 3 / 4))
def sD (r C : ℝ) : ℝ := k0 * s15 C ((oneM (dd r)).sg 1) + (oneM (dd r)).st C (1 / 3) (√C / 6)
/-- `b` of `Fac10`. -/
def bT (m : ℝ) : ℝ := 0.03 + max 0 ((m - 8) * 0.15)
def sT (r C : ℝ) : ℝ :=
  let m := mm r
  let a := (m - 3) / 6
  let P := (pT r).ps 1
  let N := (pT r).ng 1
  k0 * ((a + bT m) * √C * P 2 + a * C * (P 2 + P 3) / 2 + (m / 6) ^ 2 * C * P 3 / 2 + 0.0375 * √C * P 3 + 0.56 * (m / 24) ^ 2 * C * P 4 +
    (0.225 * 1.002 * √C * N 2 + 0.002 * a * N 1 + a / 4 * N 2)) + (pT r).st C a 0

/-! ## The scalar remainders. `gT`, `fA` per `B Δ`, `fD` per `B` -/
def gT (r C : ℝ) : ℝ :=
  Ko * k0 * ud r * 2.25 / (3 * (1 - pp r)) * ((max (mm r ^ 2 / 720) 0.0375 * √C + mm r ^ 2 * C / 1152 * 3 / (0.7 ^ 2 * √0.7)) / k0 +
    0.03 * mm r ^ 2 * C + 0.0001)
def ftl (C : ℝ) : ℝ := 0.144 * C + 0.00002
/-- The whole scalar error on the ordinary cube, before the factor of the scales. -/
def f0 (r C : ℝ) : ℝ := Ko * k0 * ud r * ((0.035 * √C + 3 * C / 288) / k0 + ftl C)
def fD (r C : ℝ) : ℝ := f0 r C * (3 * (pp r / (1 - pp r)))
def fA (r C : ℝ) : ℝ := f0 r C * (2.25 * ((r + 1) / (2 * (1 - pp r) * (1 - r ^ 2))))

/-! ## Collisions. `l3 r` per `D Δ`, `l4 r` per `B² Δ`, `lH` per `B` -/
def l3one (r Z h : ℝ) : ℝ := Ko * ud r * h / (2 * (1 - pp r) * (1 - Z)) * (1 + 3 * (pp r / (1 - pp r) + Z / (1 - Z))) / 3
def l4one (r Z h : ℝ) : ℝ :=
  let v := Z / (1 - Z)
  let w := pp r / (1 - pp r)
  Ko * ud r * h / (2 * (1 - pp r) * (1 - Z)) * 3 * (3 * (v + w) + 5 * (v ^ 2 + v * w + w ^ 2)) / 8
def l3 (r : ℝ) : ℝ := l3one r (r ^ 2) ((1 + r) / 2) + l3one r (1 / 4) (1 / 4)
def l4 (r : ℝ) : ℝ := l4one r (r ^ 2) ((1 + r) / 2) + l4one r (1 / 4) (1 / 4)
/-- `a_j = κ² ((j-2)!!)²/j!`, `j = 2l+1`. -/
def aj (l : ℕ) : ℝ := Ko * ((2 * l - 1)‼ : ℕ) ^ 2 / ((2 * l + 1)! : ℕ)
/-- The two multipliers of `Draws` in degree `2l+1`, at `D ≤ s B`, `B ≤ C`. -/
def mj (C : ℝ) (l : ℕ) : ℝ := (2 * l + 1) * (2 * l) * (2 * l - 1) * (√C / 3 + C * (2 * l - 2) / 8)
def lH (r C : ℝ) : ℝ :=
  Ko * be r / √(3 / 4) * (√C * (1 / 3) * 2 / 3 + C * 3 * (1 / 3) ^ 2 * (3 + 5 / 3) / 8) -
    ∑ l ∈ range 3, aj l * min (be r * (1 / 4) ^ l) (pp r ^ l) * mj C l

/-! ## What is left, per `B Δ`. `c` is the slope: `x - κ ≤ c B` -/
/-- `h = 2p/r`, `ρ = h²/(4αβ)`. -/
def hh (r : ℝ) : ℝ := 2 * pp r / r
def rh (r : ℝ) : ℝ := hh r ^ 2 / (4 * dd r * be r)
/-- `(1-ρ)/Δ`. -/
def hden (r : ℝ) : ℝ := (20 / 3 + 4 * Dl r + 4 * Dl r ^ 2 + 4 / 3 * Dl r ^ 3) / ((1 + Dl r) ^ 4 * (1 + rh r))
/-- The third norm of the lower part, `‖C R⁻¹ a_+‖_2`. -/
def nY (r C : ℝ) : ℝ := nO (pA r) C (max 1 (2 * pp r / r ^ 2)) * min 1 (2 * pp r / r ^ 2)
/-- The available amount, less the mixed norm, the signed term and the scalar remainder of the sparse cube. -/
def base (r C : ℝ) : ℝ := Ko * ud r * (mm r / 24) - nX r C ^ 2 * Dl r / (4 * be r) - sT r C - gT r C
def prL (r C c : ℝ) : ℝ :=
  c * nO1 (pA r) C (1 / r) * √C + nO (pA r) C (1 / r) ^ 2 * Dl r / (4 * dd r) +
    (nS (pT r) (mm r) C 2 + nY r C / (2 * dd r)) ^ 2 / (4 * be r * hden r)
def gapL (r C c : ℝ) : ℝ := base r C - prL r C c - sA r C - fA r C - (√C * max 0 (l3 r - sA' r C) + C * l4 r)
/-- `e`, `ω`, `q` of (10.4), per `√B`. -/
def eH (r C : ℝ) : ℝ := nO (oneM (dd r)) C (1 / (2 * pp r))
def wH (r C : ℝ) : ℝ := 2 * pp r / r ^ 2 * nL r C
def qH (r C : ℝ) : ℝ := nS (pT r) (mm r) C 2 * Dl r
def prH (r C c : ℝ) : ℝ :=
  c * nO1 (oneM (dd r)) C (1 / (2 * pp r)) * √C + eH r C * wH r C + (wH r C + qH r C) ^ 2 / (4 * be r) +
    hh r ^ 2 * (eH r C + (wH r C + qH r C) / (2 * be r)) ^ 2 / (4 * dd r - hh r ^ 2 / be r) + k0 * ud r * c
def gapH (r C c : ℝ) : ℝ := base r C - (prH r C c + sD r C + fD r C + lH r C) / Dl r

end
end Every.Band.Dual
