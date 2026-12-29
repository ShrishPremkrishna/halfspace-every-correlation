import Band.Dual.Cert.Iv

/-!
# The functions of `Numbers.lean` on intervals, line by line

Every function here has the name and the shape of its original; `Sound.lean` follows the shape. `R` is the cell of `r`.
-/
namespace Every.Band.Dual.Cert.F
open Iv
open scoped Nat
noncomputable section
local infixl:65 " +ᵢ " => Iv.add
local infixl:65 " -ᵢ " => Iv.sub
local infixl:70 " *ᵢ " => Iv.mul
local infixl:70 " /ᵢ " => Iv.div
local infixr:75 " ^ᵢ " => Iv.pow
local notation:max "#" n:max => Iv.nat n
def neg (I : Iv) : Iv := #0 -ᵢ I

/-- `2/π`. -/
def Ko : Iv := ⟨.ofNat 11743562013128004905, .ofNat 11743562013128004907, true⟩
def k0 : Iv := sqrt Ko
def Yo : Iv := (#15 /ᵢ #4) ^ᵢ 2
def pp (R : Iv) : Iv := (#1 -ᵢ R) /ᵢ #2
def dd (R : Iv) : Iv := sqrt (pp R)
def mm (R : Iv) : Iv := #1 /ᵢ pp R
def Dl (R : Iv) : Iv := #2 *ᵢ R -ᵢ #1
def et (R : Iv) : Iv := R /ᵢ (#2 *ᵢ (#1 -ᵢ pp R))
def uz (z : Iv) : Iv := #1 /ᵢ sqrt (#1 -ᵢ z ^ᵢ 2)
def ud (R : Iv) : Iv := #1 /ᵢ sqrt (#1 -ᵢ pp R)
def be (R : Iv) : Iv := ud R *ᵢ sqrt (#3 /ᵢ #4) /ᵢ #2

/-! ## Weights -/
structure Mo where
  sg : Iv → ℕ → Iv
  ng : Iv → ℕ → Iv
  tl : Iv → Iv → Iv
  st : Iv → Iv → Iv → Iv
def Mo.ab (M : Mo) (q : Iv) (i : ℕ) : Iv := M.sg q i +ᵢ #2 *ᵢ M.ng q i
def Mo.ps (M : Mo) (q : Iv) (i : ℕ) : Iv := M.sg q i +ᵢ M.ng q i
def hj (A : Iv) : ℕ → Iv
  | 0 => #4 /ᵢ #15
  | 1 => #1
  | j + 2 => (#15 /ᵢ #4) ^ᵢ (j + 1) +ᵢ #(j + 1) *ᵢ hj A j /ᵢ A
def gj (C a e A : Iv) (j : ℕ) : Iv := rat 251 100 /ᵢ (C *ᵢ Yo ^ᵢ 2) *ᵢ hj A (3 + j) +ᵢ a *ᵢ (hj A (2 + j) +ᵢ hj A (4 + j) /ᵢ #4) +ᵢ e *ᵢ hj A (4 + j)
def sgP (z p L h q : Iv) (i : ℕ) : Iv :=
  Nat.rec (k0 *ᵢ (q -ᵢ #1) *ᵢ h /ᵢ ((#1 -ᵢ q *ᵢ z ^ᵢ 2) *ᵢ (#1 -ᵢ q *ᵢ p) *ᵢ (#1 -ᵢ p) *ᵢ (L /ᵢ sqrt (#1 -ᵢ q *ᵢ z ^ᵢ 2) +ᵢ #1 /ᵢ sqrt (#1 -ᵢ q *ᵢ p))))
    (fun i s => #(2 * i + 1) *ᵢ z ^ᵢ 2 /ᵢ (#1 -ᵢ q *ᵢ z ^ᵢ 2) *ᵢ s +ᵢ
      k0 *ᵢ #((2 * i + 1)‼) *ᵢ (p /ᵢ (#1 -ᵢ q *ᵢ p)) ^ᵢ i /ᵢ sqrt (#1 -ᵢ q *ᵢ p) *ᵢ h /ᵢ ((#1 -ᵢ q *ᵢ z ^ᵢ 2) *ᵢ (#1 -ᵢ q *ᵢ p))) i
def HP (z p L h : Iv) : Iv := h /ᵢ (sqrt p *ᵢ z *ᵢ (#1 -ᵢ p) *ᵢ (z +ᵢ sqrt p *ᵢ L))
def XP (z p L h : Iv) : Iv := #2 *ᵢ p *ᵢ z ^ᵢ 2 *ᵢ HP z p L h *ᵢ z /ᵢ (L *ᵢ h)
def ngP (z p L h _q : Iv) (i : ℕ) : Iv :=
  #2 *ᵢ Ko *ᵢ HP z p L h *ᵢ sqrt (XP z p L h) *ᵢ XP z p L h ^ᵢ i /ᵢ (#(2 * i + 1) *ᵢ (#(2 * i) +ᵢ #3))
def tlP (z p L h D q s : Iv) : Iv :=
  let A := #1 /ᵢ z ^ᵢ 2 -ᵢ q
  let v := L /ᵢ z *ᵢ Iv.exp (neg A *ᵢ Yo /ᵢ #2) /ᵢ A
  #2 *ᵢ Ko *ᵢ mind (v *ᵢ h /ᵢ (#2 *ᵢ p *ᵢ z ^ᵢ 2) *ᵢ (Yo +ᵢ #2 /ᵢ A)) v D /ᵢ (Yo *ᵢ s)
def stP (z p L h D C a e : Iv) : Iv :=
  let A := #1 /ᵢ z ^ᵢ 2 -ᵢ #1
  k0 *ᵢ Ko *ᵢ L /ᵢ z *ᵢ Iv.exp (neg Yo *ᵢ A /ᵢ #2) /ᵢ A *ᵢ mind (gj C a e A 2 *ᵢ h /ᵢ (#2 *ᵢ p *ᵢ z ^ᵢ 2)) (gj C a e A 0) D
def pairM (z p L h D : Iv) : Mo where
  sg := sgP z p L h
  ng := ngP z p L h
  tl := tlP z p L h D
  st := stP z p L h D
def pA (R : Iv) : Mo := pairM R (pp R) (#2 *ᵢ dd R) ((#1 +ᵢ R) /ᵢ #2) (Dl R)
def pT (R : Iv) : Mo := pairM (#1 /ᵢ #2) (pp R) (#2 *ᵢ be R) (#1 /ᵢ #4) (Dl R)
def oneM (z : Iv) : Mo where
  sg q i := k0 /ᵢ sqrt (#1 -ᵢ q *ᵢ z ^ᵢ 2) *ᵢ (z ^ᵢ 2 /ᵢ (#1 -ᵢ q *ᵢ z ^ᵢ 2)) ^ᵢ i *ᵢ #((2 * i - 1)‼)
  ng _ _ := #0
  tl q s := let A := #1 /ᵢ z ^ᵢ 2 -ᵢ q; #2 *ᵢ Ko *ᵢ (#1 /ᵢ z *ᵢ Iv.exp (neg A *ᵢ Yo /ᵢ #2) /ᵢ A) /ᵢ (Yo *ᵢ s)
  st C a e := let A := #1 /ᵢ z ^ᵢ 2 -ᵢ #1; k0 *ᵢ Ko /ᵢ z *ᵢ Iv.exp (neg Yo *ᵢ A /ᵢ #2) /ᵢ A *ᵢ gj C a e A 0

/-! ## Norms -/
def As (s : Iv) : Iv := #1 +ᵢ s *ᵢ (Iv.exp (#2 *ᵢ Yo *ᵢ s /ᵢ #3) -ᵢ #1)
def tO (M : Mo) (C q : Iv) (l : ℕ) : Iv :=
  (#8 *ᵢ (rat 17 100 *ᵢ sqrt C *ᵢ M.ab #0 (l + 2)) ^ᵢ 2 +ᵢ #8 /ᵢ #7 *ᵢ (M.ab (#4 *ᵢ sqrt C /ᵢ #3) (l + 1) /ᵢ #3) ^ᵢ 2 *ᵢ
    (#(2 * l + 1) *ᵢ sqrt C *ᵢ As (sqrt C) ^ᵢ (2 * l) +ᵢ #(2 * l + 1) *ᵢ #(2 * l) *ᵢ C *ᵢ As (sqrt C) ^ᵢ (2 * l - 1))) *ᵢ q ^ᵢ (2 * l) /ᵢ #((2 * l + 1)!)
def nO (M : Mo) (C q : Iv) : Iv := sqrt (sum (fun l => tO M C q (l + 1)) 12 +ᵢ #8 *ᵢ tO M C q 13) +ᵢ M.tl q (sqrt C)
def nO1 (M : Mo) (C q : Iv) : Iv := sqrt (tO M C q 0) +ᵢ M.tl q (sqrt C)
def tS (M : Mo) (m C q : Iv) (l : ℕ) : Iv :=
  (#8 *ᵢ (sqrt C *ᵢ m /ᵢ #24 *ᵢ Iv.exp (m *ᵢ C *ᵢ Yo ^ᵢ 2 /ᵢ #24) *ᵢ M.ab #0 (l + 2)) ^ᵢ 2 +ᵢ
    #8 /ᵢ #7 *ᵢ (M.ab #0 (l + 1) *ᵢ (m -ᵢ #3) /ᵢ #6 +ᵢ M.ab #0 (l + 2) *ᵢ rat 1 10 *ᵢ sqrt C) ^ᵢ 2 *ᵢ
    (#(2 * l + 1) *ᵢ sqrt C +ᵢ #(2 * l + 1) *ᵢ #(2 * l) *ᵢ C)) *ᵢ q ^ᵢ (2 * l) /ᵢ #((2 * l + 1)!)
def nS (M : Mo) (m C q : Iv) : Iv := sqrt (sum (fun l => tS M m C q l) 13 +ᵢ #8 *ᵢ tS M m C q 13) +ᵢ M.tl q (sqrt C)
def eX (R C : Iv) : Iv := C *ᵢ (mm R /ᵢ #24 +ᵢ (#1 +ᵢ (mm R -ᵢ #1) /ᵢ et R) /ᵢ #8)
def qX (R C : Iv) : Iv := #2 *ᵢ sqrt C *ᵢ Iv.max #0 (#1 /ᵢ #2 -ᵢ mm R /ᵢ #12)
def tX (R C : Iv) (l : ℕ) : Iv :=
  ((pT R).ab (qX R C) (l + 1) +ᵢ eX R C *ᵢ (pT R).ab (qX R C) (l + 3) +ᵢ rat 8 5 *ᵢ eX R C ^ᵢ 2 *ᵢ (pT R).ab (qX R C) (l + 5)) ^ᵢ 2 *ᵢ #2 ^ᵢ (2 * l) /ᵢ
    #((2 * l + 1)!)
def nX (R C : Iv) : Iv :=
  sqrt ((sum (fun l => tX R C l) 9 +ᵢ #4 *ᵢ tX R C 9) *ᵢ (mm R -ᵢ #1) /ᵢ et R) /ᵢ #2 +ᵢ (pT R).tl (#1 +ᵢ (#1 -ᵢ pp R) /ᵢ R) (sqrt C) *ᵢ sqrt (#1 /ᵢ #2)
def nL (R C : Iv) : Iv := k0 *ᵢ R ^ᵢ 2 *ᵢ uz R ^ᵢ 3 /ᵢ #3 *ᵢ sqrt (sqrt C +ᵢ #3 *ᵢ C *ᵢ R ^ᵢ 2 *ᵢ uz R ^ᵢ 2)

/-! ## The signed terms -/
def s15 (C : Iv) (N : ℕ → Iv) : Iv :=
  rat 35 1000 *ᵢ sqrt C *ᵢ N 3 +ᵢ sqrt C *ᵢ N 2 /ᵢ #3 +ᵢ C *ᵢ (N 2 +ᵢ N 3) /ᵢ #6 +ᵢ rat 17 100 *ᵢ C *ᵢ N 3 /ᵢ #3
def sA (R C : Iv) : Iv :=
  k0 *ᵢ (s15 C ((pA R).ng #1) +ᵢ C *ᵢ (rat 126 1000 *ᵢ (pA R).ps #1 3 +ᵢ (pA R).ps #1 4 /ᵢ #288)) +ᵢ (pA R).st C (#1 /ᵢ #3) (sqrt C /ᵢ #6)
def sA' (R C : Iv) : Iv := k0 *ᵢ ((#1 -ᵢ sqrt C) /ᵢ #6 *ᵢ ((pA R).sg #1 2 -ᵢ (#1 -ᵢ sqrt C) *ᵢ sqrt C *ᵢ (pA R).ps #1 3 /ᵢ #4))
def sD (R C : Iv) : Iv := k0 *ᵢ s15 C ((oneM (dd R)).sg #1) +ᵢ (oneM (dd R)).st C (#1 /ᵢ #3) (sqrt C /ᵢ #6)
def bT (m : Iv) : Iv := rat 3 100 +ᵢ Iv.max #0 ((m -ᵢ #8) *ᵢ rat 15 100)
def sT (R C : Iv) : Iv :=
  let m := mm R
  let a := (m -ᵢ #3) /ᵢ #6
  let P := (pT R).ps #1
  let N := (pT R).ng #1
  k0 *ᵢ ((a +ᵢ bT m) *ᵢ sqrt C *ᵢ P 2 +ᵢ a *ᵢ C *ᵢ (P 2 +ᵢ P 3) /ᵢ #2 +ᵢ (m /ᵢ #6) ^ᵢ 2 *ᵢ C *ᵢ P 3 /ᵢ #2 +ᵢ rat 375 10000 *ᵢ sqrt C *ᵢ P 3 +ᵢ
    rat 56 100 *ᵢ (m /ᵢ #24) ^ᵢ 2 *ᵢ C *ᵢ P 4 +ᵢ
    (rat 225 1000 *ᵢ rat 1002 1000 *ᵢ sqrt C *ᵢ N 2 +ᵢ rat 2 1000 *ᵢ a *ᵢ N 1 +ᵢ a /ᵢ #4 *ᵢ N 2)) +ᵢ (pT R).st C a #0

/-! ## The scalar remainders -/
def gT (R C : Iv) : Iv :=
  Ko *ᵢ k0 *ᵢ ud R *ᵢ rat 225 100 /ᵢ (#3 *ᵢ (#1 -ᵢ pp R)) *ᵢ
    ((Iv.max (mm R ^ᵢ 2 /ᵢ #720) (rat 375 10000) *ᵢ sqrt C +ᵢ mm R ^ᵢ 2 *ᵢ C /ᵢ #1152 *ᵢ #3 /ᵢ (rat 7 10 ^ᵢ 2 *ᵢ sqrt (rat 7 10))) /ᵢ k0 +ᵢ
      rat 3 100 *ᵢ mm R ^ᵢ 2 *ᵢ C +ᵢ rat 1 10000)
def ftl (C : Iv) : Iv := rat 144 1000 *ᵢ C +ᵢ rat 2 100000
def f0 (R C : Iv) : Iv := Ko *ᵢ k0 *ᵢ ud R *ᵢ ((rat 35 1000 *ᵢ sqrt C +ᵢ #3 *ᵢ C /ᵢ #288) /ᵢ k0 +ᵢ ftl C)
def fD (R C : Iv) : Iv := f0 R C *ᵢ (#3 *ᵢ (pp R /ᵢ (#1 -ᵢ pp R)))
def fA (R C : Iv) : Iv := f0 R C *ᵢ (rat 225 100 *ᵢ ((R +ᵢ #1) /ᵢ (#2 *ᵢ (#1 -ᵢ pp R) *ᵢ (#1 -ᵢ R ^ᵢ 2))))

/-! ## Collisions -/
def l3one (R Z h : Iv) : Iv := Ko *ᵢ ud R *ᵢ h /ᵢ (#2 *ᵢ (#1 -ᵢ pp R) *ᵢ (#1 -ᵢ Z)) *ᵢ (#1 +ᵢ #3 *ᵢ (pp R /ᵢ (#1 -ᵢ pp R) +ᵢ Z /ᵢ (#1 -ᵢ Z))) /ᵢ #3
def l4one (R Z h : Iv) : Iv :=
  let v := Z /ᵢ (#1 -ᵢ Z)
  let w := pp R /ᵢ (#1 -ᵢ pp R)
  Ko *ᵢ ud R *ᵢ h /ᵢ (#2 *ᵢ (#1 -ᵢ pp R) *ᵢ (#1 -ᵢ Z)) *ᵢ #3 *ᵢ (#3 *ᵢ (v +ᵢ w) +ᵢ #5 *ᵢ (v ^ᵢ 2 +ᵢ v *ᵢ w +ᵢ w ^ᵢ 2)) /ᵢ #8
def l3 (R : Iv) : Iv := l3one R (R ^ᵢ 2) ((#1 +ᵢ R) /ᵢ #2) +ᵢ l3one R (#1 /ᵢ #4) (#1 /ᵢ #4)
def l4 (R : Iv) : Iv := l4one R (R ^ᵢ 2) ((#1 +ᵢ R) /ᵢ #2) +ᵢ l4one R (#1 /ᵢ #4) (#1 /ᵢ #4)
def aj (l : ℕ) : Iv := Ko *ᵢ #((2 * l - 1)‼) ^ᵢ 2 /ᵢ #((2 * l + 1)!)
def mj (C : Iv) (l : ℕ) : Iv := #(2 * l + 1) *ᵢ #(2 * l) *ᵢ (#(2 * l) -ᵢ #1) *ᵢ (sqrt C /ᵢ #3 +ᵢ C *ᵢ (#(2 * l) -ᵢ #2) /ᵢ #8)
def lH (R C : Iv) : Iv :=
  Ko *ᵢ be R /ᵢ sqrt (#3 /ᵢ #4) *ᵢ (sqrt C *ᵢ (#1 /ᵢ #3) *ᵢ #2 /ᵢ #3 +ᵢ C *ᵢ #3 *ᵢ (#1 /ᵢ #3) ^ᵢ 2 *ᵢ (#3 +ᵢ #5 /ᵢ #3) /ᵢ #8) -ᵢ
    sum (fun l => aj l *ᵢ Iv.min (be R *ᵢ (#1 /ᵢ #4) ^ᵢ l) (pp R ^ᵢ l) *ᵢ mj C l) 3

/-! ## What is left -/
def hh (R : Iv) : Iv := #2 *ᵢ pp R /ᵢ R
def rh (R : Iv) : Iv := hh R ^ᵢ 2 /ᵢ (#4 *ᵢ dd R *ᵢ be R)
def hden (R : Iv) : Iv := (#20 /ᵢ #3 +ᵢ #4 *ᵢ Dl R +ᵢ #4 *ᵢ Dl R ^ᵢ 2 +ᵢ #4 /ᵢ #3 *ᵢ Dl R ^ᵢ 3) /ᵢ ((#1 +ᵢ Dl R) ^ᵢ 4 *ᵢ (#1 +ᵢ rh R))
def nY (R C : Iv) : Iv := nO (pA R) C (Iv.max #1 (#2 *ᵢ pp R /ᵢ R ^ᵢ 2)) *ᵢ Iv.min #1 (#2 *ᵢ pp R /ᵢ R ^ᵢ 2)
def base (R C : Iv) : Iv := Ko *ᵢ ud R *ᵢ (mm R /ᵢ #24) -ᵢ nX R C ^ᵢ 2 *ᵢ Dl R /ᵢ (#4 *ᵢ be R) -ᵢ sT R C -ᵢ gT R C
def prL (R C c : Iv) : Iv :=
  c *ᵢ nO1 (pA R) C (#1 /ᵢ R) *ᵢ sqrt C +ᵢ nO (pA R) C (#1 /ᵢ R) ^ᵢ 2 *ᵢ Dl R /ᵢ (#4 *ᵢ dd R) +ᵢ
    (nS (pT R) (mm R) C #2 +ᵢ nY R C /ᵢ (#2 *ᵢ dd R)) ^ᵢ 2 /ᵢ (#4 *ᵢ be R *ᵢ hden R)
def gapL (R C c : Iv) : Iv := base R C -ᵢ prL R C c -ᵢ sA R C -ᵢ fA R C -ᵢ (sqrt C *ᵢ Iv.max #0 (l3 R -ᵢ sA' R C) +ᵢ C *ᵢ l4 R)
def eH (R C : Iv) : Iv := nO (oneM (dd R)) C (#1 /ᵢ (#2 *ᵢ pp R))
def wH (R C : Iv) : Iv := #2 *ᵢ pp R /ᵢ R ^ᵢ 2 *ᵢ nL R C
def qH (R C : Iv) : Iv := nS (pT R) (mm R) C #2 *ᵢ Dl R
def prH (R C c : Iv) : Iv :=
  c *ᵢ nO1 (oneM (dd R)) C (#1 /ᵢ (#2 *ᵢ pp R)) *ᵢ sqrt C +ᵢ eH R C *ᵢ wH R C +ᵢ (wH R C +ᵢ qH R C) ^ᵢ 2 /ᵢ (#4 *ᵢ be R) +ᵢ
    hh R ^ᵢ 2 *ᵢ (eH R C +ᵢ (wH R C +ᵢ qH R C) /ᵢ (#2 *ᵢ be R)) ^ᵢ 2 /ᵢ (#4 *ᵢ dd R -ᵢ hh R ^ᵢ 2 /ᵢ be R) +ᵢ k0 *ᵢ ud R *ᵢ c
def gapH (R C c : Iv) : Iv := base R C -ᵢ (prH R C c +ᵢ sD R C +ᵢ fD R C +ᵢ lH R C) /ᵢ Dl R

/-! ## The test of a cell `[l, u]/2000`, cap `C/10^5`, slope `c/10^6` -/
def cell (l u : ℕ) : Iv := ⟨.ofNat (Nat.div (Nat.mul l N) 2000), .ofNat (Nat.succ (Nat.div (Nat.mul u N) 2000)), true⟩
/-- More than `1/1000`. -/
def good (I : Iv) : Bool := and I.ok (nn (Int.sub (Int.mul I.lo (.ofNat 1000)) (.ofNat (Nat.succ N))))
def chk (up : Bool) (C c l u : ℕ) : Bool :=
  good (cond up (gapH (cell l u) (rat C 100000) (rat c 1000000)) (gapL (cell l u) (rat C 100000) (rat c 1000000)))
end
end Every.Band.Dual.Cert.F
