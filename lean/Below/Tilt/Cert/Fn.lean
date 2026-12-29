import Below.Tilt.Avg
import Band.Dual.Cert.SoundA

/-! # `gap` of Avg.lean on intervals: the row of `s` once, then the cells of `z` -/
namespace Every.Tilt.Cert
open Real Every.Band.Dual.Cert
open Every.Band.Dual.Cert.Iv (nat rat)

/-- The numbers that depend on `s` only (and on the mean `be` of the affine factor). -/
structure Row (α : Type) where
  s : α
  c : α
  s2 : α
  s3 : α
  L : α
  v : α
  t0 : α
  bl : α
  bu : α
  Xl : α
  Xu : α
  lw : α
  be : α
  ts : α
  R : α
  tau : α
  Q : α
  S : α
  k6 : α
  c9 : α
  pen : α

section
local infixl:65 " +ᵢ " => Iv.add
local infixl:65 " -ᵢ " => Iv.sub
local infixl:70 " *ᵢ " => Iv.mul
local infixl:70 " /ᵢ " => Iv.div
local infixr:75 " ^ᵢ " => Iv.pow
local notation:max "#" n:max => Iv.nat n

def cel (D i j : ℕ) : Iv := ⟨.ofNat (Nat.div (Nat.mul i N) D), .ofNat (Nat.succ (Nat.div (Nat.mul j N) D)), true⟩
/-- The slope `r`: 0 below .002, 1 up to .28, 2 above. -/
def rateI (k : ℕ) (s : Iv) : Iv := Nat.rec (rat 57 1000) (fun k _ => Nat.rec (rat 74 1000 -ᵢ rat 14 100 *ᵢ Iv.max #0 (s -ᵢ rat 13 100)) (fun _ _ => rat 274 100000 /ᵢ s ^ᵢ 2) k) k
def cI (k : ℕ) : Iv := Nat.rec #0 (fun k _ => Nat.rec (rat 9 200) (fun _ _ => #0) k) k
def tsI (k : ℕ) (s : Iv) : Iv := Nat.rec #0 (fun k _ => Nat.rec
  (#4 *ᵢ Iv.sqrt (rat 9 200) *ᵢ (rat 7358 10000 +ᵢ rat 16241 10000 *ᵢ rat 9 200 +ᵢ rat 13443 10000 *ᵢ rat 9 200 ^ᵢ 2) *ᵢ
    Iv.exp ((s /ᵢ #2 -ᵢ #1) /ᵢ (#2 *ᵢ rat 9 200) +ᵢ s ^ᵢ 2 /ᵢ (#24 *ᵢ rat 9 200 ^ᵢ 2)) /ᵢ s) (fun _ _ => #0) k) k
def rowI (s c r t : Iv) : Row Iv :=
  let L := #1 +ᵢ s /ᵢ #2
  let v := Iv.sqrt L
  let bu := #1 -ᵢ #3 *ᵢ c *ᵢ (#1 +ᵢ #2 *ᵢ s)
  let bl := bu -ᵢ #3 *ᵢ c *ᵢ s /ᵢ #8
  let Xl := #1 +ᵢ #4 *ᵢ s /ᵢ #5
  let R := rat 26 100 -ᵢ rat 15 100 *ᵢ s
  let Q := rat 2 3 +ᵢ r *ᵢ s ^ᵢ 2
  { s := s, c := c, s2 := s ^ᵢ 2, s3 := s ^ᵢ 3, L := L, v := v, t0 := v /ᵢ (#2 *ᵢ (#1 +ᵢ v)), bl := bl, bu := bu, Xl := Xl, Xu := #1 +ᵢ s
    lw := Xl *ᵢ bl ^ᵢ 2 -ᵢ #4 *ᵢ c *ᵢ bu *ᵢ s ^ᵢ 2, be := ⟨bl.lo, bu.hi, and bl.ok bu.ok⟩, ts := t, R := R, tau := Iv.sqrt (r /ᵢ (#2 *ᵢ R)), Q := Q
    S := F.k0 *ᵢ (L *ᵢ (#1 -ᵢ #2 *ᵢ c *ᵢ v)), k6 := s *ᵢ (#1 +ᵢ #6 *ᵢ c *ᵢ L) /ᵢ (#24 *ᵢ (L *ᵢ v))
    c9 := #9 *ᵢ c ^ᵢ 2 *ᵢ (s ^ᵢ 2 *ᵢ (#1 +ᵢ s)), pen := #3 *ᵢ r *ᵢ s /ᵢ (#2 *ᵢ Q) }

def fI (p : Row Iv) (z : Iv) : Iv :=
  let a := z /ᵢ #2
  let g := #1 +ᵢ a
  let m := p.L +ᵢ p.s *ᵢ (g /ᵢ #2)
  F.k0 *ᵢ (p.L +ᵢ p.c *ᵢ (#3 *ᵢ p.L *ᵢ (p.s *ᵢ (g /ᵢ #2)) -ᵢ p.s2 *ᵢ (g *ᵢ (#1 -ᵢ #3 *ᵢ a) +ᵢ #2 *ᵢ g ^ᵢ 3 -ᵢ rat 28 100 *ᵢ g ^ᵢ 4) -ᵢ #2 *ᵢ m *ᵢ Iv.sqrt m))
def uI (p : Row Iv) (z : Iv) : Iv :=
  let a := z /ᵢ #2
  let g := #1 +ᵢ a
  let q := #1 +ᵢ a ^ᵢ 2
  let w := g ^ᵢ 2 /ᵢ q
  let H := #4 -ᵢ #3 *ᵢ (g *ᵢ (#1 +ᵢ #3 *ᵢ a) /ᵢ q)
  let D := ((#3 -ᵢ a) *ᵢ g /ᵢ q) ^ᵢ 2
  let X := #1 +ᵢ p.s /ᵢ q
  let b := #1 -ᵢ #3 *ᵢ p.c *ᵢ (#1 +ᵢ p.s *ᵢ (#2 +ᵢ a) /ᵢ q)
  Iv.exp (rat 1 4) *ᵢ (p.Xu *ᵢ b ^ᵢ 2 -ᵢ p.s *ᵢ a ^ᵢ 2 /ᵢ q *ᵢ p.bl ^ᵢ 2 -ᵢ #2 *ᵢ p.c *ᵢ p.s2 *ᵢ (w *ᵢ H *ᵢ p.be) +ᵢ p.c9 *ᵢ D +ᵢ
    p.c ^ᵢ 2 *ᵢ p.s3 *ᵢ (w *ᵢ z *ᵢ (H *ᵢ H -ᵢ #9 *ᵢ D)) +ᵢ
    #24 *ᵢ p.c ^ᵢ 2 *ᵢ (X ^ᵢ 3 -ᵢ #3 *ᵢ p.s2 *ᵢ p.Xl *ᵢ w ^ᵢ 2 +ᵢ #2 *ᵢ p.s3 *ᵢ z *ᵢ w ^ᵢ 3) -ᵢ p.lw *ᵢ z ^ᵢ 2 /ᵢ #41)
def dI (p : Row Iv) (z : Iv) : Iv :=
  let a := z /ᵢ #2
  let g := #1 +ᵢ a
  let m := p.L +ᵢ p.s *ᵢ (g /ᵢ #2)
  let y := Iv.sqrt m
  p.t0 +ᵢ p.c *ᵢ p.s *ᵢ (g /ᵢ #2 *ᵢ (#3 *ᵢ p.t0 -ᵢ g /ᵢ #2 *ᵢ ((#2 *ᵢ y +ᵢ p.v) /ᵢ (y +ᵢ p.v) ^ᵢ 2)) -ᵢ
    (g *ᵢ (#1 -ᵢ #3 *ᵢ a) +ᵢ #2 *ᵢ g ^ᵢ 3 -ᵢ rat 28 100 *ᵢ g ^ᵢ 4)) -ᵢ p.k6 *ᵢ Iv.max #0 (g *ᵢ (#3 *ᵢ a -ᵢ #1))
def gI (p : Row Iv) (z : Iv) : Iv :=
  F.k0 *ᵢ dI p z -ᵢ p.ts -ᵢ fI p z *ᵢ p.pen -ᵢ p.tau *ᵢ (uI p z +ᵢ p.R -ᵢ (#2 *ᵢ fI p z *ᵢ p.S -ᵢ p.S ^ᵢ 2) /ᵢ p.Q)

/-- Positive. -/
def pos (I : Iv) : Bool := and I.ok (nn (Int.sub I.lo (.ofNat 1)))
def chk (p : Row Iv) (z : Iv) : Bool := and (pos (fI p z)) (pos (gI p z))
/-- The cells of `z` between the points of a list, in `1/10000`. -/
def runz (p : Row Iv) : ℕ → List ℕ → Bool
  | _, [] => true
  | h, k :: t => and (chk p (cel 10000 h k)) (runz p k t)
def rowOf (k i j : ℕ) : Row Iv := (fun s => rowI s (cI k) (rateI k s) (tsI k s)) (cel 100000 i j)
/-- The conditions on `s` alone. -/
def pre (p : Row Iv) : Bool := and (and p.bl.ok (nn p.bl.lo)) (and (and p.lw.ok (nn p.lw.lo)) (and p.S.ok (nn p.S.lo)))
def row (k i j : ℕ) (l : List ℕ) : Bool := (fun p => and (pre p) (runz p 0 l)) (rowOf k i j)
/-- The rows from `i`: each with its right end and the cells of `z`. -/
def runs (k : ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | i, (j, l) :: t => and (row k i j l) (runs k j t)
end
end Every.Tilt.Cert
