import Band.Fifteen.Leaf
import Band.Cells

/-!
# A cell of the table: the constants that belong to the whole cell, and the chain of its leaves

A row is a cell, the step (`false`: from `C0` to `C1`, `true`: from `C1` to `C2`) and the points of the subdivision with hints for their arcsines.
-/
namespace Every.Band.Fix
open Real

def cC (z : Cell) (i : Bool) : ℕ := cond i z.c1 z.c0
def cN (z : Cell) (i : Bool) : ℕ := cond i z.c2 z.c1
def cR (z : Cell) (i : Bool) : ℕ := cond i z.R1 z.R0
def cX (z : Cell) (i : Bool) : ℕ := cond i z.X1 z.X0

/-- `r` on the cell. -/
def rI (z : Cell) : Iv := ⟨(rat z.l 1000).lo, (rat z.u 1000).hi⟩
def CI (z : Cell) (i : Bool) : Iv := rat (cC z i) (10 ^ 5)
/-- `h^2 = √C` and `h`. -/
def MI (C : Iv) : Iv := root (10 ^ 11) C
def hI (C : Iv) : Iv := root (3 * 10 ^ 11) (MI C)
def srI (r : Iv) : Iv := Iv.sub one (r2 r)
def sgI (r : Iv) : Iv := Iv.div r (root 600000000000 (srI r))
/-- `1 - 2 r^2 h^2` -/
def mI (r C : Iv) : Iv := Iv.sub one (Iv.scale 2 1 (Iv.mul (r2 r) (MI C)))
/-- `(π/2)^2` -/
def pqI : Iv := Iv.scale 1 4 (Iv.mul piI piI)
def xeI (r C : Iv) : Iv := Iv.div (Iv.scale 1 2 pqI) (Iv.mul (MI C) (r2 (sgI r)))
def e3a (r C : Iv) : Iv := Iv.mul (Iv.div K1 R6) (Iv.add (Iv.div (Iv.sub (Iv.div one (Iv.mul (mI r C) (root (8 * 10 ^ 11) (mI r C)))) one) (hI C))
  (Iv.scale 51 20 (Iv.mul (hI C) (r2 (r2 r)))))
def e3b (r C : Iv) : Iv := Iv.div (Iv.mul (Iv.mul K2 (r2 (sgI r))) (expN (xeI r C))) (Iv.mul (Iv.mul r (r2 r)) pqI)
def e3I (r C : Iv) : Iv := Iv.add (Iv.add (e3a r C) (e3b r C)) (rat 1 500)
/-- `π/(2hr)` -/
def LI (r C : Iv) : Iv := Iv.div (Iv.scale 1 2 piI) (Iv.mul (hI C) r)
def cutI (r C : Iv) : Iv := Iv.div (Iv.mul (Iv.mul K2 (Iv.add (LI r C) (Iv.div one (LI r C)))) (expN (Iv.scale 1 2 (r2 (LI r C))))) (Iv.mul R6 (MI C))
def expOk (I : Iv) : Bool := Nat.blt 0 (expGo (Nat.min I.lo (Nat.mul 20 D)) 45 0 D 0)

/-- The checks on a whole cell. -/
def parOk (r C : Iv) : Bool :=
  rootOk C (MI C) && rootOk (MI C) (hI C) && rootOk (srI r) (root 600000000000 (srI r)) && rootOk (mI r C) (root (8 * 10 ^ 11) (mI r C)) &&
  Nat.ble 1 (root 600000000000 (srI r)).lo && Nat.ble 1 (mI r C).lo && Nat.ble 1 (Iv.mul (mI r C) (root (8 * 10 ^ 11) (mI r C))).lo &&
  Nat.ble 1 (hI C).lo && Nat.ble (hI C).hi 415999999999 && Nat.ble 1 (Iv.mul (MI C) (r2 (sgI r))).lo && Nat.ble 1 (Iv.mul (Iv.mul r (r2 r)) pqI).lo &&
  Nat.ble 1 (Iv.mul (hI C) r).lo && Nat.ble 1 (LI r C).lo && Nat.ble 1 (Iv.mul R6 (MI C)).lo && expOk (xeI r C) && expOk (Iv.scale 1 2 (r2 (LI r C))) &&
  Nat.ble (cutI r C).hi 2000000000

/-- The chain of the leaves from the point `n` on; it has to end at `b`. -/
def chain (C M R X e d : Iv) (b : ℕ) : ℕ → Pt → List (ℕ × ℕ) → Bool
  | n, _, [] => Nat.beq n b
  | n, p, (m, Y) :: l => ptOk m Y && Nat.ble n m &&
    test ⟨(xI n).lo, (xI m).hi⟩ ⟨p.E.lo, (pt m Y).E.hi⟩ ⟨(pt m Y).G.lo, p.G.hi⟩ ⟨(pt m Y).s.lo, p.s.hi⟩ C M R X e d && chain C M R X e d b m (pt m Y) l

/-- One row: the cell `z`, the step `i`, the hint `Y` for the left end, the leaves. -/
def rowOk (z : Cell) (i : Bool) (Y : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  parOk (rI z) (CI z i) && ptOk (Nat.mul 128 z.l) Y &&
    chain (CI z i) (MI (CI z i)) (rat (cR z i) (10 ^ 7)) (rat (cX z i) (10 ^ 7)) (e3I (rI z) (CI z i)) (rat (cN z i) (10 ^ 5)) (Nat.mul 128 z.u) (Nat.mul 128 z.l) (pt (Nat.mul 128 z.l) Y) l

/-- Several cells; for each the hint and the leaves of both steps. -/
def all2 : List Cell → List ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | z :: zs, (a, b) :: t => rowOk z false a.1 a.2 && rowOk z true b.1 b.2 && all2 zs t

theorem all2_row {zs : List Cell} {t : List ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ)))} (h : all2 zs t = true) :
    ∀ z ∈ zs, ∀ i, ∃ Y l, rowOk z i Y l = true := by
  induction zs generalizing t with
  | nil => simp
  | cons z zs ih =>
    match t, h with
    | (a, b) :: t, h =>
      simp only [all2, Bool.and_eq_true] at h
      intro w hw i
      rcases List.mem_cons.1 hw with rfl | hw
      · cases i
        · exact ⟨_, _, h.1.1⟩
        · exact ⟨_, _, h.1.2⟩
      · exact ih h.2 w hw i

end Every.Band.Fix
