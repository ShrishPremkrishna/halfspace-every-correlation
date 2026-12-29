import Band.Fifteen.Const
import Band.Fifteen.Mono

/-!
# One leaf of the table for the step with the inverse bound

On an interval of `r` every quantity of the step with the inverse bound is enclosed. `leaf … = true` says that the step gives `B ≤ d` on the whole interval.
-/
namespace Every.Band.Fix
open Real Finset Noise Every.Erasure

/-! ## The endpoints -/

/-- `G(r)/r`, `Γ` and `√(1-r^2)` at a point. -/
structure Pt where
  E : Iv
  G : Iv
  s : Iv

def xI (n : ℕ) : Iv := rat n NN
def uI (n : ℕ) : Iv := Iv.sub one (Iv.mul (xI n) (xI n))
def wI (n : ℕ) : Iv := Iv.scale 1 2 (Iv.sub one (xI n))
def pt (n Y : ℕ) : Pt := ⟨Iv.div (Iv.mul K2 (asinI Y)) (xI n), Iv.div (Iv.sub one (Iv.mul K2 (asinI Y))) (Iv.scale 2 1 (root 330000000000 (wI n))),
  root 600000000000 (uI n)⟩
def ptOk (n Y : ℕ) : Bool := Nat.ble 1 n && Nat.ble n 127999 && asinOk n Y && rootOk (wI n) (root 330000000000 (wI n)) && rootOk (uI n) (pt n Y).s &&
  Nat.ble 1 (xI n).lo && Nat.ble 1 (Iv.scale 2 1 (root 330000000000 (wI n))).lo

structure PtMem (x : ℝ) (p : Pt) : Prop where
  E : Mem (EE x) p.E
  G : Mem (Gam x) p.G
  s : Mem √(1 - x ^ 2) p.s

theorem pt_mem {n Y : ℕ} (h : ptOk n Y = true) : PtMem ((n : ℝ) / 128000) (pt n Y) := by
  simp only [ptOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  set x := (n : ℝ) / 128000 with hx
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have n2 : (n : ℝ) ≤ 127999 := by exact_mod_cast h2
  have x0 : 0 < x := by positivity
  have x1 : x < 1 := by rw [hx, div_lt_one (by norm_num)]; linarith
  have mx : Mem x (xI n) := by
    have := rat_mem n (show 0 < NN by decide)
    rwa [show ((NN : ℕ) : ℝ) = 128000 by norm_num [NN]] at this
  have ma := asin_mem h3
  have mk := mul_mem K2_mem ma
  refine ⟨?_, ?_, ?_⟩
  · have := div_mem mk mx h6
    rwa [show 2 / π * arcsin (n / 128000) / x = EE x by rw [EE, G]] at this
  · have m1 : Mem ((1 - x) / 2) (wI n) := by
      have := scale_mem 1 two_pos (sub_mem one_mem mx (by linarith))
      rwa [show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (1 - x) = (1 - x) / 2 by push_cast; ring] at this
    have m2 := scale_mem 2 one_pos (root_mem m1 h4)
    have a1 := arcsin_le_pi_div_two x
    have m3 := sub_mem one_mem mk (by
      have := pi_pos
      have e : 2 / π * (π / 2) = 1 := by field_simp
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 / π by positivity)
      rw [e] at this; linarith)
    have := div_mem m3 m2 h7
    rwa [show (1 - 2 / π * arcsin (n / 128000)) / (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * √((1 - x) / 2)) = Gam x by rw [Gam_eq (by linarith) x1]; push_cast; rw [div_one]] at this
  · have m1 := sub_mem one_mem (mul_mem mx mx) (by nlinarith)
    rw [← sq] at m1
    exact root_mem m1 h5

/-! ## The quantities of `Fifteen` -/

def tI (r : Iv) : Iv := Iv.sub one r
def r2 (r : Iv) : Iv := Iv.mul r r
/-- `Δ = 2r-1` -/
def dI (r : Iv) : Iv := Iv.sub (Iv.scale 2 1 r) one
def gI (r : Iv) : Iv := Iv.add (rat 9 40) (Iv.scale 1 20 r)
def aI (r : Iv) : Iv := Iv.div (Iv.sub (Iv.add (r2 r) (r2 (tI r))) (Iv.scale 11 20 (Iv.mul (tI r) (r2 (tI r))))) (r2 (r2 r))
def bI (r : Iv) : Iv := Iv.div (Iv.mul (gI r) (tI r)) (r2 r)
/-- `4 κ (5 + 1/5) exp(-25/2)` -/
def C5 : Iv := ⟨0, 61849000⟩
/-- `S + b K/6 + 4bκ(5+1/5)e^(-25/2)`, only the upper end. -/
def upI (r E Γ : Iv) : Iv := Iv.add (Iv.div (Iv.sub (Iv.add (Iv.scale 1 2 E) (rat 1 3)) Γ) (dI r)) (Iv.mul (bI r) (Iv.add (Iv.scale 1 6 K2) C5))
/-- `.55 (2/3-K)/(4g) + a (E-K)/2` -/
def dnI (r E : Iv) : Iv := Iv.add (Iv.div (Iv.scale 11 80 (Iv.sub (rat 2 3) K2)) (gI r)) (Iv.scale 1 2 (Iv.mul (aI r) (Iv.sub E K2)))
def lI (r s : Iv) : Iv := Iv.scale 1 2 (Iv.mul s (Iv.add (aI r) (bI r)))
/-- The fee of the cubic correction, `e` bounds `e_3`. -/
def feeI (r s e : Iv) : Iv := Iv.div (Iv.mul (bI r) (Iv.mul e e)) (Iv.sub one (Iv.div (bI r) (Iv.mul (lI r s) (r2 r))))
/-- `ℓ W/r` for `W = R + 2κσΞ`. -/
def chI (r s R X : Iv) : Iv := Iv.mul (Iv.add (aI r) (bI r)) (Iv.add (Iv.scale 1 2 (Iv.div (Iv.mul s R) r)) (Iv.mul K1 X))
/-! The price. -/
def zI (r : Iv) : Iv := Iv.div (Iv.scale 11 40 K1) (gI r)
def FI (r M : Iv) : Iv := Iv.mul (Iv.sub one M) (Iv.add one (Iv.mul (Iv.div r (tI r)) M))
def vI (r M : Iv) : Iv := Iv.div r (Iv.mul (Iv.scale 4 1 (gI r)) (Iv.mul (dI r) (FI r M)))
def ppI (r : Iv) : Iv := Iv.sub (Iv.scale 1 2 (tI r)) (rat 1 6)
def UI (r : Iv) : Iv := Iv.mul K1 (Iv.sub one (Iv.div (rat 1 2) (Iv.sub one (Iv.scale 15 1 (r2 (ppI r))))))
def wwI (r C : Iv) : Iv := Iv.add C (Iv.div (tI r) r)
/-- `u_0` -/
def u0I (r M : Iv) : Iv := Iv.sub (Iv.div (Iv.scale 1 24 (Iv.mul K1 (Iv.sub one (Iv.scale 3 2 (tI r))))) (Iv.scale 1 2 (tI r)))
  (Iv.div (Iv.scale 21 10000 (Iv.mul K1 M)) (r2 (Iv.scale 1 2 (tI r))))
def d0 (r M C : Iv) : ℕ := Nat.sub (UI r).lo (Iv.mul (wwI r C) (u0I r M)).hi
def s1 (r M C : Iv) : ℕ := Nat.min (d0 r M C) (Nat.div (Nat.mul (zI r).lo (Nat.mul D D)) (Nat.mul 2 (Nat.mul (vI r M).lo (wwI r C).hi)))
/-- A lower bound of the price in units `1/D`. -/
def prI (r M C : Iv) : ℕ := Nat.add (Nat.div (Nat.mul (zI r).lo (u0I r M).lo) D)
  (Nat.div (Nat.mul (vI r M).lo (Nat.mul (s1 r M C) (Nat.sub (Nat.mul 2 (d0 r M C)) (s1 r M C)))) (Nat.mul D D))

/-- The test. `C, M` the source cap and its root, `d` the next cap, `R, X` the two constants of the cell, `e` the bound of `e_3`. -/
def test (r E Γ s C M R X e d : Iv) : Bool :=
  Nat.ble 1 (r2 (r2 r)).lo && Nat.ble 1 (r2 r).lo && Nat.ble 1 (dI r).lo && Nat.ble 1 (gI r).lo && Nat.ble 1 (tI r).lo &&
  Nat.ble 1 (Iv.mul (lI r s) (r2 r)).lo && Nat.ble 1 (Iv.sub one (Iv.div (bI r) (Iv.mul (lI r s) (r2 r)))).lo && Nat.ble 1 r.lo &&
  Nat.ble 1 (Iv.mul (Iv.scale 4 1 (gI r)) (Iv.mul (dI r) (FI r M))).lo && Nat.ble 1 (Iv.sub one (Iv.scale 15 1 (r2 (ppI r)))).lo &&
  Nat.ble 1 (r2 (Iv.scale 1 2 (tI r))).lo && Nat.ble 1 (Iv.scale 1 2 (tI r)).lo && Nat.ble 1 (aI r).lo &&
  Nat.ble (Iv.scale 1 2 (tI r)).hi 333333333333 &&
  Nat.ble (Iv.mul (Iv.scale 2 1 r) M).hi (dI r).lo &&
  Nat.ble (Nat.succ (bI r).hi) (Iv.mul (lI r s) (r2 r)).lo &&
  Nat.ble (Nat.succ (Iv.add (Iv.div (Iv.mul s (Iv.add (aI r) (bI r))) r) (Iv.scale 125 3 (Iv.mul K1 (bI r)))).hi) (Iv.scale 5 1 (Iv.mul K1 (Iv.add (aI r) (bI r)))).lo &&
  Nat.ble (Nat.succ (Iv.add (feeI r s e) (chI r s R X)).hi) (prI r M C) &&
  Nat.ble (Iv.add (upI r E Γ) (Iv.mul d (Iv.add (feeI r s e) (chI r s R X)))).hi (Nat.add (dnI r E).lo (Nat.div (Nat.mul d.lo (prI r M C)) D))

end Every.Band.Fix
