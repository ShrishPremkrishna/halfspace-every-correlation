import Mathlib

/-! # The rational checks for the positive factor with `a ≥ 0`: three upper ends of `r`, 64 (16) cells in `a`, 32 in `T` -/
namespace Band.PosTab

def EE {K : Type*} [Field K] (W a : K) : K := (W-a)^2/(6*(1-W))
def PP {K : Type*} [Field K] (W a A : K) : K := A^2/3+EE W a
/-- The bound of `Ww` at the lower end `a`. -/
def WW {K : Type*} [Field K] (W a : K) : K := 2*EE W a/15*((W-(7-6*W)*a)/(1-W))
def up {K : Type*} [Field K] (W d a A V : K) : K :=
  2*d*(d+8*a^3/45)-(A*(d+V)+PP W a A*A^2/2+1/4000)^2
def rhs {K : Type*} [Field K] (W d a A t u : K) : K :=
  1-PP W a A*u^2+d*t^3*(1+t^2/2+t^4/8+t^6/48)
def low {K : Type*} [Field K] (R d a A t u : K) : K :=
  (1-A*u/64)^64*rhs (R^2) d a A t u-(-1+(R+A)/2*u-((R+A)/2*u)^2/9+2*((R+A)/2*u)^3/405)
def far {K : Type*} [Field K] (R d a A : K) : K :=
  d-((R+A)/2*((1+(9/2-3*A)/64)^64)⁻¹/9+PP (R^2) a A*((1+(9/2)/64)^64)⁻¹/3)

def okUp (R d : ℚ) : Bool := (List.range 64).all fun i =>
  decide (0 ≤ up (R^2) d (R^2*(i/64)) (R^2*((i+1)/64)) 0) &&
  decide (0 ≤ up (R^2) d (R^2*(i/64)) (R^2*((i+1)/64)) (max (WW (R^2) (R^2*(i/64))) 0))
def okFar (R d : ℚ) : Bool := (List.range 16).all fun i => decide (0 ≤ far R d (R^2*(i/16)) (R^2*((i+1)/16)))
def okLow (R d : ℚ) : Bool := (List.range 16).all fun i => (List.range 32).all fun k =>
  decide (0 ≤ low R d (R^2*(i/16)) (R^2*((i+1)/16)) (1+2*(k/32)) (1+2*((k+1)/32))) &&
  decide (0 ≤ rhs (R^2) d (R^2*(i/16)) (R^2*((i+1)/16)) (1+2*(k/32)) (1+2*((k+1)/32)))

def rows : List (ℚ × ℚ) := [(71/100,1/100),(4/5,1/50),(9/10,1/20)]
set_option maxRecDepth 20000 in
theorem okUp_all : rows.all (fun z => okUp z.1 z.2) = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem okFar_all : rows.all (fun z => okFar z.1 z.2) = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem okLow_all : rows.all (fun z => okLow z.1 z.2) = true := by decide +kernel
end Band.PosTab
