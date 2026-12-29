import Band.Polar.Factor

/-! # The positive factor in the variables `a = (r²-rq)/(1-rq)`, `T = (1-rq) u`: definitions and Taylor bounds -/
noncomputable section
namespace Band
open Real

/-- The factor in the variables `a`, `T`. -/
def gg (r a T : ℝ) := (1+r)/(2*r)*cos √(2*(r*(r+a)/(1+r))*T)-(1-r)/(2*r)*cos √(2*(r*(r-a)/(1-r))*T)
def Ee (r a : ℝ) := (r^2-a)^2/(6*(1-r^2))
def pp (r a : ℝ) := a^2/3+Ee r a
def Ww (r a : ℝ) := 2*Ee r a/15*((r^2-(7-6*r^2)*a)/(1-r^2))
def vv (r a : ℝ) := 8*(max (-a) 0)^3/45+max (Ww r a) 0

lemma fr_eq {r q u : ℝ} (h0 : 0 < r) (h1 : r < 1) (hz : 0 < 1-r*q) :
    fr r q u = gg r ((r^2-r*q)/(1-r*q)) ((1-r*q)*u) := by
  have h2 : 0 < 1-r := by linarith
  have e1 : 2*(r*(r+(r^2-r*q)/(1-r*q))/(1+r))*((1-r*q)*u) = 2*r^2*u*(1-q) := by field_simp; ring
  have e2 : 2*(r*(r-(r^2-r*q)/(1-r*q))/(1-r))*((1-r*q)*u) = 2*r^2*u*(1+q) := by field_simp; ring
  unfold fr gg; rw [e1,e2]

section
variable {r a T : ℝ}

lemma Ee_nonneg (h0 : 0 < r) (h1 : r < 1) : 0 ≤ Ee r a := by
  have : 0 < 1-r^2 := by nlinarith
  unfold Ee; positivity

/-- Upper Taylor polynomial. -/
lemma gg_up (h0 : 0 < r) (h1 : r ≤ 0.9) (a0 : -r ≤ a) (a1 : a ≤ r^2) (hT : 0 ≤ T) :
    gg r a T ≤ 1-a*T+(a^2/2-pp r a)*T^2+(-a^3/6+a*pp r a+(-8*a^3/45+Ww r a))*T^3+0.00025*T^4 := by
  have r1 : 0 < 1-r := by linarith
  have rw1 : 0 < 1-r^2 := by nlinarith
  have hb : 0 ≤ r*(r+a)/(1+r) := div_nonneg (mul_nonneg h0.le (by linarith)) (by linarith)
  have hb' : 0 ≤ r*(r-a)/(1-r) := div_nonneg (mul_nonneg h0.le (by nlinarith)) r1.le
  obtain ⟨-,-,-,b8⟩ := cos_sq (y := 2*(r*(r+a)/(1+r))*T) (by positivity)
  obtain ⟨-,-,b6,-⟩ := cos_sq (y := 2*(r*(r-a)/(1-r))*T) (by positivity)
  have i1 := mul_le_mul_of_nonneg_left b8 (show 0 ≤ (1+r)/(2*r) by positivity)
  have i2 := mul_le_mul_of_nonneg_left b6 (show 0 ≤ (1-r)/(2*r) by positivity)
  have hb1 : r*(r+a)/(1+r) ≤ 0.81 := by
    rw [div_le_iff₀ (by linarith)]
    have : r*(r+a) ≤ r*(r+r^2) := by gcongr
    have := mul_le_mul_of_nonneg_right (show r^2 ≤ 0.81 by nlinarith) (show 0 ≤ 1+r by linarith)
    linarith
  have q4 : (r+a)/2*(r*(r+a)/(1+r))^3/2520 ≤ 0.00025 := by
    have c1 : (r+a)/2 ≤ 0.855 := by nlinarith
    have := mul_le_mul c1 (pow_le_pow_left₀ hb hb1 3) (by positivity) (by norm_num)
    linarith
  have := mul_le_mul_of_nonneg_right q4 (show 0 ≤ T^4 by positivity)
  have e : (1+r)/(2*r)*(1-2*(r*(r+a)/(1+r))*T/2+(2*(r*(r+a)/(1+r))*T)^2/24-(2*(r*(r+a)/(1+r))*T)^3/720+
      (2*(r*(r+a)/(1+r))*T)^4/40320)-(1-r)/(2*r)*(1-2*(r*(r-a)/(1-r))*T/2+(2*(r*(r-a)/(1-r))*T)^2/24-
      (2*(r*(r-a)/(1-r))*T)^3/720) = 1-a*T+(a^2/2-pp r a)*T^2+
      (-a^3/6+a*pp r a+(-8*a^3/45+Ww r a))*T^3+(r+a)/2*(r*(r+a)/(1+r))^3/2520*T^4 := by
    unfold pp Ww Ee
    rw [show 1-r^2 = (1-r)*(1+r) by ring]
    field_simp; ring
  unfold gg; linarith

/-- Lower bounds: first order, and third order in `x = (r+a) T/2`. -/
lemma gg_low (h0 : 0 < r) (h1 : r ≤ 0.9) (a0 : -r ≤ a) (hT : 0 ≤ T) :
    1-(r+a)/2*T ≤ gg r a T ∧
    -gg r a T ≤ -1+(r+a)/2*T*(1-r*(r+a)/(1+r)*T/6+(r*(r+a)/(1+r)*T)^2/90) := by
  have r1 : 0 < 1-r := by linarith
  have hb : 0 ≤ r*(r+a)/(1+r) := div_nonneg (mul_nonneg h0.le (by linarith)) (by linarith)
  obtain ⟨b2,-,b6,-⟩ := cos_sq (y := 2*(r*(r+a)/(1+r))*T) (by positivity)
  have b1 := cos_le_one √(2*(r*(r-a)/(1-r))*T)
  have c1 : 0 ≤ (1+r)/(2*r) := by positivity
  have i2 := mul_le_mul_of_nonneg_left b2 c1
  have i6 := mul_le_mul_of_nonneg_left b6 c1
  have i1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ (1-r)/(2*r) by positivity)
  have e2 : (1+r)/(2*r)*(1-2*(r*(r+a)/(1+r))*T/2)-(1-r)/(2*r)*1 = 1-(r+a)/2*T := by field_simp; ring
  have e6 : (1+r)/(2*r)*(1-2*(r*(r+a)/(1+r))*T/2+(2*(r*(r+a)/(1+r))*T)^2/24-(2*(r*(r+a)/(1+r))*T)^3/720)-
      (1-r)/(2*r)*1 = 1-(r+a)/2*T*(1-r*(r+a)/(1+r)*T/6+(r*(r+a)/(1+r)*T)^2/90) := by field_simp; ring
  unfold gg
  constructor <;> linarith
end
end Band
