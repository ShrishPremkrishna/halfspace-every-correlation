import Band.Polar.Factor

/-! # The growth bound of one factor, both signs -/
noncomputable section
namespace Band
open Real

theorem growth {r q u : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (q0 : -1 ≤ q) (q1 : q ≤ 1) (hu : 0 ≤ u) :
    |exp ((r^2-r*q)*u)*fr r q u| ≤ exp ((1-r*q)^2*u^2/2) := by
  have a0 : 0 ≤ 1-q := by linarith
  have a1 : 0 ≤ (1+r)*(1-q)/2 := by positivity
  have k : (1+r)*(1-q)/2 ≤ 1-r*q := by nlinarith
  have kA : r^2-r*q ≤ r*(1-r*q) := by nlinarith [mul_nonneg h0.le (mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+q by linarith))]
  have z0 : 0 ≤ 1-r*q := a1.trans k
  have kk := pow_le_pow_left₀ a1 k 2
  have hp : 0 ≤ 2*r^2*u*(1-q) := mul_nonneg (by positivity) (by linarith)
  have hm : 0 ≤ 2*r^2*u*(1+q) := mul_nonneg (by positivity) (by linarith)
  obtain ⟨p2,p4,-,-⟩ := cos_sq hp
  obtain ⟨m2,-,-,-⟩ := cos_sq hm
  have m1 := cos_le_one √(2*r^2*u*(1+q))
  have c1 : 0 ≤ (1+r)/(2*r) := by positivity
  have c2 : 0 ≤ (1-r)/(2*r) := div_nonneg (by linarith) (by positivity)
  have up : fr r q u ≤ 1-(r^2-r*q)*u+(1-r*q)^2*u^2/2 := by
    have i1 := mul_le_mul_of_nonneg_left p4 c1
    have i2 := mul_le_mul_of_nonneg_left m2 c2
    have e : (1+r)/(2*r)*(1-2*r^2*u*(1-q)/2+(2*r^2*u*(1-q))^2/24)-(1-r)/(2*r)*(1-2*r^2*u*(1+q)/2) =
        1-(r^2-r*q)*u+(1+r)*r^3*(1-q)^2/12*u^2 := by field_simp; ring
    have k3 : (1+r)*r^3*(1-q)^2/12 ≤ (1-r*q)^2/2 := by
      have r3 : r^3 ≤ 1 := pow_le_one₀ h0.le h1
      have := mul_le_mul_of_nonneg_left r3 (show 0 ≤ (1+r)*(1-q)^2 by positivity)
      have : (1+r)*(1-q)^2 ≤ (1+r)^2*(1-q)^2 := by gcongr; nlinarith
      linarith [sq_nonneg (1-r*q)]
    have := mul_le_mul_of_nonneg_right k3 (sq_nonneg u)
    unfold fr; linarith
  have lo : -fr r q u ≤ 1-(r^2-r*q)*u+(1-r*q)^2*u^2/2 := by
    have i1 := mul_le_mul_of_nonneg_left p2 c1
    have i2 := mul_le_mul_of_nonneg_left m1 c2
    have e : (1+r)/(2*r)*(1-2*r^2*u*(1-q)/2)-(1-r)/(2*r)*1 = 1-r*((1+r)*(1-q)/2)*u := by field_simp; ring
    have j1 : r*((1+r)*(1-q)/2) ≤ 1*(1-r*q) := mul_le_mul h1 k a1 zero_le_one
    have j2 : r*(1-r*q) ≤ 1*(1-r*q) := mul_le_mul_of_nonneg_right h1 z0
    have j3 := mul_le_mul_of_nonneg_right (add_le_add j1 (kA.trans j2)) hu
    unfold fr; linarith [sq_nonneg ((1-r*q)*u-2)]
  rw [abs_mul,abs_of_pos (exp_pos _)]
  have h := (abs_le'.mpr ⟨up,lo⟩)
  have e := add_one_le_exp (-(r^2-r*q)*u+(1-r*q)^2*u^2/2)
  have h' : |fr r q u| ≤ exp (-(r^2-r*q)*u+(1-r*q)^2*u^2/2) := by linarith
  refine (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

end Band
