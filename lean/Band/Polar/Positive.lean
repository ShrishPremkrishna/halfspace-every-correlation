import Band.Polar.PosNeg
import Band.Polar.PosLow
import Band.Polar.Growth

/-! # The positive factor with its quartic term -/
noncomputable section
namespace Band
open Real

/-- `P` and `V`, `y = r q`. -/
def Pq (r q : ℝ) := (r^2-r*q)^2/3+(1-r^2)*(r*q)^2/6
def Vq (r q : ℝ) := 8*(max (r*q-r^2) 0)^3/45+(1-r^2)*(r*q)^2*max (7*(r*q)-6*r^2) 0/45

lemma Pq_nonneg {r q : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 ≤ Pq r q := by
  have : 0 < 1-r^2 := by nlinarith
  unfold Pq; positivity
lemma Vq_nonneg {r q : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 ≤ Vq r q := by
  have : 0 < 1-r^2 := by nlinarith
  unfold Vq; positivity

lemma max_scale {c x : ℝ} (hc : 0 ≤ c) : max (c*x) 0 = c*max x 0 := by
  rw [mul_max_of_nonneg _ _ hc,mul_zero]

theorem positive {r q u : ℝ} {R d : ℚ} (hd : Row R d) (h : 1/2 ≤ r) (hr : r ≤ R) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hu : 0 ≤ u) : |exp ((r^2-r*q)*u)*fr r q u| ≤
      exp (-(Pq r q*u^2))+(Vq r q+d*(1-r*q)^3)*u^3*exp ((1-r*q)^2*u^2/2) := by
  have hR : (R:ℝ) ≤ 0.9 ∧ (0.01:ℝ) ≤ d := by
    rcases row_mem hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have h0 : 0 < r := by linarith
  have h1 : r ≤ 0.9 := hr.trans hR.1
  have hw : 0 < 1-r^2 := by nlinarith
  have hz : 0 < 1-r*q := by nlinarith
  set z := 1-r*q with hzd
  have hT : 0 ≤ z*u := by positivity
  set a := (r^2-r*q)/z with ha
  have az : a*z = r^2-r*q := div_mul_cancel₀ _ hz.ne'
  have a1 : a ≤ r^2 := by rw [ha,div_le_iff₀ hz,hzd]; nlinarith [mul_nonneg (mul_nonneg h0.le q0) hw.le]
  have a2 : -r ≤ a := by rw [ha,le_div_iff₀ hz,hzd]; nlinarith [mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr q1)) (show 0 ≤ 1-r by linarith),mul_nonneg h0.le (sub_nonneg.mpr q1),mul_nonneg h0.le (mul_nonneg h0.le (sub_nonneg.mpr q1))]
  have key : exp (a*(z*u))*|gg r a (z*u)| ≤ 1-pp r a*(z*u)^2+(d+vv r a)*(z*u)^3*exp ((z*u)^2/2) := by
    rcases le_total 0 a with h2|h2
    · rcases le_or_gt 0 (gg r a (z*u)) with g|g
      · rw [abs_of_nonneg g]; exact pos_up hd h0 hr h2 a1 hT
      · rw [abs_of_neg g]; exact pos_low hd h hr h2 a1 hT g
    · have := pos_neg (v := -a) (d := d) hR.2 h h1 (by linarith) (by linarith) hT
      rwa [neg_neg] at this
  have eE : Ee r a*z^2 = (1-r^2)*(r*q)^2/6 := by
    have e : (r^2-a)*z = -(r*q)*(1-r^2)*(-1) := by rw [sub_mul,az,hzd]; ring
    have e2 : Ee r a*z^2 = ((r^2-a)*z)^2/(6*(1-r^2)) := by unfold Ee; ring
    rw [e2,e]; field_simp
  have eP : pp r a*z^2 = Pq r q := by
    have : pp r a*z^2 = (a*z)^2/3+Ee r a*z^2 := by unfold pp; ring
    rw [this,eE,az,Pq]
  have eV : vv r a*z^3 = Vq r q := by
    have e1 : max (-a) 0*z = max (r*q-r^2) 0 := by
      rw [mul_comm,← max_scale hz.le]; congr 1; linarith
    have e2 : max (Ww r a) 0*z^3 = (1-r^2)*(r*q)^2*max (7*(r*q)-6*r^2) 0/45 := by
      have e3 : Ww r a*z^3 = (1-r^2)*(r*q)^2/45*(7*(r*q)-6*r^2) := by
        have : Ww r a*z^3 = 2*(Ee r a*z^2)/15*((r^2*z-(7-6*r^2)*(a*z))/(1-r^2)) := by unfold Ww; ring
        rw [this,eE,az,hzd]; field_simp; ring
      rw [mul_comm,← max_scale (by positivity),mul_comm,e3,max_scale (by positivity)]; ring
    have : vv r a*z^3 = 8*(max (-a) 0*z)^3/45+max (Ww r a) 0*z^3 := by unfold vv; ring
    rw [this,e1,e2,Vq]
  rw [fr_eq h0 (by linarith) hz,← hzd,← ha,abs_mul,abs_of_pos (exp_pos _),show (r^2-r*q)*u = a*(z*u) by rw [← az]; ring]
  refine key.trans ?_
  have := add_one_le_exp (-(Pq r q*u^2))
  rw [show pp r a*(z*u)^2 = pp r a*z^2*u^2 by ring,eP,show (d+vv r a)*(z*u)^3 = (vv r a*z^3+d*z^3)*u^3 by ring,
    eV,show (z*u)^2/2 = z^2*u^2/2 by ring]
  linarith
end Band
