import Band.Need.Coord

/-! # The larger factor is below its Gaussian, for ρ ≥ 1.4142 -/
noncomputable section
namespace Every.Need
open Real Set
variable {a b ρ : ℝ}

lemma poly_one {w m : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 0.7) (m0 : 0 ≤ m) (m1 : m ≤ 1/2) :
    0 ≤ 1/12-0.0834*w^2+m*(1-1.5002*w^2)/45-w/3-0.15*w*m+w^2/2*(1+2*m/3+0.41*m^2)-
      m*w^3/3*(1+1.5*m) := by
  have a0 : 0 ≤ 1/12-0.0834*w^2-w/3+w^2/2 := by nlinarith [sq_nonneg (w-0.4)]
  have a1 : 0 ≤ 1/12-0.0834*w^2-w/3+w^2/2+1/2*((1-1.5002*w^2)/45-0.15*w+w^2/3-w^3/3) := by
    nlinarith [sq_nonneg (w-0.5),mul_nonneg h0 (sq_nonneg (w-0.5)),mul_nonneg h0 (sub_nonneg.mpr h1)]
  have a2 : 0 ≤ 1/12-0.0834*w^2-w/3+w^2/2+1/2*((1-1.5002*w^2)/45-0.15*w+w^2/3-w^3/3)+
      1/4*(0.205*w^2-0.5*w^3) := by
    nlinarith [sq_nonneg (w-0.5),mul_nonneg h0 (sq_nonneg (w-0.5)),mul_nonneg h0 (sub_nonneg.mpr h1)]
  have s := mul_nonneg (show 0 ≤ 1-2*m by linarith) a0
  have m2 : 0 ≤ 2*m*(1-2*m) := mul_nonneg (by linarith) (by linarith)
  have s1 := mul_nonneg m2 a1
  have s2 := mul_nonneg (show 0 ≤ (2*m)^2 by positivity) a2
  linarith

lemma poly_two {w m : ℝ} (h0 : 0.7 ≤ w) (h1 : w ≤ 1) (m0 : 0 ≤ m) (m1 : m ≤ 1/2) :
    0 ≤ 1/24-w/3-0.15*w*m+w^2/2*(1+2*m/3+0.41*m^2)-m*w^3/3*(1+1.5*m) := by
  have a0 : 0 ≤ 1/24-w/3+w^2/2 := by nlinarith
  have a1 : 0 ≤ 1/24-w/3+w^2/2+1/2*(-0.15*w+w^2/3-w^3/3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (show 0 ≤ w by linarith)]
  have a2 : 0 ≤ 1/24-w/3+w^2/2+1/2*(-0.15*w+w^2/3-w^3/3)+1/4*(0.205*w^2-0.5*w^3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (show 0 ≤ w by linarith)]
  have s := mul_nonneg (show 0 ≤ 1-2*m by linarith) a0
  have m2 : 0 ≤ 2*m*(1-2*m) := mul_nonneg (by linarith) (by linarith)
  have s1 := mul_nonneg m2 a1
  have s2 := mul_nonneg (show 0 ≤ (2*m)^2 by positivity) a2
  linarith

lemma mono_log {p P : ℝ} (h : p ≤ P) : p-p^2/2+p^3/3 ≤ P-P^2/2+P^3/3 := by
  have : 0 ≤ (P-p)*(1-(P+p)/2+(P^2+P*p+p^2)/3) := by
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg (P+p-3/2),sq_nonneg (P-p)]
  linarith

lemma T_sq {m : ℝ} (m0 : 0 ≤ m) : 1+2*m/3+0.41*m^2 ≤ (1+m/3+0.15*m^2)^2 := by
  have : 0 ≤ m^3 := by positivity
  have : 0 ≤ m^4 := by positivity
  nlinarith [sq_nonneg m]

lemma T_cube {m : ℝ} (m0 : 0 ≤ m) (hm : m ≤ 1/2) : (1+m/3+0.15*m^2)^3 ≤ 1+1.5*m := by
  have h : 1+m/3+0.15*m^2 ≤ 1+0.41*m := by nlinarith
  refine (pow_le_pow_left₀ (by positivity) h 3).trans ?_
  nlinarith [mul_nonneg m0 (sub_nonneg.mpr hm),mul_nonneg (mul_nonneg m0 m0) (sub_nonneg.mpr hm)]

lemma cap_poly {m y z : ℝ} (y0 : 0 ≤ y) (ym : y ≤ m) (hm : m ≤ 1/2) (z1 : z ≤ 0.50005*y^2)
    (z2 : z ≤ m^2/4) (T : ℝ) (hT : T = 1+m/3+0.15*m^2) :
    y*T-(y*T)^2/2+(y*T)^3/3 ≤ (m^2-2*z)/12+(m^3-3*z*m)/45+y := by
  have m0 := y0.trans ym
  rcases m0.eq_or_lt with h|mp
  · have : y = 0 := by linarith
    subst this; subst h
    linarith
  obtain ⟨w,hw⟩ : ∃ w, y = w*m := ⟨y/m,by field_simp⟩
  have w0 : 0 ≤ w := by
    by_contra! k
    linarith [mul_neg_of_neg_of_pos k mp]
  have w1 : w ≤ 1 := by
    by_contra! k
    linarith [mul_lt_mul_of_pos_right k mp]
  have f2 := mul_le_mul_of_nonneg_left (T_sq m0) (show 0 ≤ (w*m)^2/2 by positivity)
  have f3 := mul_le_mul_of_nonneg_left (T_cube m0 hm) (show 0 ≤ (w*m)^3/3 by positivity)
  rw [← hT] at f2 f3
  have hT1 : w*m*T = w*m*(1+m/3+0.15*m^2) := by rw [hT]
  clear hT
  rw [hw] at z1 ⊢
  rcases le_total w 0.7 with hh|hh
  · have k := mul_nonneg (sq_nonneg m) (poly_one w0 hh m0 hm)
    have q2 := mul_le_mul_of_nonneg_right z1 m0
    have : 0 ≤ (w*m)^2*m := by positivity
    linarith only [f2,f3,k,z1,q2,this,sq_nonneg (w*m),hT1]
  · have k := mul_nonneg (sq_nonneg m) (poly_two hh w1 m0 hm)
    have q2 := mul_le_mul_of_nonneg_right z2 m0
    have : 0 ≤ m^3 := by positivity
    linarith only [f2,f3,k,z2,q2,this,hT1]

/-- The larger factor is below its Gaussian. -/
lemma cap (hr : 1.4142 ≤ ρ) (h2 : ρ ≤ 2) (ha : a ∈ Icc (0:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    log (fp ρ a b) ≤ -(a^2+b^2)/2+ρ*a*b := by
  have hr0 : 0 ≤ ρ := by linarith
  obtain ⟨p0,p1,-,-⟩ := p_bounds hr0 ha hb
  have h1 := cos_half ha
  have h3 := cos_half hb
  obtain ⟨-,-,t3,tm,hm⟩ := tq_bounds ha hb
  rw [(factor_eq (ρ := ρ) ha hb).1,log_mul (mul_pos h1 h3).ne'
    (show 1+ρ*(tan a*tan b) ≠ 0 by linarith),log_mul h1.ne' h3.ne']
  have ab0 : 0 ≤ a*b := mul_nonneg ha.1 hb.1
  have abm : a*b ≤ (a^2+b^2)/2 := by linarith [sq_nonneg (a-b)]
  have y0 : 0 ≤ ρ*(a*b) := by positivity
  have ym : ρ*(a*b) ≤ a^2+b^2 := by linarith [mul_le_mul_of_nonneg_right h2 ab0]
  have q1 : a^2*b^2 ≤ 0.50005*(ρ*(a*b))^2 := by
    have h : 1.9999 ≤ ρ^2 := by
      refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 2)
    have := mul_le_mul_of_nonneg_right h (sq_nonneg (a*b))
    linarith [sq_nonneg (a*b)]
  have g := cap_poly y0 ym hm q1 tm _ rfl
  have pT := (log_one_add p0).trans (mono_log (p1.trans (mul_le_mul_of_nonneg_left t3 y0)))
  linarith only [logcos_up ha,logcos_up hb,g,pT]

end Every.Need
