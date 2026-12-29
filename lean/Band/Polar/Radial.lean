import Band.Polar.Factor

/-! # One radial variable: the change `X = c s²`, the moments, and the growing exponential up to `1.4/B` -/
noncomputable section
namespace Band
open Real MeasureTheory Set

lemma radial_change {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ s in Ioi (0:ℝ), s*g (c*s^2) = 1/(2*c)*∫ X in Ioi (0:ℝ), g X := by
  have h1 := integral_comp_rpow_Ioi_of_pos (g := fun y => g (c*y)) (p := 2) two_pos
  have h2 := integral_comp_mul_left_Ioi g 0 hc
  rw [mul_zero,smul_eq_mul] at h2
  rw [h2] at h1
  have e : ∫ s in Ioi (0:ℝ), s*g (c*s^2) = 1/2*∫ x in Ioi (0:ℝ), ((2:ℝ)*x^((2:ℝ)-1)) • g (c*x^(2:ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [smul_eq_mul]
    rw [show (2:ℝ)-1 = 1 by norm_num,rpow_one,show s^(2:ℝ) = s^2 by exact_mod_cast rpow_natCast s 2]; ring
  rw [e,h1]; field_simp

/-- `∫ X^k e^(-c X) = k!/c^(k+1)`. -/
lemma moment {c : ℝ} (hc : 0 < c) (k : ℕ) : IntegrableOn (fun X : ℝ => X^k*exp (-(c*X))) (Ioi 0) ∧
    ∫ X in Ioi (0:ℝ), X^k*exp (-(c*X)) = k.factorial/c^(k+1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := k+1) (r := c) (by positivity) hc
  have e : ∀ X ∈ Ioi (0:ℝ), X^((k:ℝ)+1-1)*exp (-(c*X)) = X^k*exp (-(c*X)) := fun X _ => by
    rw [add_sub_cancel_right,rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi e,Gamma_nat_eq_factorial] at h
  have v : ∫ X in Ioi (0:ℝ), X^k*exp (-(c*X)) = k.factorial/c^(k+1) := by
    rw [h,show ((k:ℝ)+1) = ((k+1:ℕ):ℝ) by push_cast; ring,rpow_natCast,one_div_pow]; field_simp
  refine ⟨?_,v⟩
  by_contra hn
  rw [integral_undef hn] at v
  have : (0:ℝ) < k.factorial/c^(k+1) := by positivity
  linarith

/-- The remainder after the second order. -/
def rem (B u : ℝ) := B^3*u^6/48*exp (-(0.74*u))+exp (-(0.3848/B))

lemma rem_nonneg {B u : ℝ} (hB : 0 ≤ B) : 0 ≤ rem B u := by
  unfold rem; have : 0 ≤ u^6 := by positivity
  positivity

theorem grow_le {B u : ℝ} (hB : 0 < B) (hu : 0 ≤ u) (h : B*u ≤ 1.4) :
    exp (-u)*exp (B*u^2/2) ≤ exp (-u)*(1+B*u^2/2+B^2*u^4/8)+rem B u := by
  have hx : 0 ≤ B*u^2/2 := by positivity
  rcases le_total (B*u) 0.52 with k|k
  · -- Taylor with remainder x³/6 eˣ
    have t : exp (B*u^2/2) ≤ 1+B*u^2/2+(B*u^2/2)^2/2+(B*u^2/2)^3/6*exp (B*u^2/2) := by
      have c0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1+x*exp x-exp x := by
        have := add_one_le_exp (-x)
        have e : exp (-x)*exp x = 1 := by rw [← exp_add]; simp
        nlinarith [exp_pos x]
      have d (x : ℝ) := hasDerivAt_exp x
      have c1 := chain (F := fun x => 1+x+x^2/2*exp x-exp x) (G := fun x => (1+x*exp x-exp x)+x^2/2*exp x)
        (fun x => ((((hasDerivAt_id' x).const_add 1).add ((dpow 1 2 x).mul (d x))).sub (d x)).congr_deriv
        (by push_cast; ring)) (by simp) (fun x hx => by have := c0 x hx; positivity)
      have c2 := chain (F := fun x => 1+x+x^2/2+x^3/6*exp x-exp x) (G := fun x => (1+x+x^2/2*exp x-exp x)+x^3/6*exp x)
        (fun x => (((((hasDerivAt_id' x).const_add 1).add (dpow 1 2 x)).add ((dpow 2 6 x).mul (d x))).sub (d x)).congr_deriv
        (by push_cast; ring)) (by simp) (fun x hx => by have := c1 x hx; positivity)
      linarith [c2 _ hx]
    have m := mul_le_mul_of_nonneg_left t (exp_pos (-u)).le
    have e : exp (-u)*exp (B*u^2/2) ≤ exp (-(0.74*u)) := by
      rw [← exp_add]; apply exp_le_exp.mpr; nlinarith
    have m2 := mul_le_mul_of_nonneg_left e (show 0 ≤ B^3*u^6/48 by positivity)
    unfold rem
    linarith [exp_pos (-(0.3848/B))]
  · have e : exp (-u)*exp (B*u^2/2) ≤ exp (-(0.3848/B)) := by
      rw [← exp_add]; apply exp_le_exp.mpr
      have : 0 ≤ (u*B-0.52)*(1.4-u*B)+0.08*(1.4-u*B)+0.0352 := by
        have := mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h); linarith
      rw [← sub_nonneg]
      have e2 : -(0.3848/B)-(-u+B*u^2/2) = ((B*u)-(B*u)^2/2-0.3848)/B := by field_simp; ring
      rw [e2]; apply div_nonneg _ hB.le
      nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]
    have : 0 ≤ exp (-u)*(1+B*u^2/2+B^2*u^4/8) := by positivity
    have : 0 ≤ B^3*u^6/48*exp (-(0.74*u)) := by positivity
    unfold rem; linarith

/-- `x^k e^(-c x)` decreases from `x0 ≥ k/c`. -/
lemma pow_exp_anti {c x0 x : ℝ} (k : ℕ) (h0 : 0 < x0) (hk : k ≤ c*x0) (hx : x0 ≤ x) :
    x^k*exp (-(c*x)) ≤ x0^k*exp (-(c*x0)) := by
  have h1 : (x/x0)^k ≤ exp (c*(x-x0)) := by
    have a : x/x0 ≤ exp (x/x0-1) := by linarith [add_one_le_exp (x/x0-1)]
    refine (pow_le_pow_left₀ (div_nonneg (h0.le.trans hx) h0.le) a k).trans ?_
    rw [← exp_natCast_mul]; apply exp_le_exp.mpr
    have : (k:ℝ)*(x/x0-1) = k*((x-x0)/x0) := by field_simp
    rw [this,mul_div_assoc',div_le_iff₀ h0]
    have := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hx); linarith
  rw [div_pow,div_le_iff₀ (by positivity)] at h1
  have := mul_le_mul_of_nonneg_right h1 (exp_pos (-(c*x))).le
  refine this.trans_eq ?_
  rw [mul_right_comm,← exp_add,mul_comm]; congr 2; ring
end Band
