import Band.Polar.Factor

/-! # The difference of the two factors -/
noncomputable section
namespace Band
open Real

/-! ## The difference -/

lemma sin_sub_mul_cos (x : ℝ) : |sinc x-cos x| ≤ x^2/3 := by
  wlog hx : 0 < x generalizing x with H
  · rcases (not_lt.mp hx).eq_or_lt with h|h
    · simp [h]
    · have := H (-x) (by linarith); rwa [sinc_neg,cos_neg,neg_sq] at this
  have d (y : ℝ) : HasDerivAt (fun x => sin x-x*cos x) (y*sin y) y :=
    ((hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y))).congr_deriv (by ring)
  have a := chain (F := fun x => x^3/3-(sin x-x*cos x)) (G := fun x => x^2-x*sin x)
    (fun x => ((dpow 2 3 x).sub (d x)).congr_deriv (by push_cast; ring)) (by simp)
    (fun x hx => by nlinarith [sin_le hx]) x hx.le
  have b := chain (F := fun x => x^3/3+(sin x-x*cos x)) (G := fun x => x^2+x*sin x)
    (fun x => ((dpow 2 3 x).add (d x)).congr_deriv (by push_cast; ring)) (by simp)
    (fun x hx => by nlinarith [neg_abs_le (sin x),abs_sin_le_abs (x := x),abs_of_nonneg hx]) x hx.le
  rw [sinc_of_ne_zero hx.ne',show sin x/x-cos x = (sin x-x*cos x)/x by field_simp,abs_div,abs_of_pos hx,
    div_le_iff₀ hx,abs_le]
  constructor <;> linarith

lemma sinh_up {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x*cosh x-sinh x :=
  chain (F := fun y => y*cosh y-sinh y) (G := fun y => y*sinh y) (fun x =>
    (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv (by ring))
    (by simp) (fun x hx => mul_nonneg hx (sinh_nonneg_iff.mpr hx)) x hx

lemma sinh_le {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*exp (x^2/2) := by
  have := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq x) hx
  linarith [sinh_up hx]

lemma cosh_sub {x : ℝ} (hx : 0 ≤ x) : x*cosh x-sinh x ≤ x^3/3*exp (x^2/2) := by
  have de (x : ℝ) : HasDerivAt (fun x => exp (x^2/2)) (x*exp (x^2/2)) x :=
    ((dpow 1 2 x).exp).congr_deriv (by push_cast; ring)
  have := chain (F := fun x => x^3/3*exp (x^2/2)-(x*cosh x-sinh x))
    (G := fun x => x*(x*exp (x^2/2)-sinh x)+x^4/3*exp (x^2/2))
    (fun x => (((dpow 2 3 x).mul (de x)).sub (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub
      (hasDerivAt_sinh x))).congr_deriv (by push_cast; ring)) (by simp)
    (fun x hx => by have := sub_nonneg.mpr (sinh_le hx); positivity) x hx
  linarith

lemma exp_one_add {x : ℝ} (hx : 0 ≤ x) : exp x ≤ (1+x)*exp (x^2/2) := by
  have de (x : ℝ) : HasDerivAt (fun x => exp (x^2/2-x)) ((x-1)*exp (x^2/2-x)) x :=
    (((dpow 1 2 x).sub (hasDerivAt_id' x)).exp).congr_deriv (by simp only [Pi.sub_apply]; push_cast; ring)
  have := chain (F := fun x => (1+x)*exp (x^2/2-x)-1) (G := fun x => x^2*exp (x^2/2-x))
    (fun x => ((((hasDerivAt_id' x).const_add 1).mul (de x)).sub_const 1).congr_deriv (by ring))
    (by simp) (fun x _ => by positivity) x hx
  have e : exp (x^2/2) = exp (x^2/2-x)*exp x := by rw [← exp_add]; congr 1; ring
  rw [e]; nlinarith [exp_pos x]

/-- The difference of the two factors, `y = r q`, with `H = 4 r⁴/3 + .95 y²`. -/
theorem paired {r q u s t : ℝ} (h0 : 0 < r) (h1 : r ≤ 0.9) (q0 : 0 ≤ q) (hu : 0 ≤ u)
    (hs : s^2+t^2 = 2*r^2*u) (ht : s*t = r^2*q*u) :
    |exp ((r^2-r*q)*u)*fr r q u-exp ((r^2+r*q)*u)*fr r (-q) u| ≤
      r*q*(4*r^2*u^2/3+(4*r^4/3+0.95*(r*q)^2)*u^3)*exp ((1+r*q)^2*u^2/2) := by
  rw [← fp_eq h0 hs ht,← fm_eq h0 hs ht]
  set x := r*q*u with hx
  have x0 : 0 ≤ x := by positivity
  have sS (y : ℝ) : sin y = y*sinc y := by
    rcases eq_or_ne y 0 with rfl|h
    · simp
    · rw [sinc_of_ne_zero h]; field_simp
  set G := sinc s*sinc t with hG
  set h := cos s*cos t with hh
  have eS : 1/r*(sin s*sin t) = x*G := by
    rw [sS s,sS t,show s*sinc s*(t*sinc t) = s*t*G by rw [hG]; ring,ht,hx]; field_simp
  have e : exp ((r^2-r*q)*u)*Every.Need.fp (1/r) s t-exp ((r^2+r*q)*u)*Every.Need.fm (1/r) s t =
      2*exp (r^2*u)*(G*(x*cosh x-sinh x)+(G-h)*sinh x) := by
    unfold Every.Need.fp Every.Need.fm
    rw [eS,show (r^2-r*q)*u = r^2*u+-x by rw [hx]; ring,show (r^2+r*q)*u = r^2*u+x by rw [hx]; ring,
      exp_add,exp_add,cosh_eq,sinh_eq]; ring
  have g1 : |G| ≤ 1 := by
    rw [hG,abs_mul]; exact (mul_le_mul (abs_sinc_le_one s) (abs_sinc_le_one t) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have g2 : |G-h| ≤ 2*r^2*u/3 := by
    have e2 : G-h = (sinc s-cos s)*sinc t+cos s*(sinc t-cos t) := by rw [hG,hh]; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have := mul_le_mul (sin_sub_mul_cos s) (abs_sinc_le_one t) (abs_nonneg _) (by positivity)
    have := mul_le_mul (abs_cos_le_one s) (sin_sub_mul_cos t) (abs_nonneg _) zero_le_one
    linarith
  have hw : r^2 ≤ 0.81 := by nlinarith
  have A1 : exp (r^2*u)*exp (x^2/2) ≤ (1+r^2*u)*exp ((1+r*q)^2*u^2/2) := by
    refine (mul_le_mul_of_nonneg_right (exp_one_add (x := r^2*u) (by positivity)) (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have : (r^2)^2 ≤ 1 := by nlinarith [sq_nonneg r]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg u)
    have : 0 ≤ r*q*u^2 := by positivity
    rw [hx]; linarith
  have A2 : exp (r^2*u)*exp (x^2/2) ≤ 1.425*exp ((1+r*q)^2*u^2/2) := by
    have e3 : exp (0.32805:ℝ) ≤ 1.425 := by
      have := exp_bound' (x := 0.32805) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at this ⊢; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e3 (exp_pos _).le)
    rw [← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have : (r^2)^2 ≤ 0.6561 := by nlinarith [sq_nonneg r]
    have : 0 ≤ r*q*u^2 := by positivity
    rw [hx]; linarith [sq_nonneg (r^2-u)]
  clear_value G h
  have B1 : |G*(x*cosh x-sinh x)+(G-h)*sinh x| ≤ x^3/3*exp (x^2/2)+2*r^2*u/3*(x*exp (x^2/2)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul G,abs_mul (G-h),abs_of_nonneg (sinh_up x0),abs_of_nonneg (sinh_nonneg_iff.mpr x0)]
    refine add_le_add ?_ (mul_le_mul g2 (sinh_le x0) (sinh_nonneg_iff.mpr x0) (by positivity))
    exact (mul_le_of_le_one_left (sinh_up x0) g1).trans (cosh_sub x0)
  rw [e,abs_mul,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left B1 (by positivity)).trans ?_
  have C1 := mul_le_mul_of_nonneg_left A1 (show 0 ≤ 4*r^2*u/3*x by positivity)
  have C2 := mul_le_mul_of_nonneg_left A2 (show 0 ≤ 2*x^3/3 by positivity)
  have E0 := exp_pos ((1+r*q)^2*u^2/2)
  have ex : 4*r^2*u/3*x*((1+r^2*u)*exp ((1+r*q)^2*u^2/2))+2*x^3/3*(1.425*exp ((1+r*q)^2*u^2/2)) =
      r*q*(4*r^2*u^2/3+(4*r^4/3+0.95*(r*q)^2)*u^3)*exp ((1+r*q)^2*u^2/2) := by rw [hx]; ring
  linarith

end Band
