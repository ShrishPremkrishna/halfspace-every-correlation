import Band.Need.ChiVal

/-! # Order zero: the normal variable -/
noncomputable section
namespace Every.Need
open Real MeasureTheory
variable {l u : ℝ}

lemma slice (hu : 0 < u) (s : ℝ) :
    ∫ t in Set.Ioi (0:ℝ), u*exp (-((u*t)^2/2))*gam (s*t) = √(π/2)*(u^2/(u^2+s^2)) := by
  have h := integral_comp_mul_left_Ioi (fun t => exp (-(t^2/2))*gam (s/u*t)) 0 hu
  rw [mul_zero,gam_zero,smul_eq_mul] at h
  have e (t : ℝ) : u*exp (-((u*t)^2/2))*gam (s*t) = u*(exp (-((u*t)^2/2))*gam (s/u*(u*t))) := by
    rw [show s/u*(u*t) = s*t by field_simp]; ring
  simp only [e]
  rw [integral_const_mul,h]
  field_simp

lemma slice_int (hu : 0 < u) : IntegrableOn (fun t => u*exp (-((u*t)^2/2))) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0:ℝ), u*exp (-((u*t)^2/2)) = √(π/2) := by
  have e (t : ℝ) : exp (-((u*t)^2/2)) = t^0*exp (-(u^2*t^2/2)) := by rw [mul_pow]; ring
  simp only [e]
  refine ⟨(pow_int (by positivity) 0).const_mul u,?_⟩
  rw [integral_const_mul]
  change u*hm (u^2) 0 = _
  rw [hm_zero (by positivity),sqrt_sq hu.le]; field_simp

lemma fill {t : ℝ} (ht : 0 < t) :
    (1-exp (-(t^2/2)))/t^2 = ∫ u in Set.Ioc (0:ℝ) 1, u*exp (-((u*t)^2/2)) := by
  have hd (x : ℝ) : HasDerivAt (fun u => -exp (-((u*t)^2/2))/t^2) (x*exp (-((x*t)^2/2))) x := by
    have h := ((((hasDerivAt_id' x).mul_const t).pow 2).div_const 2).neg.exp.neg.div_const (t^2)
    refine h.congr_deriv ?_
    norm_num; field_simp
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (by fun_prop : Continuous fun x => x*exp (-((x*t)^2/2))).continuousOn.intervalIntegrable]
  norm_num; ring

lemma ratio_int (hl : 0 < l) : ∫ u in Set.Ioc (0:ℝ) 1, u^2/(u^2+l) = 1-√l*arctan (1/√l) := by
  have R0 := sqrt_pos.mpr hl
  have q := sq_sqrt hl.le
  have hd (x : ℝ) : HasDerivAt (fun u => u-√l*arctan (u/√l)) (x^2/(x^2+l)) x := by
    have h := (hasDerivAt_id' x).sub ((((hasDerivAt_id' x).div_const √l).arctan).const_mul √l)
    refine h.congr_deriv ?_
    have p : 0 < x^2+l := by positivity
    have : 1+(x/√l)^2 = (x^2+l)/l := by rw [div_pow,q]; field_simp; ring
    rw [this]; field_simp; ring
  have c : Continuous fun x : ℝ => x^2/(x^2+l) :=
    (by fun_prop : Continuous fun x : ℝ => x^2).div (by fun_prop) fun x => by positivity
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) c.continuousOn.intervalIntegrable]
  simp

theorem gam_base (hl : 0 < l) :
    ∫ t in Set.Ioi (0:ℝ), (1-exp (-(t^2/2)))/t^2*gam (√l*t) = √(π/2)*(1-√l*arctan (1/√l)) := by
  set ν := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hp : Integrable (fun q : ℝ×ℝ => q.1*exp (-((q.1*q.2)^2/2))) (ν.prod half) := by
    rw [integrable_prod_iff (by fun_prop : Continuous _).aestronglyMeasurable]
    constructor
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu => (slice_int hu.1).1)
    · refine (integrable_const √(π/2)).congr ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun u hu => ?_))
      simp only
      rw [← (slice_int hu.1).2]
      refine integral_congr_ae (.of_forall fun t => ?_)
      exact (norm_of_nonneg (mul_nonneg hu.1.le (exp_pos _).le)).symm
  have cq : Continuous fun q : ℝ×ℝ => gam (√l*q.2) := by fun_prop
  have k := Integrable.mul_bdd (c := 1) hp cq.aestronglyMeasurable (.of_forall fun q => gam_one _)
  have sw := integral_integral_swap (μ := ν) (ν := half)
    (f := fun u t => u*exp (-((u*t)^2/2))*gam (√l*t)) k
  have e1 : ∫ t in Set.Ioi (0:ℝ), (1-exp (-(t^2/2)))/t^2*gam (√l*t) =
      ∫ t, ∫ u, u*exp (-((u*t)^2/2))*gam (√l*t) ∂ν ∂half := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change (1-exp (-(t^2/2)))/t^2*gam (√l*t) = ∫ u in Set.Ioc (0:ℝ) 1, u*exp (-((u*t)^2/2))*gam (√l*t)
    rw [fill ht,integral_mul_const]
  have e2 : ∫ u, ∫ t, u*exp (-((u*t)^2/2))*gam (√l*t) ∂half ∂ν =
      ∫ u in Set.Ioc (0:ℝ) 1, √(π/2)*(u^2/(u^2+l)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have := slice hu.1 (√l)
    rw [sq_sqrt hl.le] at this
    exact this
  rw [e1,← sw,e2,integral_const_mul,ratio_int hl]

lemma base_int (l : ℝ) :
    IntegrableOn (fun t => (1-exp (-(t^2/2)))/t^2*gam (√l*t)) (Set.Ioi 0) := by
  refine Integrable.mul_bdd (c := 1) ?_ (by fun_prop : Continuous fun t => gam (√l*t)).aestronglyMeasurable
    (.of_forall fun t => gam_one _)
  have h := Every.one_sub_gauss_integrable
  refine h.congr (.of_forall fun t => ?_)
  simp only [neg_div]

end Every.Need
