import Band.Need.Quad

/-! # Order zero: the quadrant integral of sinh(ρst)/(st) is (π/2) arcsin(1/ρ) -/
noncomputable section
namespace Every.Need
open Real MeasureTheory Set
variable {ρ θ : ℝ}

lemma cosh_theta (hr : 1 < ρ) (h0 : 0 ≤ θ) (h1 : θ ≤ ρ) :
    Has (fun s t => cosh (θ*(s*t))*wt ρ s t) (π/2*(1/√(ρ^4-θ^2))) := by
  have hr0 : 0 < ρ := by linarith
  have hp : 0 < ρ^2 := by positivity
  have hq : 0 < ρ^4-θ^2 := by
    have : θ^2 ≤ ρ^2 := pow_le_pow_left₀ h0 h1 2
    have : 1 < ρ^2 := by nlinarith
    nlinarith
  have hl : 0 < ρ^2-θ^2/ρ^2 := by
    rw [show ρ^2-θ^2/ρ^2 = (ρ^4-θ^2)/ρ^2 by field_simp]; positivity
  have o := pow_int hl 0
  have v : hm (ρ^2-θ^2/ρ^2) 0 = √(π/2)*ρ/√(ρ^4-θ^2) := by
    rw [hm_zero hl,show ρ^2-θ^2/ρ^2 = (ρ^4-θ^2)/ρ^2 by field_simp,sqrt_div hq.le,sqrt_sq hr0.le]
    field_simp
  refine Has.iter (g := fun t => √(π/2)/ρ*(t^0*exp (-((ρ^2-θ^2/ρ^2)*t^2/2))))
    (by unfold wt; fun_prop)
    (fun s t hs ht => by have := wt_pos ρ s t; have := cosh_pos (θ*(s*t)); positivity)
    (fun t _ => ?_) (o.const_mul _) ?_
  · have e (s : ℝ) : cosh (θ*(s*t))*wt ρ s t =
        exp (-(ρ^2*t^2/2))*(s^0*cosh (θ*t*s)*exp (-(ρ^2*s^2/2))) := by
      rw [wt_split,show θ*(s*t) = θ*t*s by ring]; ring
    simp only [e]
    refine ⟨(ch_int hp _ _).const_mul _,?_⟩
    have h := ch_zero hp (θ*t)
    unfold ch at h
    rw [integral_const_mul,h,sqrt_sq hr0.le,pow_zero,one_mul,mul_left_comm,← exp_add]
    congr 2; field_simp; ring
  · rw [integral_const_mul]
    change _*hm _ 0 = _
    rw [v]
    have := mul_self_sqrt (show 0 ≤ π/2 by positivity)
    field_simp
    linarith

lemma theta_int (hr : 1 < ρ) : IntegrableOn (fun θ => π/2*(1/√(ρ^4-θ^2))) (Ioc 0 ρ) ∧
    ∫ θ in Ioc 0 ρ, π/2*(1/√(ρ^4-θ^2)) = π/2*arcsin (1/ρ) := by
  have hr0 : 0 < ρ := by linarith
  have pos (θ : ℝ) (h : θ ∈ Icc 0 ρ) : 0 < ρ^4-θ^2 := by
    have : θ^2 ≤ ρ^2 := pow_le_pow_left₀ h.1 h.2 2
    have : 1 < ρ^2 := by nlinarith
    nlinarith
  have hc : ContinuousOn (fun θ => π/2*(1/√(ρ^4-θ^2))) (Icc 0 ρ) := by
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun θ h => ?_)
    exact (sqrt_pos.mpr (pos θ h)).ne'
  refine ⟨(hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le hr0.le]
  have d : ∀ θ ∈ uIcc 0 ρ, HasDerivAt (fun θ => π/2*arcsin (θ/ρ^2)) (π/2*(1/√(ρ^4-θ^2))) θ := by
    intro θ h
    rw [uIcc_of_le hr0.le] at h
    have p := pos θ h
    have hs : √(1-(θ/ρ^2)^2) = √(ρ^4-θ^2)/ρ^2 := by
      rw [show 1-(θ/ρ^2)^2 = (ρ^4-θ^2)/(ρ^2)^2 by field_simp,sqrt_div p.le,sqrt_sq (by positivity)]
    have lt : (θ/ρ^2)^2 < 1 := by rw [div_pow,div_lt_one (by positivity)]; nlinarith
    have l := (sq_lt_one_iff_abs_lt_one _).mp lt
    have d1 : HasDerivAt (fun θ : ℝ => θ/ρ^2) (1/ρ^2) θ := (hasDerivAt_id' θ).div_const (ρ^2)
    have d2 : HasDerivAt arcsin (1/√(1-(θ/ρ^2)^2)) (θ/ρ^2) :=
      hasDerivAt_arcsin (abs_lt.mp l).1.ne' (abs_lt.mp l).2.ne
    have d3 : HasDerivAt (fun θ : ℝ => arcsin (θ/ρ^2)) (1/√(1-(θ/ρ^2)^2)*(1/ρ^2)) θ :=
      HasDerivAt.comp (h₂ := arcsin) (h := fun θ : ℝ => θ/ρ^2) θ d2 d1
    have w : 1/√(1-(θ/ρ^2)^2)*(1/ρ^2) = 1/√(ρ^4-θ^2) := by
      have := sqrt_pos.mpr p
      rw [hs]; field_simp
    rw [w] at d3
    exact d3.const_mul (π/2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (by rw [← uIcc_of_le hr0.le] at hc; exact hc.intervalIntegrable)]
  rw [zero_div,arcsin_zero,mul_zero,sub_zero]
  congr 2; field_simp

theorem order_zero (hr : 1 < ρ) :
    Has (fun s t => sinh (ρ*s*t)/(s*t)*wt ρ s t) (π/2*arcsin (1/ρ)) := by
  have hr0 : 0 < ρ := by linarith
  have ti := theta_int hr
  set ν := volume.restrict (Ioc 0 ρ) with hν
  have ae {p : ℝ → Prop} (h : ∀ θ, θ ∈ Ioc 0 ρ → p θ) : ∀ᵐ θ ∂ν, p θ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall h)
  have m : Measurable (fun p : (ℝ×ℝ)×ℝ => cosh (p.2*(p.1.1*p.1.2))*wt ρ p.1.1 p.1.2) := by
    unfold wt; fun_prop
  have k : Integrable (fun p : (ℝ×ℝ)×ℝ => cosh (p.2*(p.1.1*p.1.2))*wt ρ p.1.1 p.1.2) (quad.prod ν) := by
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr
      ⟨ae fun θ h => (cosh_theta hr h.1.le h.2).1,?_⟩
    refine Integrable.congr (f := fun θ => π/2*(1/√(ρ^4-θ^2))) ti.1 (ae fun θ h => ?_)
    refine (cosh_theta hr h.1.le h.2).2.symm.trans ?_
    exact integral_congr_ae (.of_forall fun z => (norm_of_nonneg
      (mul_nonneg (cosh_pos _).le (wt_pos _ _ _).le)).symm)
  have e (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      sinh (ρ*s*t)/(s*t)*wt ρ s t = ∫ θ, cosh (θ*(s*t))*wt ρ s t ∂ν := by
    have hst : s*t ≠ 0 := (mul_pos hs ht).ne'
    rw [integral_mul_const,hν,← intervalIntegral.integral_of_le hr0.le]
    congr 1
    have d : ∀ θ ∈ uIcc 0 ρ, HasDerivAt (fun θ => sinh (θ*(s*t))/(s*t)) (cosh (θ*(s*t))) θ := by
      intro θ _
      refine ((((hasDerivAt_id' θ).mul_const (s*t)).sinh).div_const (s*t)).congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [zero_mul,sinh_zero,zero_div,sub_zero,mul_assoc]
  have h : Has (fun s t => ∫ θ, cosh (θ*(s*t))*wt ρ s t ∂ν) (π/2*arcsin (1/ρ)) := by
    refine ⟨k.integral_prod_left,?_⟩
    rw [integral_integral_swap (f := fun (z : ℝ×ℝ) θ => cosh (θ*(z.1*z.2))*wt ρ z.1 z.2) k,← ti.2]
    exact integral_congr_ae (ae fun θ h => (cosh_theta hr h.1.le h.2).2)
  exact h.congr e

end Every.Need
