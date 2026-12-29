import Band.Need.Gamma
import Band.Need.Quad
import Cube.QFun

/-! # Gaussian means of γ in closed form -/
noncomputable section
namespace Every.Need
open Real MeasureTheory
variable {l u : ℝ}

lemma gauss_cos (b : ℝ) : ∫ t in Set.Ioi (0:ℝ), exp (-(t^2/2))*cos (b*t) = √(π/2)*exp (-(b^2/2)) := by
  have h := Every.cos_gauss_int b
  rw [neg_div] at h
  rw [← h]
  congr 1; ext z; rw [mul_comm,mul_comm b,neg_div]

lemma gi (k : ℕ) : IntegrableOn (fun t : ℝ => t^k*exp (-(t^2/2))) (Set.Ioi 0) := by
  simpa using pow_int one_pos k

lemma gci (k : ℕ) (b : ℝ) : IntegrableOn (fun t : ℝ => t^k*exp (-(t^2/2))*cos (b*t)) (Set.Ioi 0) :=
  Integrable.mul_bdd (c := 1) (gi k) (by fun_prop : Continuous fun t => cos (b*t)).aestronglyMeasurable
    (.of_forall fun z => abs_cos_le_one _)
lemma gsi (k : ℕ) (b : ℝ) : IntegrableOn (fun t : ℝ => t^k*exp (-(t^2/2))*sin (b*t)) (Set.Ioi 0) :=
  Integrable.mul_bdd (c := 1) (gi k) (by fun_prop : Continuous fun t => sin (b*t)).aestronglyMeasurable
    (.of_forall fun z => abs_sin_le_one _)

lemma g0ci (b : ℝ) : IntegrableOn (fun t : ℝ => exp (-(t^2/2))*cos (b*t)) (Set.Ioi 0) := by
  simpa using gci 0 b

lemma dsin (b t : ℝ) : HasDerivAt (fun z => sin (b*z)) (b*cos (b*t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).sin
lemma dcos (b t : ℝ) : HasDerivAt (fun z => cos (b*z)) (-(b*sin (b*t))) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).cos
lemma dg (t : ℝ) : HasDerivAt (fun t => exp (-(t^2/2))) (-t*exp (-(t^2/2))) t := by
  simpa using dgauss 1 t

/-- Moments two and four of a cosine. -/
lemma cos_two (b : ℝ) : ∫ t in Set.Ioi (0:ℝ), t^2*exp (-(t^2/2))*cos (b*t) =
    (1-b^2)*(√(π/2)*exp (-(b^2/2))) := by
  have h := parts (F := fun t => (b*sin (b*t)-t*cos (b*t))*exp (-(t^2/2)))
    (F' := fun t => t^2*exp (-(t^2/2))*cos (b*t)-(1-b^2)*(exp (-(t^2/2))*cos (b*t))) (fun t => ?_)
    (isub (gci 2 b) ((g0ci b).const_mul _)) ?_
  · rw [integral_sub (gci 2 b) ((g0ci b).const_mul _),integral_const_mul,gauss_cos] at h
    generalize √(π/2) = q at *
    norm_num at h; linarith
  · refine ((((dsin b t).const_mul b).sub ((hasDerivAt_id' t).mul (dcos b t))).mul (dg t)).congr_deriv ?_
    simp only [Pi.sub_apply,Pi.mul_apply]; ring
  · refine (isub ((gsi 0 b).const_mul b) (gci 1 b)).congr (.of_forall fun t => ?_)
    simp only; ring

lemma cos_four (b : ℝ) : ∫ t in Set.Ioi (0:ℝ), t^4*exp (-(t^2/2))*cos (b*t) =
    (3-6*b^2+b^4)*(√(π/2)*exp (-(b^2/2))) := by
  have i := ((gci 0 b).const_mul (3-6*b^2+b^4))
  have h := parts (F := fun t => ((-(t^3)-3*t+b^2*t)*cos (b*t)+(b*t^2+5*b-b^3)*sin (b*t))*exp (-(t^2/2)))
    (F' := fun t => t^4*exp (-(t^2/2))*cos (b*t)-(3-6*b^2+b^4)*(t^0*exp (-(t^2/2))*cos (b*t))) (fun t => ?_)
    (isub (gci 4 b) i) ?_
  · rw [integral_sub (gci 4 b) i,integral_const_mul] at h
    simp only [pow_zero,one_mul] at h
    rw [gauss_cos] at h
    generalize √(π/2) = q at *
    norm_num at h; linarith
  · have p2 := hasDerivAt_pow 2 t
    have p3 := hasDerivAt_pow 3 t
    have i1 := hasDerivAt_id' t
    have d1 := ((p3.neg.sub (i1.const_mul 3)).add (i1.const_mul (b^2))).mul (dcos b t)
    have d2 := (((p2.const_mul b).add_const (5*b)).sub_const (b^3)).mul (dsin b t)
    refine ((d1.add d2).mul (dg t)).congr_deriv ?_
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
    norm_num; ring
  · refine (iadd (iadd (isub ((gci 3 b).const_mul (-1)) ((gci 1 b).const_mul 3)) ((gci 1 b).const_mul (b^2)))
      (iadd ((gsi 2 b).const_mul b) ((gsi 0 b).const_mul (5*b-b^3)))).congr (.of_forall fun t => ?_)
    simp only; ring

/-- Exchange the two integrals. -/
lemma gam_swap {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) (s : ℝ) :
    ∫ t in Set.Ioi (0:ℝ), f t*gam (s*t) =
      ∫ z in Set.Ioi (0:ℝ), ray z*∫ t in Set.Ioi (0:ℝ), f t*cos (s*z*t) := by
  have m := Integrable.mul_prod (μ := half) (ν := half) ray_int hf
  have cq : Continuous fun q : ℝ×ℝ => cos (s*q.1*q.2) := by fun_prop
  have k := Integrable.mul_bdd (c := 1) m cq.aestronglyMeasurable (.of_forall fun q => abs_cos_le_one _)
  have sw := integral_integral_swap (μ := half) (ν := half)
    (f := fun z t => ray z*f t*cos (s*z*t)) k
  have e1 (z : ℝ) : ray z*∫ t in Set.Ioi (0:ℝ), f t*cos (s*z*t) = ∫ t, ray z*f t*cos (s*z*t) ∂half := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun t => by simp only; ring)
  have e2 (t : ℝ) : f t*gam (s*t) = ∫ z, ray z*f t*cos (s*z*t) ∂half := by
    rw [gam,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by simp only; rw [show s*t*z = s*z*t by ring]; ring)
  simp only [e1,e2]
  exact sw.symm

lemma ray_exp (c : ℝ) (k : ℕ) :
    ∫ z in Set.Ioi (0:ℝ), z^k*(ray z*exp (-(c*z^2/2))) = hm (1+c) (k+1) := by
  unfold hm
  congr 1; ext z
  rw [ray,show -((1+c)*z^2/2) = -(z^2/2)+-(c*z^2/2) by ring,exp_add]; ring

lemma ray_exp_int {c : ℝ} (hc : 0 < 1+c) (k : ℕ) :
    IntegrableOn (fun z => z^k*(ray z*exp (-(c*z^2/2)))) (Set.Ioi 0) := by
  refine (pow_int hc (k+1)).congr (.of_forall fun z => ?_)
  simp only
  rw [ray,show -((1+c)*z^2/2) = -(z^2/2)+-(c*z^2/2) by ring,exp_add]; ring

lemma hm3 {c : ℝ} (hc : 0 < c) : hm c 1 = 1/c ∧ hm c 3 = 2/c^2 ∧ hm c 5 = 8/c^3 := by
  have a := hm_one hc
  have b := hm_step hc 1
  have d := hm_step hc 3
  norm_num at b d
  have b' : hm c 3 = 2/c^2 := by
    rw [a] at b; field_simp at b ⊢; linarith
  refine ⟨a,b',?_⟩
  rw [b'] at d; field_simp at d ⊢; linarith

lemma gam_zero (s : ℝ) : ∫ t in Set.Ioi (0:ℝ), exp (-(t^2/2))*gam (s*t) = √(π/2)*(1/(1+s^2)) := by
  have hc : 0 < 1+s^2 := by positivity
  rw [gam_swap (by simpa using gi 0)]
  have e (z : ℝ) : ray z*∫ t in Set.Ioi (0:ℝ), exp (-(t^2/2))*cos (s*z*t) =
      √(π/2)*(z^0*(ray z*exp (-(s^2*z^2/2)))) := by
    rw [gauss_cos,mul_pow]; ring
  simp only [e]
  rw [integral_const_mul,ray_exp,hm_one hc]

lemma gam_two (hl : 0 < l) : ∫ t in Set.Ioi (0:ℝ), t^2*exp (-(t^2/2))*gam (√l*t) =
    √(π/2)*(1/(1+l)*(2*(1/(1+l))-1)) := by
  have hc : 0 < 1+l := by linarith
  obtain ⟨a,b,-⟩ := hm3 hc
  rw [gam_swap (gi 2)]
  have e (z : ℝ) : ray z*∫ t in Set.Ioi (0:ℝ), t^2*exp (-(t^2/2))*cos (√l*z*t) =
      √(π/2)*(z^0*(ray z*exp (-(l*z^2/2)))-l*(z^2*(ray z*exp (-(l*z^2/2))))) := by
    rw [cos_two,mul_pow,sq_sqrt hl.le]; ring
  simp only [e]
  rw [integral_const_mul,integral_sub (ray_exp_int hc 0) ((ray_exp_int hc 2).const_mul l),
    integral_const_mul,ray_exp,ray_exp,a,b]
  field_simp; ring

lemma gam_four (hl : 0 < l) : ∫ t in Set.Ioi (0:ℝ), t^4*exp (-(t^2/2))*gam (√l*t) =
    √(π/2)*(1/(1+l)*(-1-4*(1/(1+l))+8*(1/(1+l))^2)) := by
  have hc : 0 < 1+l := by linarith
  obtain ⟨a,b,d⟩ := hm3 hc
  rw [gam_swap (gi 4)]
  have e (z : ℝ) : ray z*∫ t in Set.Ioi (0:ℝ), t^4*exp (-(t^2/2))*cos (√l*z*t) =
      √(π/2)*(3*(z^0*(ray z*exp (-(l*z^2/2))))-6*l*(z^2*(ray z*exp (-(l*z^2/2))))+
        l^2*(z^4*(ray z*exp (-(l*z^2/2))))) := by
    have q : √l^4 = l^2 := by rw [show √l^4 = (√l^2)^2 by ring,sq_sqrt hl.le]
    rw [cos_four,mul_pow,mul_pow,sq_sqrt hl.le,q]; ring
  simp only [e]
  have i0 := (ray_exp_int hc 0).const_mul 3
  have i2 := (ray_exp_int hc 2).const_mul (6*l)
  have i4 := (ray_exp_int hc 4).const_mul (l^2)
  rw [integral_const_mul,integral_add (isub i0 i2) i4,integral_sub i0 i2,
    integral_const_mul,integral_const_mul,integral_const_mul,ray_exp,ray_exp,ray_exp,a,b,d]
  field_simp; ring

end Every.Need
