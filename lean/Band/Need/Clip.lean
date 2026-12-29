import Band.Need.Gamma
import Band.Need.Form
import Cube.Fourier1d
import Cube.QFun

/-! # The distance between a multiple of y and psi, as a cosine integral -/
noncomputable section
namespace Every.Need
open Every Every.Noise Real Finset MeasureTheory
variable {n : ℕ} {l y R : ℝ}

def clip (y R : ℝ) := (|y+R|-|y-R|)/2

lemma half_eq : half = volume.restrict (Set.Ioi (0:ℝ)) := rfl

/-- y minus its clipped value, for R ≥ 0. -/
lemma clip_abs (hR : 0 ≤ R) (y : ℝ) : |y-clip y R| = (|y-R|+|y+R|)/2-R := by
  unfold clip
  rcases abs_cases (y+R) with h|h <;> rcases abs_cases (y-R) with k|k <;>
    rw [h.1,k.1] <;> rw [abs_eq (by linarith)]
  · left; ring
  · left; linarith
  · linarith
  · right; ring

lemma osc_int (y R : ℝ) : IntegrableOn (fun t => (1-cos (t*y))/t^2*cos (t*R)) (Set.Ioi 0) :=
  Integrable.mul_bdd (c := 1) (one_sub_cos_integrable y)
    (by fun_prop : Continuous fun t => cos (t*R)).aestronglyMeasurable
    (.of_forall fun t => abs_cos_le_one _)

lemma clip_rest (hR : 0 ≤ R) (y : ℝ) :
    |y-clip y R| = 2/π*∫ t in Set.Ioi (0:ℝ), (1-cos (t*y))/t^2*cos (t*R) := by
  have a := one_sub_cos_integrable (y-R)
  have b := one_sub_cos_integrable (y+R)
  have c := one_sub_cos_integrable R
  have h : ∫ t in Set.Ioi (0:ℝ), (1-cos (t*y))/t^2*cos (t*R) =
      ((∫ t in Set.Ioi (0:ℝ), (1-cos (t*(y-R)))/t^2)+∫ t in Set.Ioi (0:ℝ), (1-cos (t*(y+R)))/t^2)/2-
        ∫ t in Set.Ioi (0:ℝ), (1-cos (t*R))/t^2 := by
    rw [← integral_add a b,← integral_div,← integral_sub ((iadd a b).div_const 2) c]
    congr 1; ext t
    rw [mul_sub,mul_add,cos_sub,cos_add]; ring
  have k := abs_eq_int R
  rw [abs_of_nonneg hR] at k
  rw [clip_abs hR,abs_eq_int (y-R),abs_eq_int (y+R),h]
  linear_combination -k

lemma clip_int (y R : ℝ) :
    clip y R = 2/π*∫ t in Set.Ioi (0:ℝ), sin (t*y)*sin (t*R)/t^2 := by
  have a := one_sub_cos_integrable (y-R)
  have b := one_sub_cos_integrable (y+R)
  have h : ∫ t in Set.Ioi (0:ℝ), sin (t*y)*sin (t*R)/t^2 =
      ((∫ t in Set.Ioi (0:ℝ), (1-cos (t*(y+R)))/t^2)-∫ t in Set.Ioi (0:ℝ), (1-cos (t*(y-R)))/t^2)/2 := by
    rw [← integral_sub b a,← integral_div]
    congr 1; ext t
    rw [mul_sub,mul_add,cos_sub,cos_add]; ring
  rw [clip,abs_eq_int (y-R),abs_eq_int (y+R),h]; ring

/-! ## Averages over z -/

lemma ray_sin (hl : 0 < l) (t : ℝ) :
    ∫ z in Set.Ioi (0:ℝ), ray z*sin (t*(√l*z)) = t*√l*(√(π/2)*exp (-(l*t^2/2))) := by
  set b := t*√l with hb
  have e (z : ℝ) : sin (t*(√l*z)) = sin (b*z) := by rw [hb]; ring_nf
  simp only [e]
  have i1 : IntegrableOn (fun z => ray z*sin (b*z)) (Set.Ioi 0) :=
    ray_mul (by fun_prop) fun z => abs_sin_le_one _
  have g0 : IntegrableOn (fun z => exp (-(1*z^2/2))) (Set.Ioi 0) := by simpa using pow_int one_pos 0
  have i2 : IntegrableOn (fun z => exp (-(1*z^2/2))*cos (b*z)) (Set.Ioi 0) := by
    refine Integrable.mul_bdd (c := 1) g0
      (by fun_prop : Continuous fun z => cos (b*z)).aestronglyMeasurable
      (.of_forall fun z => abs_cos_le_one _)
  have h := parts (F := fun z => exp (-(1*z^2/2))*sin (b*z))
    (F' := fun z => b*(exp (-(1*z^2/2))*cos (b*z))-ray z*sin (b*z)) (fun z => ?_)
    (isub (i2.const_mul b) i1) ?_
  · rw [integral_sub (i2.const_mul b) i1,integral_const_mul] at h
    norm_num at h
    have c := gauss_cos b
    have q : b^2 = l*t^2 := by rw [hb,mul_pow,sq_sqrt hl.le]; ring
    rw [c,q] at h
    linarith
  · have ds : HasDerivAt (fun z => sin (b*z)) (b*cos (b*z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul b).sin
    refine ((dgauss 1 z).mul ds).congr_deriv ?_
    simp only [ray,one_mul]; ring
  · refine Integrable.mul_bdd (c := 1) g0
      (by fun_prop : Continuous fun z => sin (b*z)).aestronglyMeasurable
      (.of_forall fun z => abs_sin_le_one _)
where
  gauss_cos (b : ℝ) : ∫ z in Set.Ioi (0:ℝ), exp (-(z^2/2))*cos (b*z) = √(π/2)*exp (-(b^2/2)) := by
    have h := Every.cos_gauss_int b
    rw [neg_div] at h
    rw [← h]
    congr 1; ext z; rw [mul_comm,mul_comm b,neg_div]

lemma sin_min (a b t : ℝ) : |sin (t*a)*sin (t*b)| ≤ (1+|a|)*(1+|b|)*min 1 (t^2) := by
  have h1 := abs_sin_le_one (t*a)
  have h2 := abs_sin_le_one (t*b)
  have h3 : |sin (t*a)| ≤ |t| *|a| := by rw [← abs_mul]; exact abs_sin_le_abs
  have h4 : |sin (t*b)| ≤ |t| *|b| := by rw [← abs_mul]; exact abs_sin_le_abs
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  rw [abs_mul]
  rcases min_choice 1 (t^2) with h|h <;> rw [h]
  · have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    nlinarith [mul_nonneg a0 b0]
  · have := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    have e : |t| *|a| *(|t| *|b|) = |a| *|b| *t^2 := by rw [← sq_abs t]; ring
    rw [e] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t))
    nlinarith

end Every.Need
