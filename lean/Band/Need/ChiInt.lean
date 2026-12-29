import Band.Need.Clip
import Cube.Cube

/-! # The distance between a multiple of y and psi: an integral, and its mean over the cube -/
noncomputable section
namespace Every.Need
open Every Every.Noise Real Finset MeasureTheory
variable {n : ℕ} {l y R : ℝ}

lemma roots : √(2/π)*√(π/2) = 1 := by
  rw [← sqrt_mul (by positivity),show 2/π*(π/2) = 1 by field_simp,sqrt_one]

/-- psi as a mean of clipped values. -/
theorem psi_clip (hl : 0 < l) (y : ℝ) :
    psi l y = √(2/π)/√l*∫ z in Set.Ioi (0:ℝ), ray z*clip y (√l*z) := by
  have R0 := sqrt_pos.mpr hl
  have P0 : 0 < √(π/2) := by positivity
  set F : ℝ → ℝ → ℝ := fun z t => ray z*(sin (t*y)*sin (t*(√l*z))/t^2) with hF
  have hi : Integrable (Function.uncurry F) (half.prod half) := by
    have r1 := ray_int
    have r2 := ray_pow 1
    have g1 : Integrable (fun z => (1+|y|)*((1+√l*z)*ray z)) half :=
      ((iadd r1 (r2.const_mul (√l))).const_mul (1+|y|)).congr (.of_forall fun z => by simp only; ring)
    have m := g1.mul_prod min_integrable
    refine m.mono' (by simp only [hF]; fun_prop : Measurable _).aestronglyMeasurable ?_
    rw [half_eq,Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr (.of_forall fun q hq => ?_)
    obtain ⟨z,t⟩ := q
    have hz : (0:ℝ) < z := hq.1
    have ht : (0:ℝ) < t := hq.2
    change |ray z*(sin (t*y)*sin (t*(√l*z))/t^2)| ≤ (1+|y|)*((1+√l*z)*ray z)*(min 1 (t^2)/t^2)
    rw [abs_mul,abs_div,abs_of_nonneg (ray_nonneg hq.1),abs_of_nonneg (sq_nonneg t)]
    have h := sin_min y (√l*z) t
    rw [abs_of_nonneg (show 0 ≤ √l*z by positivity)] at h
    have k := div_le_div_of_nonneg_right h (sq_nonneg t)
    refine (mul_le_mul_of_nonneg_left k (ray_nonneg hq.1)).trans (le_of_eq ?_)
    ring
  have sw := integral_integral_swap (f := F) hi
  have e1 : ∫ z in Set.Ioi (0:ℝ), ray z*clip y (√l*z) = 2/π*∫ z, ∫ t, F z t ∂half ∂half := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hF]
    rw [integral_const_mul,clip_int,half_eq]; ring
  have e2 : ∫ t, ∫ z, F z t ∂half ∂half = √(π/2)*√l*∫ t in Set.Ioi (0:ℝ), exp (-(l*t^2/2))*(sin (t*y)/t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have t0 : t ≠ 0 := (show 0 < t from ht).ne'
    have e (z : ℝ) : F z t = sin (t*y)/t^2*(ray z*sin (t*(√l*z))) := by simp only [hF]; ring
    simp only [e]
    rw [integral_const_mul,half_eq,ray_sin hl]
    field_simp
  rw [e1,sw,e2,psi]
  generalize ∫ t in Set.Ioi (0:ℝ), exp (-(l*t^2/2))*(sin (t*y)/t) = I
  rw [show √(2/π)/√l*(2/π*(√(π/2)*√l*I)) = √(2/π)*√(π/2)*(2/π*I) by field_simp,roots,one_mul]

def mm (l y z t : ℝ) := ray z*((1-cos (t*y))/t^2*cos (t*(√l*z)))

lemma mm_int (l y : ℝ) : Integrable (Function.uncurry (mm l y)) (half.prod half) := by
  have m := Integrable.mul_prod (μ := half) (ν := half) ray_int (one_sub_cos_integrable y)
  have cq : Continuous fun q : ℝ×ℝ => cos (q.2*(√l*q.1)) := by fun_prop
  have k := Integrable.mul_bdd (c := 1) m cq.aestronglyMeasurable
    (.of_forall fun q => abs_cos_le_one _)
  refine k.congr (.of_forall fun q => ?_)
  simp only [Function.uncurry,mm]; ring

lemma mm_left (y : ℝ) {z : ℝ} (hz : z ∈ Set.Ioi (0:ℝ)) :
    ray z*|y-clip y (√l*z)| = 2/π*∫ t, mm l y z t ∂half := by
  have hz' : (0:ℝ) < z := hz
  simp only [mm]
  rw [integral_const_mul,clip_rest (by positivity) y,half_eq]; ring

lemma mm_right (l y t : ℝ) : ∫ z, mm l y z t ∂half = (1-cos (t*y))/t^2*gam (√l*t) := by
  rw [gam,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [mm]
  rw [show t*(√l*z) = √l*t*z by ring]; ring

lemma miss_abs_int (l y : ℝ) : IntegrableOn (fun z => ray z*|y-clip y (√l*z)|) (Set.Ioi 0) := by
  have k : IntegrableOn (fun z => 2/π*∫ t, mm l y z t ∂half) (Set.Ioi 0) :=
    ((mm_int l y).integral_prod_left).const_mul _
  exact k.congr_fun (fun z hz => (mm_left y hz).symm) measurableSet_Ioi

lemma miss_total (l y : ℝ) : ∫ z in Set.Ioi (0:ℝ), ray z*|y-clip y (√l*z)| =
    2/π*∫ t in Set.Ioi (0:ℝ), (1-cos (t*y))/t^2*gam (√l*t) := by
  have e : ∫ z in Set.Ioi (0:ℝ), ray z*|y-clip y (√l*z)| = ∫ z, 2/π*∫ t, mm l y z t ∂half ∂half :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz => mm_left y hz
  rw [e,integral_const_mul,integral_integral_swap (mm_int l y)]
  congr 1
  exact integral_congr_ae (.of_forall fun t => mm_right l y t)

lemma miss_diff (hl : 0 < l) (y : ℝ) :
    √(2/π)/√l*y-psi l y = √(2/π)/√l*∫ z in Set.Ioi (0:ℝ), ray z*(y-clip y (√l*z)) := by
  have cc : Continuous fun z => clip y (√l*z) := by unfold clip; fun_prop
  have i2 : IntegrableOn (fun z => ray z*(y-clip y (√l*z))) (Set.Ioi 0) := by
    refine (miss_abs_int l y).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z hz => ?_))
    rw [norm_mul,norm_of_nonneg (ray_nonneg hz)]; rfl
  have i3 : IntegrableOn (fun z => ray z*clip y (√l*z)) (Set.Ioi 0) :=
    (isub (ray_int.mul_const y) i2).congr (.of_forall fun z => by simp only; ring)
  have s := integral_sub (ray_int.mul_const y) i3
  rw [integral_mul_const,ray_one,one_mul] at s
  rw [psi_clip hl,← mul_sub,← s]
  congr 2; ext z; ring

/-- What psi misses of the linear function. -/
theorem miss (hl : 0 < l) (y : ℝ) :
    |√(2/π)/√l*y-psi l y| ≤
      √(2/π)/√l*(2/π*∫ t in Set.Ioi (0:ℝ), (1-cos (t*y))/t^2*gam (√l*t)) := by
  rw [miss_diff hl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √(2/π)/√l),← miss_total]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (le_of_eq ?_)) (by positivity)
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [abs_mul,abs_of_nonneg (ray_nonneg hz)]

lemma miss_int (y l : ℝ) : IntegrableOn (fun t => (1-cos (t*y))/t^2*gam (√l*t)) (Set.Ioi 0) :=
  Integrable.mul_bdd (c := 1) (one_sub_cos_integrable y)
    (by fun_prop : Continuous fun t => gam (√l*t)).aestronglyMeasurable
    (.of_forall fun t => gam_one _)

/-- Its mean over the cube. -/
theorem miss_mean (hl : 0 < l) (v : Fin n → ℝ) :
    IntegrableOn (fun t => (1-∏ i, cos (t*v i))/t^2*gam (√l*t)) (Set.Ioi 0) ∧
    Ex (fun x => |√(2/π)/√l*lin v x-psi l (lin v x)|) ≤
      √(2/π)/√l*(2/π*∫ t in Set.Ioi (0:ℝ), (1-∏ i, cos (t*v i))/t^2*gam (√l*t)) := by
  have e (t : ℝ) : (1-∏ i, cos (t*v i))/t^2*gam (√l*t) =
      (∑ x : Cube n, (1-cos (t*lin v x))/t^2*gam (√l*t))/2^n := by
    have h : Ex (fun x => 1-cos (t*lin v x)) = 1-∏ i, cos (t*v i) := by
      have h0 := Ex_cos (fun i => t*v i) 0
      have h1 (x : Cube n) : lin (fun i => t*v i) x = t*lin v x := by
        simp only [lin,mul_sum,mul_assoc]
      simp only [add_zero,cos_zero,one_mul,h1] at h0
      rw [Ex_sub,Ex_const,h0]
    rw [← h,Ex,← sum_mul,← sum_div]; ring
  have hi := integrable_finsetSum univ fun (x : Cube n) _ => miss_int (lin v x) l
  simp only [e]
  refine ⟨hi.div_const _,?_⟩
  refine (Ex_mono fun x => miss hl (lin v x)).trans (le_of_eq ?_)
  rw [Ex_mul_left,Ex_mul_left,integral_div]
  have := integral_finsetSum (μ := volume.restrict (Set.Ioi (0:ℝ))) univ
    fun (x : Cube n) _ => miss_int (lin v x) l
  rw [this]; rfl

end Every.Need
