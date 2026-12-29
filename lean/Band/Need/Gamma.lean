import Band.Need.Gauss

/-! # The cosine transform γ of the density z exp(-z²/2) and its size -/
noncomputable section
namespace Every.Need
open Real MeasureTheory Set Filter Topology
variable {τ c : ℝ}

def ray (z : ℝ) := z*exp (-(z^2/2))
def gam (τ : ℝ) := ∫ z in Ioi (0:ℝ), ray z*cos (τ*z)

lemma ray_pow (k : ℕ) : IntegrableOn (fun z => z^k*ray z) (Ioi 0) := by
  refine (pow_int one_pos (k+1)).congr (.of_forall fun z => ?_)
  simp only [ray,one_mul]; ring

lemma ray_mom (k : ℕ) : ∫ z in Ioi (0:ℝ), z^k*ray z = hm 1 (k+1) := by
  unfold hm; congr 1; ext z; simp only [ray,one_mul]; ring

lemma ray_int : IntegrableOn ray (Ioi 0) := by simpa using ray_pow 0
lemma ray_one : ∫ z in Ioi (0:ℝ), ray z = 1 := by
  have := ray_mom 0
  simpa [hm_one] using this
@[fun_prop] lemma ray_cont : Continuous ray := by unfold ray; fun_prop

lemma ray_mul {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ z, |f z| ≤ 1) :
    IntegrableOn (fun z => ray z*f z) (Ioi 0) :=
  Integrable.mul_bdd (c := 1) ray_int hf.aestronglyMeasurable (.of_forall fun z => hb z)

lemma gam_int (τ : ℝ) : IntegrableOn (fun z => ray z*cos (τ*z)) (Ioi 0) :=
  ray_mul (by fun_prop) fun z => abs_cos_le_one _

lemma ray_nonneg {z : ℝ} (hz : z ∈ Ioi (0:ℝ)) : 0 ≤ ray z := mul_nonneg (le_of_lt hz) (exp_pos _).le

lemma gam_one (τ : ℝ) : |gam τ| ≤ 1 := by
  rw [← ray_one,gam,← norm_eq_abs]
  refine norm_integral_le_of_norm_le ray_int ((ae_restrict_iff' measurableSet_Ioi).mpr
    (.of_forall fun z hz => ?_))
  rw [norm_mul,norm_of_nonneg (ray_nonneg hz)]
  exact mul_le_of_le_one_right (ray_nonneg hz) (abs_cos_le_one _)

@[fun_prop] lemma gam_cont : Continuous gam := by
  refine continuous_of_dominated (F := fun τ z => ray z*cos (τ*z)) (bound := ray)
    (fun τ => (by fun_prop : Continuous _).aestronglyMeasurable) (fun τ => ?_) ray_int
    (.of_forall fun z => by fun_prop)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z hz => ?_)
  rw [norm_mul,norm_of_nonneg (ray_nonneg hz)]
  exact mul_le_of_le_one_right (ray_nonneg hz) (abs_cos_le_one _)

lemma hm1 : hm 1 1 = 1 ∧ hm 1 3 = 2 ∧ hm 1 5 = 8 ∧ hm 1 7 = 48 ∧ hm 1 9 = 384 := by
  have a := hm_one one_pos
  have b := hm_step one_pos 1
  have c := hm_step one_pos 3
  have d := hm_step one_pos 5
  have e := hm_step one_pos 7
  norm_num at a b c d e
  rw [a] at b; norm_num at b; rw [b] at c; norm_num at c; rw [c] at d; norm_num at d
  rw [d] at e; norm_num at e
  exact ⟨a,b,c,d,e⟩

/-- Four integrations by parts at once. -/
lemma gam_parts (τ : ℝ) :
    τ^4*gam τ = (∫ z in Ioi (0:ℝ), (z^4-10*z^2+15)*ray z*cos (τ*z))-τ^2-3 := by
  have i1 := (gam_int τ).const_mul (τ^4)
  have c0 (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ z, |f z| ≤ 1) (k : ℕ) :
      IntegrableOn (fun z => z^k*ray z*f z) (Ioi 0) :=
    Integrable.mul_bdd (c := 1) (ray_pow k) hf.aestronglyMeasurable (.of_forall fun z => hb z)
  have cc := c0 (fun z => cos (τ*z)) (by fun_prop) (fun z => abs_cos_le_one _)
  have cs := c0 (fun z => sin (τ*z)) (by fun_prop) (fun z => abs_sin_le_one _)
  have i2 : IntegrableOn (fun z => (z^4-10*z^2+15)*ray z*cos (τ*z)) (Ioi 0) := by
    refine (iadd (isub (cc 4) ((cc 2).const_mul 10)) ((cc 0).const_mul 15)).congr
      (.of_forall fun z => ?_)
    simp only; ring
  have g0 (k : ℕ) := pow_int one_pos k
  have ec (k : ℕ) : IntegrableOn (fun z => z^k*exp (-(1*z^2/2))*cos (τ*z)) (Ioi 0) :=
    Integrable.mul_bdd (c := 1) (g0 k) (by fun_prop : Continuous fun z => cos (τ*z)).aestronglyMeasurable
      (.of_forall fun z => abs_cos_le_one _)
  have es (k : ℕ) : IntegrableOn (fun z => z^k*exp (-(1*z^2/2))*sin (τ*z)) (Ioi 0) :=
    Integrable.mul_bdd (c := 1) (g0 k) (by fun_prop : Continuous fun z => sin (τ*z)).aestronglyMeasurable
      (.of_forall fun z => abs_sin_le_one _)
  have h := parts (F := fun z => (τ^3*z*sin (τ*z)+τ^2*(1-z^2)*cos (τ*z)-τ*(z^3-3*z)*sin (τ*z)+
      (z^4-6*z^2+3)*cos (τ*z))*exp (-(1*z^2/2)))
    (F' := fun z => τ^4*(ray z*cos (τ*z))-(z^4-10*z^2+15)*ray z*cos (τ*z)) (fun z => ?_)
    (isub i1 i2) ?_
  · rw [integral_sub i1 i2,integral_const_mul] at h
    norm_num at h
    unfold gam; linarith
  · have ds : HasDerivAt (fun z => sin (τ*z)) (τ*cos (τ*z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul τ).sin
    have dc : HasDerivAt (fun z => cos (τ*z)) (-(τ*sin (τ*z))) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul τ).cos
    have p2 := hasDerivAt_pow 2 z
    have p3 := hasDerivAt_pow 3 z
    have p4 := hasDerivAt_pow 4 z
    have d1 := ((hasDerivAt_id' z).const_mul (τ^3)).mul ds
    have d2 := ((p2.const_sub 1).const_mul (τ^2)).mul dc
    have d3 := ((p3.sub ((hasDerivAt_id' z).const_mul 3)).const_mul τ).mul ds
    have d4 := ((p4.sub (p2.const_mul 6)).add_const 3).mul dc
    refine ((((d1.add d2).sub d3).add d4).mul (dgauss 1 z)).congr_deriv ?_
    simp only [ray,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,one_mul]
    norm_num; ring
  · refine (iadd (isub (iadd ((es 1).const_mul (τ^3)) ((isub (ec 0) (ec 2)).const_mul (τ^2)))
      ((isub (es 3) ((es 1).const_mul 3)).const_mul τ))
      (iadd (isub (ec 4) ((ec 2).const_mul 6)) ((ec 0).const_mul 3))).congr (.of_forall fun z => ?_)
    simp only; ring

lemma gam_far (h : 0 < τ) : |gam τ| ≤ (τ^2+12.44)/τ^4 := by
  obtain ⟨m1,m3,m5,m7,m9⟩ := hm1
  have r (k : ℕ) := ray_pow k
  have hI : |∫ z in Ioi (0:ℝ), (z^4-10*z^2+15)*ray z*cos (τ*z)| ≤ 9.44 := by
    have i := iadd ((iadd (iadd (isub (isub (r 8) ((r 6).const_mul 20)) ((r 2).const_mul 300))
      ((r 4).const_mul 130)) ((r 0).const_mul 225)).const_mul (1/19)) ((r 0).const_mul 4.75)
    rw [← norm_eq_abs]
    refine (norm_integral_le_of_norm_le i ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun z hz => ?_))).trans ?_
    · rw [norm_mul,norm_mul,norm_of_nonneg (ray_nonneg hz)]
      refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (ray_nonneg hz))
        (abs_cos_le_one _)).trans ?_
      have q : |z^4-10*z^2+15| ≤ (z^4-10*z^2+15)^2/19+4.75 := by
        rw [abs_le]
        constructor
        · linarith [sq_nonneg (z^4-10*z^2+15+9.5)]
        · linarith [sq_nonneg (z^4-10*z^2+15-9.5)]
      refine (mul_le_mul_of_nonneg_right q (ray_nonneg hz)).trans (le_of_eq ?_)
      ring
    · rw [integral_add ((iadd (iadd (isub (isub (r 8) ((r 6).const_mul 20)) ((r 2).const_mul 300))
        ((r 4).const_mul 130)) ((r 0).const_mul 225)).const_mul (1/19)) ((r 0).const_mul 4.75),
        integral_const_mul,integral_add (iadd (isub (isub (r 8) ((r 6).const_mul 20))
          ((r 2).const_mul 300)) ((r 4).const_mul 130)) ((r 0).const_mul 225),
        integral_add (isub (isub (r 8) ((r 6).const_mul 20)) ((r 2).const_mul 300))
          ((r 4).const_mul 130),
        integral_sub (isub (r 8) ((r 6).const_mul 20)) ((r 2).const_mul 300),
        integral_sub (r 8) ((r 6).const_mul 20)]
      simp only [integral_const_mul,ray_mom]
      norm_num [m1,m3,m5,m7,m9]
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show 0 < τ^4 by positivity),← abs_mul,mul_comm,
    gam_parts,abs_le]
  have := abs_le.mp hI
  constructor <;> nlinarith [sq_nonneg τ,this.1,this.2]

end Every.Need
