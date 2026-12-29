import Mathlib

/-! # Half-line Gaussian moments, also with cosh and sinh -/
noncomputable section
namespace Every.Need
open Real MeasureTheory Set Filter Topology
variable {b c : ℝ}

lemma iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x+g x) μ := hf.add hg
lemma isub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x-g x) μ := hf.sub hg

lemma parts {F F' : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (F' x) x) (h1 : IntegrableOn F' (Ioi 0))
    (h0 : IntegrableOn F (Ioi 0)) : ∫ t in Ioi (0:ℝ), F' t = -F 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => hd x) h1
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => hd x) h1 h0)
  rw [h,zero_sub]

lemma pow_int (hc : 0 < c) (k : ℕ) : IntegrableOn (fun t : ℝ => t^k*exp (-(c*t^2/2))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := c/2) (by positivity) (s := k)
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast]
  congr 2; ring

def hm (c : ℝ) (k : ℕ) := ∫ t in Ioi (0:ℝ), t^k*exp (-(c*t^2/2))

lemma dgauss (c x : ℝ) : HasDerivAt (fun t => exp (-(c*t^2/2))) (-(c*x)*exp (-(c*x^2/2))) x := by
  refine ((((hasDerivAt_pow 2 x).const_mul c).div_const 2).neg.exp).congr_deriv ?_
  norm_num; ring

lemma hm_zero (hc : 0 < c) : hm c 0 = √(π/2)/√c := by
  have h := integral_gaussian_Ioi (c/2)
  have e : hm c 0 = ∫ t in Ioi (0:ℝ), exp (-(c/2)*t^2) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [pow_zero,one_mul]; congr 1; ring
  rw [e,h,← sqrt_div (by positivity),div_eq_iff two_ne_zero]
  rw [show π/(c/2) = π/2/c*2^2 by field_simp,sqrt_mul (by positivity),
    sqrt_sq (by norm_num)]

lemma hm_one (hc : 0 < c) : hm c 1 = 1/c := by
  have h := parts (F := fun t => exp (-(c*t^2/2))) (dgauss c)
    (((pow_int hc 1).const_mul (-c)).congr (.of_forall fun t => by simp only [pow_one]; ring))
    (by simpa using pow_int hc 0)
  have e : ∫ t in Ioi (0:ℝ), -(c*t)*exp (-(c*t^2/2)) = -c*hm c 1 := by
    rw [hm,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [pow_one]; ring
  rw [e] at h
  norm_num at h
  field_simp; linarith

lemma hm_step (hc : 0 < c) (k : ℕ) : c*hm c (k+2) = (k+1)*hm c k := by
  have h := parts (F := fun t => t^(k+1)*exp (-(c*t^2/2)))
    (F' := fun t => (k+1)*(t^k*exp (-(c*t^2/2)))-c*(t^(k+2)*exp (-(c*t^2/2))))
    (fun x => by
      refine ((hasDerivAt_pow (k+1) x).mul (dgauss c x)).congr_deriv ?_
      push_cast; ring)
    (isub ((pow_int hc k).const_mul _) ((pow_int hc (k+2)).const_mul _)) (pow_int hc (k+1))
  rw [integral_sub ((pow_int hc k).const_mul _) ((pow_int hc (k+2)).const_mul _),
    integral_const_mul,integral_const_mul] at h
  simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,zero_pow,zero_mul,neg_zero] at h
  unfold hm; linarith

lemma hm_nonneg (c : ℝ) (k : ℕ) : 0 ≤ hm c k :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : (0:ℝ) < t := ht
    positivity

lemma cosh_gauss_le (hc : 0 < c) (s : ℝ) :
    exp (|b*s|)*exp (-(c*s^2/2)) ≤ exp (b^2/c)*exp (-(c/2*s^2/2)) := by
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have h : 0 ≤ (|b| *2-c*|s|)^2/(4*c) := by positivity
  have e : (|b| *2-c*|s|)^2/(4*c) = b^2/c-|b*s| +c*s^2/4 := by
    rw [abs_mul,← sq_abs b,← sq_abs s]; field_simp; ring
  rw [e] at h; linarith

lemma ch_int (hc : 0 < c) (b : ℝ) (k : ℕ) :
    IntegrableOn (fun s => s^k*cosh (b*s)*exp (-(c*s^2/2))) (Ioi 0) := by
  refine ((pow_int (c := c/2) (by positivity) k).const_mul (exp (b^2/c))).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs => ?_))
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hs' : (0:ℝ) < s := hs
  rw [norm_of_nonneg (by have := cosh_pos (b*s); positivity)]
  have h : cosh (b*s) ≤ exp |b*s| := by
    rw [← cosh_abs,cosh_eq]
    have := exp_le_exp.mpr (show -|b*s| ≤ |b*s| by linarith [abs_nonneg (b*s)])
    linarith
  calc _ ≤ s^k*(exp |b*s| *exp (-(c*s^2/2))) := by rw [mul_assoc]; gcongr
    _ ≤ s^k*(exp (b^2/c)*exp (-(c/2*s^2/2))) := mul_le_mul_of_nonneg_left (cosh_gauss_le hc s) (by positivity)
    _ = _ := by ring

lemma sh_int (hc : 0 < c) (b : ℝ) (k : ℕ) :
    IntegrableOn (fun s => s^k*sinh (b*s)*exp (-(c*s^2/2))) (Ioi 0) := by
  refine (ch_int hc b k).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs => ?_))
  have hs' : (0:ℝ) < s := hs
  rw [norm_mul,norm_mul,norm_of_nonneg (by positivity : 0 ≤ s^k),norm_of_nonneg (exp_pos _).le,
    norm_eq_abs]
  gcongr
  rw [abs_le]
  constructor
  · rw [cosh_eq,sinh_eq]; linarith [exp_pos (b*s)]
  · exact (sinh_lt_cosh _).le

def ch (c b : ℝ) (k : ℕ) := ∫ s in Ioi (0:ℝ), s^k*cosh (b*s)*exp (-(c*s^2/2))
def sh (c b : ℝ) (k : ℕ) := ∫ s in Ioi (0:ℝ), s^k*sinh (b*s)*exp (-(c*s^2/2))

lemma tilt (hc : 0 < c) (b : ℝ) :
    Integrable (fun s : ℝ => exp (b*s)*exp (-(c*s^2/2))) ∧
    ∫ s : ℝ, exp (b*s)*exp (-(c*s^2/2)) = √(π/2)/√c*2*exp (b^2/(2*c)) := by
  have e (s : ℝ) : exp (b*s)*exp (-(c*s^2/2)) = exp (b^2/(2*c))*exp (-(c/2)*(s-b/c)^2) := by
    rw [← exp_add,← exp_add]; congr 1; field_simp; ring
  simp only [e]
  have hi := (integrable_exp_neg_mul_sq (b := c/2) (by positivity)).comp_sub_right (b/c)
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self (fun s => exp (-(c/2)*s^2)) (b/c),
    integral_gaussian,← sqrt_div (by positivity),
    show π/(c/2) = π/2/c*2^2 by field_simp,sqrt_mul (by positivity),
    sqrt_sq (by norm_num)]
  ring

lemma ch_zero (hc : 0 < c) (b : ℝ) : ch c b 0 = √(π/2)/√c*exp (b^2/(2*c)) := by
  have h1 := tilt hc b
  have h2 := tilt hc (-b)
  have h := integral_comp_abs (f := fun s => cosh (b*s)*exp (-(c*s^2/2)))
  have e (s : ℝ) : cosh (b*|s|)*exp (-(c*|s|^2/2)) =
      (exp (b*s)*exp (-(c*s^2/2))+exp (-b*s)*exp (-(c*s^2/2)))/2 := by
    rw [sq_abs,show cosh (b*|s|) = cosh (b*s) by
      rcases abs_choice s with h|h <;> rw [h]; rw [mul_neg,cosh_neg],cosh_eq,neg_mul]
    ring
  simp only [e] at h
  rw [integral_div,integral_add h1.1 h2.1,h1.2,h2.2,neg_sq] at h
  unfold ch
  simp only [pow_zero,one_mul]
  linarith

lemma dcosh (b x : ℝ) : HasDerivAt (fun s => cosh (b*s)) (b*sinh (b*x)) x := by
  have := ((hasDerivAt_id x).const_mul b).cosh
  simpa [mul_comm] using this
lemma dsinh (b x : ℝ) : HasDerivAt (fun s => sinh (b*s)) (b*cosh (b*x)) x := by
  have := ((hasDerivAt_id x).const_mul b).sinh
  simpa [mul_comm] using this

lemma sh_one (hc : 0 < c) (b : ℝ) : c*sh c b 1 = b*ch c b 0 := by
  have i1 := (ch_int hc b 0).const_mul b
  have i2 := (sh_int hc b 1).const_mul c
  have h := parts (F := fun s => sinh (b*s)*exp (-(c*s^2/2)))
    (F' := fun s => b*(s^0*cosh (b*s)*exp (-(c*s^2/2)))-c*(s^1*sinh (b*s)*exp (-(c*s^2/2))))
    (fun x => by
      refine ((dsinh b x).mul (dgauss c x)).congr_deriv ?_
      ring) (isub i1 i2) (by simpa using sh_int hc b 0)
  rw [integral_sub i1 i2,integral_const_mul,integral_const_mul] at h
  simp only [mul_zero,sinh_zero,zero_mul,neg_zero] at h
  unfold sh ch; linarith

lemma sh_step (hc : 0 < c) (b : ℝ) (k : ℕ) :
    c*sh c b (k+2) = (k+1)*sh c b k+b*ch c b (k+1) := by
  have i0 := (sh_int hc b k).const_mul ((k:ℝ)+1)
  have i1 := (ch_int hc b (k+1)).const_mul b
  have i2 := (sh_int hc b (k+2)).const_mul c
  have h := parts (F := fun s => s^(k+1)*sinh (b*s)*exp (-(c*s^2/2)))
    (F' := fun s => (k+1)*(s^k*sinh (b*s)*exp (-(c*s^2/2)))+
      b*(s^(k+1)*cosh (b*s)*exp (-(c*s^2/2)))-c*(s^(k+2)*sinh (b*s)*exp (-(c*s^2/2))))
    (fun x => by
      refine (((hasDerivAt_pow (k+1) x).mul (dsinh b x)).mul (dgauss c x)).congr_deriv ?_
      push_cast; simp only [Pi.mul_apply]; ring) (isub (iadd i0 i1) i2) (sh_int hc b (k+1))
  rw [integral_sub (iadd i0 i1) i2,integral_add i0 i1,integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  simp only [mul_zero,sinh_zero,zero_mul,neg_zero] at h
  unfold sh ch; linarith

lemma ch_step (hc : 0 < c) (b : ℝ) (k : ℕ) :
    c*ch c b (k+2) = (k+1)*ch c b k+b*sh c b (k+1) := by
  have i0 := (ch_int hc b k).const_mul ((k:ℝ)+1)
  have i1 := (sh_int hc b (k+1)).const_mul b
  have i2 := (ch_int hc b (k+2)).const_mul c
  have h := parts (F := fun s => s^(k+1)*cosh (b*s)*exp (-(c*s^2/2)))
    (F' := fun s => (k+1)*(s^k*cosh (b*s)*exp (-(c*s^2/2)))+
      b*(s^(k+1)*sinh (b*s)*exp (-(c*s^2/2)))-c*(s^(k+2)*cosh (b*s)*exp (-(c*s^2/2))))
    (fun x => by
      refine (((hasDerivAt_pow (k+1) x).mul (dcosh b x)).mul (dgauss c x)).congr_deriv ?_
      push_cast; simp only [Pi.mul_apply]; ring) (isub (iadd i0 i1) i2) (ch_int hc b (k+1))
  rw [integral_sub (iadd i0 i1) i2,integral_add i0 i1,integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,zero_pow,zero_mul,neg_zero] at h
  unfold sh ch; linarith

end Every.Need
