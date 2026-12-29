import Band.Need.Quad
import Band.Need.Product
import Band.Need.LineCube

/-! # The test function and its weighted spectral sum as an integral over the quadrant -/
noncomputable section
namespace Every.Need
open Every Every.Noise Real Finset MeasureTheory
variable {n : ℕ} {v : Fin n → ℝ} {f g : Cube n → ℝ} {r ρ l : ℝ}

def psi (l y : ℝ) := 2/π*∫ t in Set.Ioi (0:ℝ), exp (-(l*t^2/2))*(sin (t*y)/t)

lemma psi_int (hl : 0 < l) (y : ℝ) :
    IntegrableOn (fun t => exp (-(l*t^2/2))*(sin (t*y)/t)) (Set.Ioi 0) := by
  refine ((pow_int hl 0).const_mul |y|).mono' (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht' : (0:ℝ) < t := ht
  rw [norm_mul,norm_of_nonneg (exp_pos _).le,norm_div,norm_of_nonneg ht'.le,norm_eq_abs,pow_zero,
    one_mul,mul_comm |y|]
  gcongr
  rw [div_le_iff₀ ht']
  refine abs_sin_le_abs.trans_eq ?_
  rw [abs_mul,abs_of_pos ht',mul_comm]

/-- The weighted spectral sum of psi. -/
def DD (ρ l : ℝ) (v : Fin n → ℝ) := ∑ A, ρ^A.card*coeff (fun x => psi l (lin v x)) A^2

/-! ## Cauchy's inequality -/

lemma parseval (f g : Cube n → ℝ) : Ex (fun x => f x*g x) = ∑ A, coeff f A*coeff g A := by
  have e (x : Cube n) : f x*g x = ∑ A : Finset (Fin n), f x*walsh A x*coeff g A := by
    conv_lhs => rw [← Every.Line.inversion g x]
    rw [mul_sum]; exact sum_congr rfl fun A _ => by ring
  rw [Ex_congr e,Ex_sum univ (fun A x => f x*walsh A x*coeff g A)]
  exact sum_congr rfl fun A _ => Ex_mul_right _ _

lemma cauchy (hr : 0 < r) (f g : Cube n → ℝ) :
    Ex (fun x => f x*g x)^2 ≤ stab r f*∑ A, (1/r)^A.card*coeff g A^2 := by
  rw [parseval]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun A _ => by positivity)
    (fun A _ => by positivity) (fun A _ => le_of_eq ?_)
  rw [mul_mul_mul_comm,← mul_pow,mul_one_div_cancel hr.ne',one_pow]; ring

/-- The form, for any function in place of `psi`. -/
theorem test (hr : 0 < r) (hf : ∀ x, |f x| ≤ 1) (c : ℝ) {p : ℝ → ℝ}
    (h0 : 0 ≤ c*Ex (fun x => f x*lin v x)-Ex (fun x => |c*lin v x-p (lin v x)|)) :
    (c*Ex (fun x => f x*lin v x)-Ex (fun x => |c*lin v x-p (lin v x)|))^2 ≤
      stab r f*∑ A, (1/r)^A.card*coeff (fun x => p (lin v x)) A^2 := by
  refine (pow_le_pow_left₀ h0 ?_ 2).trans (cauchy hr f _)
  rw [← Ex_mul_left,← Ex_sub]
  refine Ex_mono fun x => ?_
  have h1 : f x*(c*lin v x-p (lin v x)) ≤ |c*lin v x-p (lin v x)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf x)
  linarith

/-! ## The coefficients of sin(s U) -/

def CA (v : Fin n → ℝ) (A : Finset (Fin n)) (s : ℝ) :=
  (∏ i ∈ A, sin (s*v i))*∏ i ∈ univ \ A, cos (s*v i)

lemma cexp_sum (v : Fin n → ℝ) (A : Finset (Fin n)) (s : ℝ) :
    ∑ x : Cube n, Complex.exp ((s*lin v x:ℝ)*Complex.I)*(walsh A x:ℝ) =
      2^n*(Complex.I^A.card*(CA v A s:ℝ)) := by
  have e (x : Cube n) : Complex.exp ((s*lin v x:ℝ)*Complex.I)*(walsh A x:ℝ) =
      ∏ i, (Complex.exp ((s*v i*sg (x i):ℝ)*Complex.I)*(if i ∈ A then (sg (x i):ℂ) else 1)) := by
    rw [prod_mul_distrib,← Complex.exp_sum,prod_ite_mem,univ_inter]
    congr 1
    · congr 1
      rw [← sum_mul]; congr 1
      rw [lin,mul_sum]; push_cast
      exact sum_congr rfl fun i _ => by ring
    · unfold walsh; push_cast; rfl
  rw [sum_congr rfl fun x _ => e x]
  have p := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun i b => Complex.exp ((s*v i*sg b:ℝ)*Complex.I)*(if i ∈ A then (sg b:ℂ) else 1))
  rw [Fintype.piFinset_univ] at p
  rw [← p]
  have k (i : Fin n) : ∑ b : Bool, Complex.exp ((s*v i*sg b:ℝ)*Complex.I)*
      (if i ∈ A then (sg b:ℂ) else 1) =
      2*(if i ∈ A then Complex.I*(sin (s*v i):ℝ) else (cos (s*v i):ℝ)) := by
    rw [Fintype.sum_bool]
    simp only [sg,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg]
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
    push_cast
    split_ifs <;> ring
  rw [prod_congr rfl fun i _ => k i,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_ite]
  congr 1
  rw [prod_mul_distrib,prod_const]
  have e1 : univ.filter (fun i => i ∈ A) = A := by ext i; simp
  have e2 : univ.filter (fun i => i ∉ A) = univ \ A := by ext i; simp
  rw [e1,e2]; unfold CA; push_cast; ring

lemma coeff_sin (v : Fin n → ℝ) (A : Finset (Fin n)) (s : ℝ) :
    coeff (fun x => sin (s*lin v x)) A = (Complex.I^A.card).im*CA v A s := by
  have h := congrArg Complex.im (cexp_sum v A s)
  rw [Complex.im_sum] at h
  have e (x : Cube n) : (Complex.exp ((s*lin v x:ℝ)*Complex.I)*(walsh A x:ℝ)).im =
      sin (s*lin v x)*walsh A x := by rw [Complex.im_mul_ofReal,Complex.exp_ofReal_mul_I_im]
  rw [sum_congr rfl fun x _ => e x,show (2:ℂ)^n = ((2^n:ℝ):ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul,Complex.im_mul_ofReal] at h
  unfold coeff Ex
  rw [h]; field_simp

lemma im_sq (k : ℕ) : (Complex.I^k).im^2 = (1-(-1)^k)/2 := by
  rcases Nat.even_or_odd k with ⟨m,h⟩|⟨m,h⟩
  · rw [h,← two_mul,pow_mul,pow_mul,Complex.I_sq,neg_one_sq,one_pow,
      show ((-1:ℂ))^m = (((-1)^m:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_im]; norm_num
  · have e : Complex.I^(2*m+1) = (((-1)^m:ℝ):ℂ)*Complex.I := by
      rw [pow_succ,pow_mul,Complex.I_sq]; push_cast; rfl
    have o : ((-1:ℝ))^(2*m+1) = -1 := by rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
    rw [h,e,Complex.im_ofReal_mul,Complex.I_im,mul_one,o,← pow_mul,mul_comm m 2,pow_mul,
      neg_one_sq,one_pow]
    norm_num

theorem gram (ρ : ℝ) (v : Fin n → ℝ) (s t : ℝ) :
    ∑ A, ρ^A.card*(coeff (fun x => sin (s*lin v x)) A*coeff (fun x => sin (t*lin v x)) A) =
      (Pp ρ v s t-Pm ρ v s t)/2 := by
  have h (c : ℝ) : ∏ i, (c*(sin (s*v i)*sin (t*v i))+cos (s*v i)*cos (t*v i)) =
      ∑ A : Finset (Fin n), c^A.card*(CA v A s*CA v A t) := by
    rw [prod_add,powerset_univ]
    refine sum_congr rfl fun A _ => ?_
    unfold CA
    rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const]; ring
  have e1 : Pp ρ v s t = ∑ A : Finset (Fin n), ρ^A.card*(CA v A s*CA v A t) := by
    rw [← h]; exact prod_congr rfl fun i _ => by unfold fp; ring
  have e2 : Pm ρ v s t = ∑ A : Finset (Fin n), (-ρ)^A.card*(CA v A s*CA v A t) := by
    rw [← h]; exact prod_congr rfl fun i _ => by unfold fm; ring
  rw [e1,e2,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [coeff_sin,coeff_sin,neg_pow]
  linear_combination ρ^A.card*(CA v A s*CA v A t)*im_sq A.card

/-! ## The integral -/

lemma coeff_psi (hl : 0 < l) (v : Fin n → ℝ) (A : Finset (Fin n)) :
    Integrable (fun t => exp (-(l*t^2/2))/t*coeff (fun x => sin (t*lin v x)) A) half ∧
    coeff (fun x => psi l (lin v x)) A =
      2/π*∫ t, exp (-(l*t^2/2))/t*coeff (fun x => sin (t*lin v x)) A ∂half := by
  have e (t : ℝ) : exp (-(l*t^2/2))/t*coeff (fun x => sin (t*lin v x)) A =
      ∑ x : Cube n, walsh A x/2^n*(exp (-(l*t^2/2))*(sin (t*lin v x)/t)) := by
    rw [coeff,Ex,sum_div,mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [e]
  have hi (x : Cube n) := (psi_int hl (lin v x)).const_mul (walsh A x/2^n)
  refine ⟨integrable_finsetSum _ fun x _ => hi x,?_⟩
  unfold half
  rw [integral_finsetSum _ fun x _ => hi x,mul_sum,coeff,Ex,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_const_mul]; unfold psi; ring

theorem form (hl : 0 < l) (ρ : ℝ) (v : Fin n → ℝ) :
    Has (fun s t => exp (-(l*(s^2+t^2)/2))*((Pp ρ v s t-Pm ρ v s t)/2/(s*t)))
      (DD ρ l v/(2/π)^2) := by
  set φ := fun (A : Finset (Fin n)) (t : ℝ) =>
    exp (-(l*t^2/2))/t*coeff (fun x => sin (t*lin v x)) A with hφ
  have hi (A : Finset (Fin n)) : Integrable (φ A) half := (coeff_psi hl v A).1
  have e (s t : ℝ) : exp (-(l*(s^2+t^2)/2))*((Pp ρ v s t-Pm ρ v s t)/2/(s*t)) =
      ∑ A : Finset (Fin n), ρ^A.card*(φ A s*φ A t) := by
    rw [← gram,sum_div,mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [show -(l*(s^2+t^2)/2) = -(l*s^2/2)+-(l*t^2/2) by ring,exp_add]
    simp only [hφ]
    ring
  have hp (A : Finset (Fin n)) := ((hi A).mul_prod (hi A)).const_mul (ρ^A.card)
  simp only [Has,e]
  refine ⟨integrable_finsetSum _ fun A _ => hp A,?_⟩
  have hs := integral_finsetSum (μ := quad) univ fun A _ => hp A
  refine hs.trans ?_
  rw [DD,sum_div]
  refine sum_congr rfl fun A _ => ?_
  have h2 : coeff (fun x => psi l (lin v x)) A = 2/π*∫ t, φ A t ∂half := (coeff_psi hl v A).2
  rw [integral_const_mul,h2]
  have := integral_prod_mul (μ := half) (ν := half) (φ A) (φ A)
  rw [show quad = half.prod half from rfl,this]
  field_simp

end Every.Need
