import Band.Dual.Norms.Factors2
import Band.Need.Form
import Common.NormF.Final

/-! # `Coef`: the coefficients of `h_z` on both cubes -/
namespace Every.Band.Dual
open Real Finset Noise MeasureTheory Every.Erasure OP
noncomputable section
variable {n : ℕ} {p z : ℝ}

/-- The mean of a product of complex functions of the single coordinates. -/
theorem mean_prod (p : ℝ) (g : Fin n → Bool → Bool → ℂ) :
    ∑ I : Finset (Fin n), (mu p I : ℂ) * ((∑ x : Cube n, ∏ i, g i (decide (i ∈ I)) (x i)) / 2 ^ n) =
      ∏ i, ((p : ℂ) * ((g i true true + g i true false) / 2) + (1 - p) * ((g i false true + g i false false) / 2)) := by
  have h1 (I : Finset (Fin n)) : (∑ x : Cube n, ∏ i, g i (decide (i ∈ I)) (x i)) / 2 ^ n = ∏ i, ((g i (decide (i ∈ I)) true + g i (decide (i ∈ I)) false) / 2) := by
    have p := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => g i (decide (i ∈ I)) b)
    rw [Fintype.piFinset_univ] at p
    rw [← p, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    simp only [Fintype.sum_bool]
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun I _ => ?_
  rw [h1, mu]; push_cast
  rw [← prod_mul_distrib, ← prod_mul_prod_compl I, compl_eq_univ_sdiff]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [hi]
  · exact prod_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]

theorem EQ_im (p : ℝ) (F : Finset (Fin n) → Cube n → ℂ) : (EQ p fun I x => (F I x).im) = (∑ I : Finset (Fin n), (mu p I : ℂ) * ((∑ x : Cube n, F I x) / 2 ^ n)).im := by
  rw [Complex.im_sum, EQ, EI]
  refine sum_congr rfl fun I _ => ?_
  rw [Complex.im_ofReal_mul, Ex, show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.im_sum]

/-- One coordinate of `e^(i s V) Y_S Z_T`. -/
def cg (p s : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) (i : Fin n) (b c : Bool) : ℂ :=
  Complex.exp (((if b then s * v i * (sg c / √p) else 0 : ℝ) : ℂ) * Complex.I) *
    (((if i ∈ S then (if b then sg c / √p else 0) else 1) * (if i ∈ T then ((if b then 1 else 0) - p) / √(p * (1 - p)) else 1) : ℝ) : ℂ)

theorem cg_prod (p s : ℝ) (v : Fin n → ℝ) (S T I : Finset (Fin n)) (x : Cube n) :
    sin (s * zq p v I x) * (YS p S I x * ZS p T I) = (∏ i, cg p s v S T i (decide (i ∈ I)) (x i)).im := by
  have e : ∏ i, cg p s v S T i (decide (i ∈ I)) (x i) = Complex.exp ((s * zq p v I x : ℝ) * Complex.I) * ((YS p S I x * ZS p T I : ℝ) : ℂ) := by
    have a1 : ∑ i, (if decide (i ∈ I) then s * v i * (sg (x i) / √p) else 0) = s * zq p v I x := by
      rw [zq_eq, mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [Yv]; by_cases h : i ∈ I
      · simp only [h, decide_true, ite_true]; ring
      · simp [h]
    have a2 : ∏ i ∈ S, (if decide (i ∈ I) then sg (x i) / √p else 0) = YS p S I x := prod_congr rfl fun i _ => by simp only [Yv, decide_eq_true_eq]
    have a3 : ∏ i ∈ T, (((if decide (i ∈ I) then 1 else 0) - p) / √(p * (1 - p))) = ZS p T I := prod_congr rfl fun i _ => by simp only [decide_eq_true_eq]
    simp only [cg]
    rw [prod_mul_distrib, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_prod, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, a1, a2, a3]
  rw [e, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]

theorem mul_sinc (u : ℝ) : u * sinc u = sin u := by
  rcases eq_or_ne u 0 with rfl | h
  · simp
  · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]

/-- One factor of `GX`, without the Gaussian, times `s v i` on `S`. -/
def fc (p s : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then √p * sin (s * v i / √p) else if i ∈ T then -(√(p * (1 - p)) * (1 - cos (s * v i / √p))) else 1 - p * (1 - cos (s * v i / √p))

theorem cg_mean (hp : 0 < p) (s : ℝ) (v : Fin n → ℝ) {S T : Finset (Fin n)} (hST : Disjoint S T) (i : Fin n) :
    (p : ℂ) * ((cg p s v S T i true true + cg p s v S T i true false) / 2) + (1 - p) * ((cg p s v S T i false true + cg p s v S T i false false) / 2) =
      (if i ∈ S then Complex.I else 1) * (fc p s v S T i : ℝ) := by
  have hd := sqrt_pos.2 hp
  have a1 : s * v i * (sg true / √p) = s * v i / √p := by simp [sg]; ring
  have a2 : s * v i * (sg false / √p) = -(s * v i / √p) := by simp [sg]; ring
  simp only [cg, fc, a1, a2, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  generalize s * v i / √p = u
  have hq : (p : ℂ) * (1 / (√p : ℝ)) = (√p : ℝ) := by
    rw [mul_one_div, div_eq_iff (by exact_mod_cast hd.ne'), ← Complex.ofReal_mul, mul_self_sqrt hp.le]
  by_cases h : i ∈ S
  · have h' : i ∉ T := fun k => (disjoint_left.1 hST) h k
    simp only [h, h', ite_true, ite_false, sg]; push_cast
    linear_combination Complex.sin u * Complex.I * hq
  · by_cases h' : i ∈ T
    · simp only [h, h', ite_true, ite_false]
      have k : p * ((1 - p) / √(p * (1 - p))) = √(p * (1 - p)) := by rw [← mul_div_assoc, div_sqrt]
      have k' : (p : ℂ) * ((1 - p) / (√(p * (1 - p)) : ℝ)) = (√(p * (1 - p)) : ℝ) := by exact_mod_cast k
      push_cast
      linear_combination (Complex.cos u - 1) * k'
    · simp only [h, h', ite_false]; push_cast; ring

theorem mean_sin (hp : 0 < p) (s : ℝ) (v : Fin n → ℝ) {S T : Finset (Fin n)} (hST : Disjoint S T) :
    (EQ p fun I x => sin (s * zq p v I x) * (YS p S I x * ZS p T I)) = (Complex.I ^ S.card).im * ∏ i, fc p s v S T i := by
  rw [EQ_congr fun I x => cg_prod p s v S T I x, EQ_im, mean_prod p (cg p s v S T), prod_congr rfl fun i _ => cg_mean hp s v hST i,
    prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, ← Complex.ofReal_prod, Complex.im_mul_ofReal]

/-- The product of the factors is `s^|S| ∏ v i · G_S` with the Gaussian taken out. -/
theorem fc_prod (hp : 0 < p) {s : ℝ} (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) (S T : Finset (Fin n)) :
    ∏ i, fc p s v S T i = exp (-(s ^ 2 / 2)) * (s ^ S.card * (∏ i ∈ S, v i) * GX (1 / p) v S T s) := by
  have hd := sqrt_pos.2 hp
  have e1 : exp (-(s ^ 2 / 2)) = ∏ i, exp (-(v i ^ 2 * s ^ 2 / 2)) := by
    rw [← exp_sum, sum_neg_distrib, ← sum_div, ← sum_mul, hv, one_mul]
  have e2 : s ^ S.card * ∏ i ∈ S, v i = ∏ i, if i ∈ S then s * v i else 1 := by rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  rw [e1, e2, GX, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hm : 0 ≤ 1 / p := by positivity
  have r1 : √(1 / p * (v i ^ 2 * s ^ 2)) = |s * v i / √p| := by
    rw [← sqrt_sq_eq_abs]; congr 1; rw [div_pow, sq_sqrt hp.le]; ring
  have c1 : cos √(1 / p * (v i ^ 2 * s ^ 2)) = cos (s * v i / √p) := by rw [r1, cos_abs]
  have c2 : sinc √(1 / p * (v i ^ 2 * s ^ 2)) = sinc (s * v i / √p) := by
    rw [r1]; rcases abs_choice (s * v i / √p) with h | h <;> rw [h]; simp
  have c3 : exp (-(v i ^ 2 * s ^ 2 / 2)) * exp (v i ^ 2 * s ^ 2 / 2) = 1 := by rw [← exp_add]; simp
  rw [fc]
  split_ifs with h h'
  · rw [Tl, c2]
    have : √p * sin (s * v i / √p) = s * v i * sinc (s * v i / √p) := by
      have k : s * v i = √p * (s * v i / √p) := by field_simp
      rw [← mul_sinc (s * v i / √p)]; nth_rw 3 [k]; ring
    rw [this]; linear_combination -(s * v i * sinc (s * v i / √p)) * c3
  · rw [c1, one_div_one_div]; linear_combination √(p * (1 - p)) * (1 - cos (s * v i / √p)) * c3
  · rw [Fl, c1, div_div_eq_mul_div, div_one]; linear_combination -(1 - (1 - cos (s * v i / √p)) * p) * c3

theorem EQ_integral {φ : Finset (Fin n) → Cube n → ℝ → ℝ} {μ : Measure ℝ} (h : ∀ I x, Integrable (φ I x) μ) :
    Integrable (fun t => EQ p fun I x => φ I x t) μ ∧ ∫ t, (EQ p fun I x => φ I x t) ∂μ = EQ p fun I x => ∫ t, φ I x t ∂μ := by
  have e (t : ℝ) : (EQ p fun I x => φ I x t) = ∑ I, ∑ x, mu p I / 2 ^ n * φ I x t := by
    rw [EQ, EI]; exact sum_congr rfl fun I _ => by rw [Ex, ← mul_sum]; ring
  have hi (I : Finset (Fin n)) (x : Cube n) := (h I x).const_mul (mu p I / 2 ^ n)
  simp only [e]
  refine ⟨integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hi I x, ?_⟩
  rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hi I x, EQ, EI]
  refine sum_congr rfl fun I _ => ?_
  rw [integral_finsetSum _ fun x _ => hi I x, Ex, mul_div_assoc', mul_sum, sum_div]
  exact sum_congr rfl fun x _ => by rw [integral_const_mul]; ring

theorem im_odd {k : ℕ} (h : Odd k) : (Complex.I ^ k).im = (-1) ^ ((k - 1) / 2) := by
  obtain ⟨m, rfl⟩ := h
  rw [pow_succ, pow_mul, Complex.I_sq, show ((-1 : ℂ)) ^ m = (((-1) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  congr 1; omega

theorem coef_sp (hp : 0 < p) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (hz : 0 < z) (hz1 : z < 1) {S T : Finset (Fin n)}
    (hS : Odd S.card) (hST : Disjoint S T) : cq p (hs p z v) S T = cof (1 / p) z v S T := by
  have hl : 0 < ell z := by
    rw [ell, one_div, inv_pow, sub_pos, one_lt_inv₀ (by positivity)]; nlinarith
  have hi (I : Finset (Fin n)) (x : Cube n) := ((Every.Need.psi_int hl (zq p v I x)).const_mul (YS p S I x * ZS p T I * (Ko / z)))
  have k := (EQ_integral (p := p) hi).2
  have a : cq p (hs p z v) S T = EQ p fun I x => ∫ t in Set.Ioi (0 : ℝ), YS p S I x * ZS p T I * (Ko / z) * (exp (-(ell z * t ^ 2 / 2)) * (sin (t * zq p v I x) / t)) :=
    EQ_congr fun I x => by rw [integral_const_mul, hs, Every.Band.Dual.hz, psi, Ko]; ring
  rw [a, ← k, cof, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have b : (EQ p fun I x => YS p S I x * ZS p T I * (Ko / z) * (exp (-(ell z * t ^ 2 / 2)) * (sin (t * zq p v I x) / t))) =
      Ko / z * exp (-(ell z * t ^ 2 / 2)) / t * EQ p fun I x => sin (t * zq p v I x) * (YS p S I x * ZS p T I) := by
    rw [← EQ_mul_left]; exact EQ_congr fun I x => by ring
  rw [b, mean_sin hp t v hST, fc_prod hp v hv, im_odd hS]
  have c : exp (-t ^ 2 / (2 * z ^ 2)) = exp (-(ell z * t ^ 2 / 2)) * exp (-(t ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; rw [ell]; field_simp; ring
  have d : t ^ S.card = t ^ (S.card - 1) * t := by rw [← pow_succ]; congr 1; have := hS.pos; omega
  rw [c, d]; field_simp

theorem coef : Coef := by
  intro n v z S T hv hz hz1 hS hST
  refine ⟨?_, fun p hp _ => coef_sp hp hv hz hz1 hS hST⟩
  have k := coef_sp one_pos hv hz hz1 hS (disjoint_empty_right S)
  rw [one_div_one] at k
  rw [← k, cq, EQ, EI_one_eq, coeff]
  refine Ex_congr fun x => ?_
  have a : zq 1 v univ x = lin v x := by rw [zq, sqrt_one, div_one]; congr 1; funext i; simp [restr]
  have b : YS 1 S univ x = walsh S x := by simp [YS, Yv, walsh]
  rw [ho, hs, a, b, ZS, prod_empty, mul_one]

end
end Every.Band.Dual
