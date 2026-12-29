import Band.Fifteen.Cubic
import Band.Fifteen.Scalar
import Wide.Mean
import Wide.Signed.Taylor

/-! # The products behind the coefficients of degree three of `ψ(U)` -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem exp_neg_up {w : ℝ} (hw : 0 ≤ w) : exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hw
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have p : 0 ≤ 1 - w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h p, pow_nonneg hw 4]
theorem exp_neg_low {w : ℝ} (hw : 0 ≤ w) : 1 - w + w ^ 2 / 2 - w ^ 3 / 6 ≤ exp (-w) := by
  have h := mono_ge (f := fun w => exp (-w) - (1 - w + w ^ 2 / 2 - w ^ 3 / 6)) (f' := fun w => 1 - w + w ^ 2 / 2 - exp (-w)) (fun x => by
    refine (((hasDerivAt_neg x).exp).sub (((((hasDerivAt_id' x).const_sub 1)).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv ?_
    push_cast; ring) (fun x hx => by linarith [exp_neg_up hx]) le_rfl hw
  norm_num at h; linarith

/-- One selected factor. -/
theorem sinc_two {x : ℝ} (h : |x| ≤ π / 2) : 1 ≤ exp (x ^ 2 / 2) * sinc x ∧ exp (x ^ 2 / 2) * sinc x ≤ exp (x ^ 2 / 3) := by
  have key : ∀ x : ℝ, 0 < x → x ≤ π / 2 → exp (-(x ^ 2 / 2)) ≤ sinc x ∧ sinc x ≤ exp (-(x ^ 2 / 6)) := fun x hx h => by
    have h2 : x ^ 2 ≤ 2.5 := by nlinarith [pi_lt_d2]
    rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx, div_le_iff₀ hx]
    have t1 := (taylor 1).2 x hx.le
    have t2 := (taylor 2).2 x hx.le
    norm_num [Sp, sum_range_succ, Nat.factorial] at t1 t2
    have e1 := exp_neg_up (show 0 ≤ x ^ 2 / 2 by positivity)
    have e2 := exp_neg_low (show 0 ≤ x ^ 2 / 6 by positivity)
    constructor
    · refine (mul_le_mul_of_nonneg_right e1 hx.le).trans ?_
      nlinarith [mul_nonneg (pow_pos hx 3).le (sub_nonneg.2 h2)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right e2 hx.le)
      nlinarith [mul_nonneg (pow_pos hx 5).le (sub_nonneg.2 h2)]
  have key2 : exp (-(x ^ 2 / 2)) ≤ sinc x ∧ sinc x ≤ exp (-(x ^ 2 / 6)) := by
    rcases eq_or_ne x 0 with h0 | h0
    · simp [h0]
    · have := key |x| (abs_pos.2 h0) h
      rw [sq_abs] at this
      rcases abs_choice x with h1 | h1 <;> rw [h1] at this
      · exact this
      · rwa [sinc_neg] at this
  have p := exp_pos (x ^ 2 / 2)
  constructor
  · have := mul_le_mul_of_nonneg_left key2.1 p.le
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  · refine (mul_le_mul_of_nonneg_left key2.2 p.le).trans_eq ?_
    rw [← exp_add]; congr 1; ring

/-- One factor that is not selected. -/
theorem cos_two {x : ℝ} (h : |x| ≤ π / 2) : 0 ≤ exp (x ^ 2 / 2) * cos x ∧ exp (x ^ 2 / 2) * cos x ≤ 1 ∧ 1 - 0.17 * x ^ 4 ≤ exp (x ^ 2 / 2) * cos x := by
  have p := exp_pos (x ^ 2 / 2)
  have c := cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 h).1 (abs_le.1 h).2
  have e : ∀ y, exp (x ^ 2 / 2) * (exp (-x ^ 2 / 2) * y) = y := fun y => by rw [← mul_assoc, ← exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, exp_zero, one_mul]
  refine ⟨mul_nonneg p.le c, ?_, ?_⟩
  · have h1 : cos x ≤ exp (-x ^ 2 / 2) * 1 := by
      rw [mul_one]
      refine (cos_le_quartic' h).trans (exp_le_exp.2 ?_)
      have : 0 ≤ x ^ 4 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left h1 p.le).trans_eq (e 1)
  · refine le_trans ?_ ((e _).symm.le.trans (mul_le_mul_of_nonneg_left (cos_low' h) p.le))
    have h2 : x ^ 2 ≤ 2.4675 := by
      rw [← sq_abs]
      have h3 : |x| ≤ 1.5708 := h.trans (by linarith [pi_lt_d4])
      refine (pow_le_pow_left₀ (abs_nonneg x) h3 2).trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ x ^ 4 by positivity)]

/-- `CA` with the powers of `t` taken out. -/
theorem CA_eq (v : Fin n → ℝ) (A : Finset (Fin n)) (t : ℝ) :
    Every.Need.CA v A t = t ^ A.card * (∏ i ∈ A, v i) * ((∏ i ∈ A, sinc (t * v i)) * ∏ i ∈ univ \ A, cos (t * v i)) := by
  rw [Every.Need.CA]
  have : ∏ i ∈ A, sin (t * v i) = t ^ A.card * (∏ i ∈ A, v i) * ∏ i ∈ A, sinc (t * v i) := by
    rw [← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      by_cases h : t * v i = 0
      · simp [h]
      · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  rw [this]; ring

/-- The product near zero, `q = ∑_A v_i^2`. -/
theorem prod_three (hv : ∑ i, v i ^ 2 = 1) (A : Finset (Fin n)) {t : ℝ} (h : ∀ i, |t * v i| ≤ π / 2) :
    |1 - exp (t ^ 2 / 2) * ((∏ i ∈ A, sinc (t * v i)) * ∏ i ∈ univ \ A, cos (t * v i))| ≤ (exp (t ^ 2 * (∑ i ∈ A, v i ^ 2) / 3) - 1) + 0.17 * t ^ 4 * B4 v := by
  have e : exp (t ^ 2 / 2) * ((∏ i ∈ A, sinc (t * v i)) * ∏ i ∈ univ \ A, cos (t * v i)) =
      (∏ i ∈ A, exp ((t * v i) ^ 2 / 2) * sinc (t * v i)) * ∏ i ∈ univ \ A, exp ((t * v i) ^ 2 / 2) * cos (t * v i) := by
    rw [prod_mul_distrib, prod_mul_distrib, ← exp_sum, ← exp_sum]
    have : exp (t ^ 2 / 2) = exp (∑ i ∈ A, (t * v i) ^ 2 / 2) * exp (∑ i ∈ univ \ A, (t * v i) ^ 2 / 2) := by
      rw [← exp_add, add_comm, sum_sdiff (subset_univ A)]; congr 1
      simp only [mul_pow, mul_div_right_comm]; rw [← mul_sum, hv, mul_one]
    rw [this]; ring
  rw [e]
  set S := ∏ i ∈ A, exp ((t * v i) ^ 2 / 2) * sinc (t * v i)
  set P := ∏ i ∈ univ \ A, exp ((t * v i) ^ 2 / 2) * cos (t * v i)
  have s1 : 1 ≤ S := by
    have := prod_le_prod₀ (s := A) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun i _ => (sinc_two (h i)).1
    rwa [prod_const_one] at this
  have s2 : S ≤ exp (t ^ 2 * (∑ i ∈ A, v i ^ 2) / 3) := by
    refine (prod_le_prod₀ (fun i _ => zero_le_one.trans (sinc_two (h i)).1) fun i _ => (sinc_two (h i)).2).trans_eq ?_
    rw [← exp_sum]; congr 1
    rw [mul_sum, sum_div]; exact sum_congr rfl fun i _ => by ring
  have p1 : P ≤ 1 := prod_le_one₀ (fun i _ => (cos_two (h i)).1) fun i _ => (cos_two (h i)).2.1
  have p0 : 0 ≤ P := prod_nonneg fun i _ => (cos_two (h i)).1
  have p2 : 1 - P ≤ 0.17 * t ^ 4 * B4 v := by
    have h4 := abs_prod_sub_prod (univ \ A) (fun i => exp ((t * v i) ^ 2 / 2) * cos (t * v i)) (fun _ => 1)
      (fun i => abs_le.2 ⟨by linarith [(cos_two (h i)).1], (cos_two (h i)).2.1⟩) (fun _ => by simp)
    rw [prod_const_one, abs_sub_comm] at h4
    refine (le_abs_self _).trans (h4.trans ?_)
    rw [B4, mul_sum]
    refine (sum_le_sum fun i _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ A)) fun i _ _ => by positivity)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [(cos_two (h i)).2.1])]
    have := (cos_two (h i)).2.2
    rw [mul_pow] at this; linarith
  have q0 : 0 ≤ 0.17 * t ^ 4 * B4 v := by have := B4_nonneg v; positivity
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Convexity of the exponential on `[0, 3M]`. -/
theorem exp_chord {t q M : ℝ} (hM : 0 < M) (h0 : 0 ≤ q) (h1 : q ≤ 3 * M) : exp (t ^ 2 * q / 3) - 1 ≤ (exp (t ^ 2 * M) - 1) * (q / (3 * M)) := by
  have w1 : q / (3 * M) ≤ 1 := (div_le_one (by positivity)).2 h1
  have c : exp ((1 - q / (3 * M)) • 0 + (q / (3 * M)) • (t ^ 2 * M)) ≤ (1 - q / (3 * M)) • exp 0 + (q / (3 * M)) • exp (t ^ 2 * M) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at c
  rw [show q / (3 * M) * (t ^ 2 * M) = t ^ 2 * q / 3 by field_simp] at c
  linarith

/-- The triangle inequality for finite sums of squares and an integral. -/
theorem sq_sum_int {ι : Type*} (s : Finset ι) {g : ℝ → ℝ} {φ : ι → ℝ → ℝ} {μ : Measure ℝ} (hg : Integrable g μ) (g0 : ∀ᵐ t ∂μ, 0 ≤ g t)
    (hi : ∀ i ∈ s, Integrable (fun t => g t * φ i t) μ) (h : ∀ t, ∑ i ∈ s, φ i t ^ 2 ≤ 1) : ∑ i ∈ s, (∫ t, g t * φ i t ∂μ) ^ 2 ≤ (∫ t, g t ∂μ) ^ 2 := by
  set c := fun i => ∫ t, g t * φ i t ∂μ
  set S := ∑ i ∈ s, c i ^ 2
  have S0 : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have G0 : 0 ≤ ∫ t, g t ∂μ := integral_nonneg_of_ae g0
  have e : S = ∫ t, ∑ i ∈ s, c i * (g t * φ i t) ∂μ := by
    rw [integral_finsetSum _ fun i hi' => (hi i hi').const_mul _]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul, sq]
  have h1 : S ≤ √S * ∫ t, g t ∂μ := by
    rw [← integral_const_mul]
    refine e.le.trans (integral_mono_ae (integrable_finsetSum _ fun i hi' => (hi i hi').const_mul _) (hg.const_mul _) (g0.mono fun t ht => ?_))
    have h2 : ∑ i ∈ s, c i * φ i t ≤ √S := by
      refine le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      exact mul_le_of_le_one_right S0 (h t)
    calc _ = g t * ∑ i ∈ s, c i * φ i t := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ g t * √S := mul_le_mul_of_nonneg_left h2 ht
      _ = _ := mul_comm _ _
  have h3 : √S ≤ ∫ t, g t ∂μ := by
    rcases (sqrt_nonneg S).eq_or_lt with h4 | h4
    · rw [← h4]; exact G0
    · refine le_of_mul_le_mul_left ?_ h4
      rwa [mul_self_sqrt S0]
  rw [← sq_sqrt S0]; exact pow_le_pow_left₀ (sqrt_nonneg _) h3 2

theorem CA_sq (v : Fin n → ℝ) (t : ℝ) : (∑ A : Finset (Fin n) with A.card = 3, Every.Need.CA v A t ^ 2) ≤ 1 := by
  have h : ∑ A, coeff (fun x => sin (t * lin v x)) A ^ 2 ≤ 1 := energy_le_one fun x => abs_sin_le_one _
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset (fun A : Finset (Fin n) => A.card = 3) univ) fun _ _ _ => sq_nonneg _).trans h)
  refine (sum_congr rfl fun A hA => ?_).le
  rw [Every.Need.coeff_sin, (mem_filter.1 hA).2, mul_pow, Every.Need.im_sq]; norm_num

end
end Every.Band
