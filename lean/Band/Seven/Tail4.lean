import Band.Seven.Six
import Band.Seven.Rest

/-! # The far part divided by `t⁴, t⁶, t⁸` -/
namespace Every.Band
open Real Finset MeasureTheory Filter Topology Every.Erasure Every.Analytic
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem gauss_tail (R : ℝ) : IntegrableOn (fun t => t * exp (-(t ^ 2 / 2))) (Set.Ioi R) ∧ ∫ t in Set.Ioi R, t * exp (-(t ^ 2 / 2)) = exp (-(R ^ 2 / 2)) := by
  have i : Integrable fun t : ℝ => t * exp (-(t ^ 2 / 2)) := by
    have := integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine this.congr (Eventually.of_forall fun t => ?_); simp only; congr 2; ring
  refine ⟨i.integrableOn, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => -exp (-(t ^ 2 / 2))) (f' := fun t => t * exp (-(t ^ 2 / 2))) (a := R) (m := 0)
    (by fun_prop) (fun t _ => ?_) i.integrableOn ?_
  · rw [h]; ring
  · have hq : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_; push_cast; ring
    refine hq.exp.neg.congr_deriv ?_; ring
  · rw [← neg_zero]
    refine (tendsto_exp_atBot.comp ?_).neg
    exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num))

/-- The bound of the far part, divided by `D`. -/
def tauM (M : ℝ) : ℝ := (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * M))) / √M + √(π / 2) / 45 * (1 + 28.4 * M / π ^ 2)

theorem tauM_eq {M : ℝ} : 2 / π * tauM M = k0 * Jm M := by
  have h1 : 2 / π * √(π / 2) = k0 := Wide.K_root
  have h2 : k0 ^ 2 = 2 / π := k0_sq
  unfold tauM Jm
  linear_combination (1 / 45 * (1 + 28.4 * M / π ^ 2)) * h1 - ((2 / π) ^ 5 * exp (-(π ^ 2 / (8 * M))) / √M) * h2

theorem zero_mono {m M : ℝ} (hm : 0 < m) (h : m ^ 2 ≤ M) (hM : M ≤ 2) : exp (-(π ^ 2 / (8 * m ^ 2))) / m ≤ exp (-(π ^ 2 / (8 * M))) / √M := by
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) h
  have sM := sqrt_pos.2 M0
  obtain ⟨x, hx⟩ : ∃ x, x = √M / m := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have hx2 : M = x ^ 2 * m ^ 2 := by rw [hx, div_pow, sq_sqrt M0.le]; field_simp
  have x1 : 1 ≤ x ^ 2 := by rw [hx, div_pow, sq_sqrt M0.le, one_le_div (by positivity)]; exact h
  have h1 : x ≤ exp (π ^ 2 / (8 * m ^ 2) - π ^ 2 / (8 * M)) := by
    have h2 : x ≤ (x ^ 2 - 1) / 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
    refine h2.trans ((add_one_le_exp _).trans (exp_le_exp.2 ?_))
    have e : π ^ 2 / (8 * m ^ 2) - π ^ 2 / (8 * M) = π ^ 2 * (x ^ 2 - 1) / (8 * M) := by
      rw [hx2]; field_simp
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 x1) (show 0 ≤ π ^ 2 * 2 - 8 * M by nlinarith [pi_gt_three])]
  rw [div_le_div_iff₀ hm sM]
  have e2 : √M = x * m := by rw [hx]; field_simp
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(π ^ 2 / (8 * m ^ 2)))).le
  rw [← exp_add, show -(π ^ 2 / (8 * m ^ 2)) + (π ^ 2 / (8 * m ^ 2) - π ^ 2 / (8 * M)) = -(π ^ 2 / (8 * M)) by ring] at h3
  nlinarith [mul_le_mul_of_nonneg_right h3 hm.le]

theorem Tl_meas (m : ℝ) (v : Fin n → ℝ) : Measurable (Tl m v) := by
  unfold Tl
  exact (Finset.measurable_sum _ fun i _ => (bump_meas |v i|).const_mul _).indicator measurableSet_Ioi

set_option maxHeartbeats 1000000 in
/-- `m` is the largest of the `|v i|`. -/
theorem Tl_int (hv : ∑ i, v i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) (hj : ∃ i, |v i| = m) {M : ℝ} (hM : m ^ 2 ≤ M) (hM2 : M ≤ 2) :
    IntegrableOn (fun t => Tl m v t / t ^ 4) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, Tl m v t / t ^ 4 ≤ tauM M * ∑ i, v i ^ 6 := by
  have hp := pi_pos
  set R := π / (2 * m) with hR
  have R0 : 0 < R := by positivity
  -- one coordinate
  have one : ∀ i, IntegrableOn (fun t => v i ^ 2 * (bump |v i| t / t ^ 4)) (Set.Ioi R) ∧
      ∫ t in Set.Ioi R, v i ^ 2 * (bump |v i| t / t ^ 4) ≤ v i ^ 2 * (exp (-(R ^ 2 / 2)) / R ^ 5) + √(π / 2) / 45 * (1 + 28.4 * m ^ 2 / π ^ 2) * v i ^ 6 := fun i => by
    by_cases h0 : v i = 0
    · simp [h0]
    have w0 : 0 < |v i| := abs_pos.2 h0
    have i1 := bump_four_int |v i| R0
    refine ⟨i1.const_mul _, ?_⟩
    have hle : R ≤ π / (2 * |v i|) := by rw [hR]; exact div_le_div_of_nonneg_left hp.le (by positivity) (by linarith [h i])
    have i2 := bump_four_int |v i| (show 0 < π / (2 * |v i|) by positivity)
    have g := gauss_tail R
    have i3 : IntegrableOn (fun t => 1 / R ^ 5 * (t * exp (-(t ^ 2 / 2))) + (Set.Ioi (π / (2 * |v i|))).indicator (fun t => bump |v i| t / t ^ 4) t) (Set.Ioi R) :=
      (g.1.const_mul _).add (i2.integrable_indicator measurableSet_Ioi).integrableOn
    have key : ∫ t in Set.Ioi R, bump |v i| t / t ^ 4 ≤ exp (-(R ^ 2 / 2)) / R ^ 5 + √(π / 2) * |v i| ^ 4 / 45 * (1 + 28.4 * |v i| ^ 2 / π ^ 2) := by
      refine (setIntegral_mono_on i1 i3 measurableSet_Ioi fun t ht => ?_).trans ?_
      · have ht : R < t := ht
        have t0 : 0 < t := R0.trans ht
        have h1 := bump_split w0 t0
        have h2 : exp (-t ^ 2 / 2) / t ^ 4 ≤ 1 / R ^ 5 * (t * exp (-(t ^ 2 / 2))) := by
          rw [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          have : R ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ R0.le ht.le 5
          nlinarith [mul_le_mul_of_nonneg_left this (exp_pos (-(t ^ 2 / 2))).le]
        have h3 : (Set.Ioi (π / (2 * |v i|))).indicator (fun t => bump |v i| t / t ^ 4) t = farb |v i| t / t ^ 4 := by
          unfold farb; by_cases hh : t ∈ Set.Ioi (π / (2 * |v i|))
          · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]
          · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, zero_div]
        rw [h3]
        have := div_le_div_of_nonneg_right h1 (show 0 ≤ t ^ 4 by positivity)
        rw [add_div] at this; linarith
      · rw [integral_add (g.1.const_mul _) (i2.integrable_indicator measurableSet_Ioi).integrableOn, integral_const_mul, g.2,
          setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hle)]
        have := bump_far4 w0
        rw [one_div_mul_eq_div]; linarith
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [Even.pow_abs (by decide), sq_abs]
    have : 28.4 * v i ^ 2 / π ^ 2 ≤ 28.4 * m ^ 2 / π ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      rw [sq_abs] at this; gcongr
    calc _ = √(π / 2) / 45 * (1 + 28.4 * v i ^ 2 / π ^ 2) * v i ^ 6 := by ring
      _ ≤ _ := by gcongr
  have e : (fun t => Tl m v t / t ^ 4) = (Set.Ioi R).indicator fun t => ∑ i, v i ^ 2 * (bump |v i| t / t ^ 4) := by
    funext t; unfold Tl
    by_cases hh : t ∈ Set.Ioi R
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, zero_div]
  have hs : IntegrableOn (fun t => ∑ i, v i ^ 2 * (bump |v i| t / t ^ 4)) (Set.Ioi R) := integrable_finsetSum _ fun i _ => (one i).1
  rw [e]
  refine ⟨(hs.integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi R0.le), integral_finsetSum _ fun i _ => (one i).1]
  refine (Finset.sum_le_sum fun i _ => (one i).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul, ← Finset.mul_sum]
  have D6 : m ^ 6 ≤ ∑ i, v i ^ 6 := by
    obtain ⟨j, hj⟩ := hj
    rw [← hj, Even.pow_abs (by decide)]
    exact Finset.single_le_sum (f := fun i => v i ^ 6) (fun i _ => by positivity) (Finset.mem_univ j)
  have D0 : 0 ≤ ∑ i, v i ^ 6 := (by positivity : 0 ≤ m ^ 6).trans D6
  have z1 : exp (-(R ^ 2 / 2)) / R ^ 5 = (2 / π) ^ 5 * (exp (-(π ^ 2 / (8 * m ^ 2))) / m) * m ^ 6 := by
    have : R ^ 2 / 2 = π ^ 2 / (8 * m ^ 2) := by rw [hR]; field_simp; norm_num
    rw [this, hR]; field_simp
  have z2 := zero_mono hm hM hM2
  have z3 : exp (-(R ^ 2 / 2)) / R ^ 5 ≤ (2 / π) ^ 5 * (exp (-(π ^ 2 / (8 * M))) / √M) * ∑ i, v i ^ 6 := by
    rw [z1]; exact mul_le_mul (mul_le_mul_of_nonneg_left z2 (by positivity)) D6 (by positivity) (by positivity)
  have z4 : √(π / 2) / 45 * (1 + 28.4 * m ^ 2 / π ^ 2) ≤ √(π / 2) / 45 * (1 + 28.4 * M / π ^ 2) := by gcongr
  have z5 := mul_le_mul_of_nonneg_right z4 D0
  unfold tauM
  rw [add_mul, mul_div_assoc ((2 / π) ^ 5)]; linarith

/-- With two more powers in the denominator. -/
theorem Tl_int2 {m : ℝ} (hm : 0 < m) {M : ℝ} (hM : m ^ 2 ≤ M) {k : ℕ} {c : ℝ}
    (h : IntegrableOn (fun t => Tl m v t / t ^ k) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, Tl m v t / t ^ k ≤ c) :
    IntegrableOn (fun t => Tl m v t / t ^ (k + 2)) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, Tl m v t / t ^ (k + 2) ≤ Wm7 M * c := by
  have hp := pi_pos
  have pt : ∀ t ∈ Set.Ioi (0 : ℝ), Tl m v t / t ^ (k + 2) ≤ Wm7 M * (Tl m v t / t ^ k) := fun t ht => by
    have ht : 0 < t := ht
    by_cases hh : t ∈ Set.Ioi (π / (2 * m))
    · have h1 : π / (2 * m) < t := hh
      have h2 : 1 / t ^ 2 ≤ Wm7 M := by
        have h3 : (π / (2 * m)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
        refine (one_div_le_one_div_of_le (by positivity) h3).trans ?_
        rw [show 1 / (π / (2 * m)) ^ 2 = 4 * m ^ 2 / π ^ 2 by field_simp; norm_num, Wm7]; gcongr
      have := mul_le_mul_of_nonneg_right h2 (div_nonneg (Tl_nonneg m v t) (pow_nonneg ht.le k))
      refine le_trans (le_of_eq ?_) this
      rw [pow_add]; field_simp
    · have : Tl m v t = 0 := by unfold Tl; exact Set.indicator_of_notMem hh _
      rw [this]; simp
  have i : IntegrableOn (fun t => Tl m v t / t ^ (k + 2)) (Set.Ioi 0) := by
    refine Integrable.mono' (h.1.const_mul (Wm7 M)) (((Tl_meas m v).div (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg (Tl_nonneg m v t) (pow_nonneg (le_of_lt ht) _))]; exact pt t ht
  refine ⟨i, (setIntegral_mono_on i (h.1.const_mul _) measurableSet_Ioi pt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by have := (sq_nonneg m).trans hM; unfold Wm7; positivity)

end
end Every.Band
