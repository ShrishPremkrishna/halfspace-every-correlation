import Below.Nine.Walk

/-! # The mean `E(u) = E |Z|` of a Poisson number of signs, concave in `u`, with its partial sums and its integral over one period -/
namespace Every.Nine
open Real Finset MeasureTheory Filter Topology
noncomputable section

theorem expS (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- `E |Z|`, `Z` a sum of a Poisson number (mean `u`) of signs. -/
def mE (u : ℝ) : ℝ := 2 / π * ∫ z in Set.Ioi (0 : ℝ), (1 - exp (-(u * (1 - cos z)))) / z ^ 2

theorem mE_integrable {u : ℝ} (hu : 0 ≤ u) : IntegrableOn (fun z : ℝ => (1 - exp (-(u * (1 - cos z)))) / z ^ 2) (Set.Ioi 0) := by
  have h := (walk_int 0).1.const_mul u
  refine Integrable.mono' h (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_))
  have hc : 0 ≤ u * (1 - cos z) := mul_nonneg hu (by linarith [cos_le_one z])
  have h1 : exp (-(u * (1 - cos z))) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg z)), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg z)
  have := add_one_le_exp (-(u * (1 - cos z)))
  norm_num; linarith

theorem mE_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ mE u := by
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun z _ => div_nonneg ?_ (sq_nonneg z))
  have hc : 0 ≤ u * (1 - cos z) := mul_nonneg hu (by linarith [cos_le_one z])
  linarith [exp_le_one_iff.2 (show -(u * (1 - cos z)) ≤ 0 by linarith)]

theorem mE_concave {u v l m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l) (hm : 0 ≤ m) (h : l + m = 1) : l * mE u + m * mE v ≤ mE (l * u + m * v) := by
  have i1 := (mE_integrable hu).const_mul l
  have i2 := (mE_integrable hv).const_mul m
  have e := integral_add i1 i2
  rw [integral_const_mul, integral_const_mul] at e
  have e2 : l * mE u + m * mE v = 2 / π * ∫ z in Set.Ioi (0 : ℝ), (l * ((1 - exp (-(u * (1 - cos z)))) / z ^ 2) + m * ((1 - exp (-(v * (1 - cos z)))) / z ^ 2)) := by
    rw [e, mE, mE]; ring
  rw [e2, mE]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (i1.add i2) (mE_integrable (by positivity)) measurableSet_Ioi fun z _ => ?_) (by positivity)
  have c := convexOn_exp.2 (Set.mem_univ (-(u * (1 - cos z)))) (Set.mem_univ (-(v * (1 - cos z)))) hl hm h
  simp only [smul_eq_mul] at c
  rw [show l * -(u * (1 - cos z)) + m * -(v * (1 - cos z)) = -((l * u + m * v) * (1 - cos z)) by ring] at c
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg z)
  linarith

/-- A partial sum. -/
def pS (N : ℕ) (u : ℝ) : ℝ := exp (-u) * (u * ∑ k ∈ range N, u ^ k / (k.factorial : ℝ) * (wk k + wk (k + 1)))

theorem mE_ge (N : ℕ) {u : ℝ} (hu : 0 ≤ u) : pS N u ≤ mE u := by
  have i : ∀ k ∈ range N, IntegrableOn (fun z : ℝ => exp (-u) * (u ^ (k + 1) / ((k + 1).factorial : ℝ)) * ((1 - cos z ^ (k + 1)) / z ^ 2)) (Set.Ioi 0) := fun k _ => (walk_int k).1.const_mul _
  have e : pS N u = 2 / π * ∫ z in Set.Ioi (0 : ℝ), ∑ k ∈ range N, exp (-u) * (u ^ (k + 1) / ((k + 1).factorial : ℝ)) * ((1 - cos z ^ (k + 1)) / z ^ 2) := by
    rw [integral_finsetSum _ i, mul_sum, pS, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, mul_left_comm (2 / π), (walk_int k).2, Nat.factorial_succ]; push_cast; field_simp; ring
  rw [e, mE]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_finsetSum _ i) (mE_integrable hu) measurableSet_Ioi fun z _ => ?_) (by positivity)
  have h1 := (expS u).sub (expS (u * cos z))
  have h2 := sum_le_hasSum (range (N + 1)) (fun k _ => ?_) h1
  · rw [sum_range_succ'] at h2
    simp only [pow_zero, sub_self, add_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-u)).le
    have h4 : exp (-u) * (exp u - exp (u * cos z)) = 1 - exp (-(u * (1 - cos z))) := by
      rw [mul_sub, ← exp_add, ← exp_add, neg_add_cancel, exp_zero]; congr 2; ring
    rw [h4] at h3
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h3 (sq_nonneg z))
    rw [mul_sum, sum_div]; exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  · rw [← sub_div]
    refine div_nonneg ?_ (by positivity)
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left (show cos z ^ k ≤ 1 from (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one z))) (pow_nonneg hu k)
    linarith

/-- The integral over one period. -/
theorem mE_period {u : ℝ} (hu : 0 ≤ u) : u / π * ∫ z in (0 : ℝ)..π, (1 + cos z) * exp (-(u * (1 - cos z))) ≤ mE u := by
  have e : ∀ N, pS N u = u / π * ∫ z in (0 : ℝ)..π, exp (-u) * ((1 + cos z) * ∑ k ∈ range N, (u * cos z) ^ k / (k.factorial : ℝ)) := fun N => by
    have i : ∀ k : ℕ, IntervalIntegrable (fun z : ℝ => cos z ^ k) volume 0 π := fun k => (by fun_prop : Continuous fun z : ℝ => cos z ^ k).intervalIntegrable _ _
    have e1 : ∀ z : ℝ, exp (-u) * ((1 + cos z) * ∑ k ∈ range N, (u * cos z) ^ k / (k.factorial : ℝ)) = ∑ k ∈ range N, exp (-u) * (u ^ k / (k.factorial : ℝ)) * (cos z ^ k + cos z ^ (k + 1)) := fun z => by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
    simp only [e1]
    rw [intervalIntegral.integral_finsetSum fun k _ => ((i k).add (i (k + 1))).const_mul _, pS, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i k) (i (k + 1)), wk, wk]; ring
  have l : Tendsto (fun N => pS N u) atTop (𝓝 (u / π * ∫ z in (0 : ℝ)..π, (1 + cos z) * exp (-(u * (1 - cos z))))) := by
    simp only [e]
    refine Tendsto.const_mul _ (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2) (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => Eventually.of_forall fun z _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun z _ => ?_))
    · exact (by fun_prop : Continuous fun z : ℝ => exp (-u) * ((1 + cos z) * ∑ k ∈ range N, (u * cos z) ^ k / (k.factorial : ℝ))).aestronglyMeasurable
    · have c := abs_le.1 (abs_cos_le_one z)
      have s : |∑ k ∈ range N, (u * cos z) ^ k / (k.factorial : ℝ)| ≤ exp u := by
        refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k _ => ?_) (sum_le_exp_of_nonneg hu N))
        rw [abs_div, abs_pow, abs_mul, abs_of_nonneg hu, abs_of_pos (show (0 : ℝ) < (k.factorial : ℝ) by positivity)]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
        exact mul_le_of_le_one_right hu (abs_cos_le_one z)
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (show 0 ≤ 1 + cos z by linarith)]
      calc _ ≤ exp (-u) * (2 * exp u) := by gcongr; linarith
        _ = 2 * (exp (-u) * exp u) := by ring
        _ = 2 := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
    · have h := (expS (u * cos z)).tendsto_sum_nat
      have h2 := (h.const_mul (1 + cos z)).const_mul (exp (-u))
      have e3 : exp (-u) * ((1 + cos z) * exp (u * cos z)) = (1 + cos z) * exp (-(u * (1 - cos z))) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
      rwa [e3] at h2
  exact le_of_tendsto' l fun N => mE_ge N hu
end
end Every.Nine
