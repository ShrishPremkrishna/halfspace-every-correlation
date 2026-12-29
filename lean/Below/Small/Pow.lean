import Below.Copy.Defs

/-! # The power series `F_0`, `T_0`, `C_S`: absolute sums up to a finite order

`nu N p σ = ∑_{i < N} |p_i| σ^i` is submultiplicative. At `σ = 1 / s`, `v_i² ≤ s`, it gives all the bounds on the coefficients of `C_S`. -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
open scoped PowerSeries Nat
noncomputable section
variable {n : ℕ}

def nu (N : ℕ) (p : ℝ⟦X⟧) (σ : ℝ) : ℝ := ∑ i ∈ range N, |PowerSeries.coeff i p| * σ ^ i

theorem nu_nonneg (N : ℕ) (p : ℝ⟦X⟧) {σ : ℝ} (h : 0 ≤ σ) : 0 ≤ nu N p σ := sum_nonneg fun i _ => by positivity

theorem nu_mul (N : ℕ) (p q : ℝ⟦X⟧) {σ : ℝ} (h : 0 ≤ σ) : nu N (p * q) σ ≤ nu N p σ * nu N q σ := by
  have e1 : nu N p σ * nu N q σ = ∑ x ∈ range N ×ˢ range N, |PowerSeries.coeff x.1 p| * |PowerSeries.coeff x.2 q| * σ ^ (x.1 + x.2) := by
    rw [nu, nu, sum_mul_sum, sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [pow_add]; ring
  have e2 : ∀ i ∈ range N, |PowerSeries.coeff i (p * q)| * σ ^ i ≤
      ∑ x ∈ (range N ×ˢ range N) with x.1 + x.2 = i, |PowerSeries.coeff x.1 p| * |PowerSeries.coeff x.2 q| * σ ^ (x.1 + x.2) := fun i hi => by
    have hs : (range N ×ˢ range N).filter (fun x => x.1 + x.2 = i) = antidiagonal i := by
      ext ⟨a, b⟩; have := mem_range.1 hi
      simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]; omega
    rw [hs, PowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans (le_of_eq ?_)
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [abs_mul, HasAntidiagonal.mem_antidiagonal.1 hx]
  refine (sum_le_sum e2).trans ?_
  rw [e1]
  exact sum_fiberwise_le_sum_of_sum_fiber_nonneg fun y _ => sum_nonneg fun x _ => by positivity

theorem nu_one {N : ℕ} (hN : 0 < N) (σ : ℝ) : nu N 1 σ = 1 := by
  rw [nu, sum_eq_single_of_mem 0 (mem_range.2 hN)]
  · simp
  · intro i _ h; rw [PowerSeries.coeff_one, ite_eq_right h]; simp

theorem nu_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ⟦X⟧) {N : ℕ} (hN : 0 < N) {σ : ℝ} (h : 0 ≤ σ) : nu N (∏ i ∈ s, p i) σ ≤ ∏ i ∈ s, nu N (p i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, nu_one hN]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (nu_mul N _ _ h).trans (mul_le_mul_of_nonneg_left ih (nu_nonneg N _ h))

theorem nu_rescale (N : ℕ) (p : ℝ⟦X⟧) {b σ : ℝ} (hb : 0 ≤ b) : nu N (PowerSeries.rescale b p) σ = nu N p (b * σ) := by
  refine sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_rescale, abs_mul, abs_of_nonneg (pow_nonneg hb i), mul_pow]; ring

/-! ## One coordinate -/

theorem cF (i : ℕ) : PowerSeries.coeff i F0s = ∑ j ∈ range (i + 1), (1 / 2 : ℝ) ^ j / (j ! : ℝ) * ((-1) ^ (i - j) / ((2 * (i - j))! : ℝ)) := by
  rw [F0s, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j _ => ?_
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
theorem cT (i : ℕ) : PowerSeries.coeff i T0s = ∑ j ∈ range (i + 1), (1 / 2 : ℝ) ^ j / (j ! : ℝ) * ((-1) ^ (i - j) / ((2 * (i - j) + 1)! : ℝ)) := by
  rw [T0s, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j _ => ?_
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem fac_two (j : ℕ) : 2 ^ j * j ! ≤ (2 * j)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j, pow_succ]
    calc 2 ^ j * 2 * ((j + 1) * j !) = (2 * j + 2) * (2 ^ j * j !) := by ring
      _ ≤ (2 * j + 2) * ((2 * j + 1) * (2 * j)!) := by exact Nat.mul_le_mul_left _ (ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      _ = _ := by ring

theorem half_sum (i : ℕ) (g : ℕ → ℝ) (hg : ∀ j, |g j| ≤ 1 / ((2 * j)! : ℝ)) : |∑ j ∈ range (i + 1), (1 / 2 : ℝ) ^ j / (j ! : ℝ) * g (i - j)| ≤ 1 / (i ! : ℝ) := by
  have h1 : ∀ j ∈ range (i + 1), |(1 / 2 : ℝ) ^ j / (j ! : ℝ) * g (i - j)| ≤ (1 / 2) ^ i / (i ! : ℝ) * (i.choose j : ℝ) := fun j hj => by
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j / (j ! : ℝ))]
    have h2 : 1 / ((2 * (i - j))! : ℝ) ≤ (1 / 2) ^ (i - j) / ((i - j)! : ℝ) := by
      rw [one_div_pow, div_div]; refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast fac_two (i - j)
    refine (mul_le_mul_of_nonneg_left ((hg _).trans h2) (by positivity)).trans (le_of_eq ?_)
    rw [Nat.cast_choose ℝ hj']
    have : (1 / 2 : ℝ) ^ i = (1 / 2) ^ j * (1 / 2) ^ (i - j) := by rw [← pow_add]; congr 1; omega
    have : (i ! : ℝ) ≠ 0 := by positivity
    rw [‹(1 / 2 : ℝ) ^ i = _›]; field_simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans (le_of_eq ?_))
  rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast
  rw [div_mul_eq_mul_div, ← mul_pow]; norm_num

theorem cF_le (i : ℕ) : |PowerSeries.coeff i F0s| ≤ 1 / (i ! : ℝ) := by
  rw [cF]; exact half_sum i (fun j => (-1) ^ j / ((2 * j)! : ℝ)) fun j => by rw [abs_div, abs_pow]; simp
theorem cT_le (i : ℕ) : |PowerSeries.coeff i T0s| ≤ 1 / (i ! : ℝ) := by
  rw [cT]; refine half_sum i (fun j => (-1) ^ j / ((2 * j + 1)! : ℝ)) fun j => ?_
  rw [abs_div, abs_pow]; simp only [abs_neg, abs_one, one_pow, Nat.abs_cast]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))

theorem cF0 : PowerSeries.coeff 0 F0s = 1 := by rw [cF]; norm_num [sum_range_succ, Nat.factorial]
theorem cF1 : PowerSeries.coeff 1 F0s = 0 := by rw [cF]; norm_num [sum_range_succ, Nat.factorial]
theorem cF2 : PowerSeries.coeff 2 F0s = -1 / 12 := by rw [cF]; norm_num [sum_range_succ, Nat.factorial]
theorem cT0 : PowerSeries.coeff 0 T0s = 1 := by rw [cT]; norm_num [sum_range_succ, Nat.factorial]
theorem cT1 : PowerSeries.coeff 1 T0s = 1 / 3 := by rw [cT]; norm_num [sum_range_succ, Nat.factorial]
theorem cT2 : PowerSeries.coeff 2 T0s = 1 / 20 := by rw [cT]; norm_num [sum_range_succ, Nat.factorial]

/-- The tail of the exponential series. -/
theorem fac_tail (M : ℕ) (hM : 1 ≤ M) (N : ℕ) : ∑ i ∈ Ico M N, 1 / (i ! : ℝ) ≤ 2 / (M ! : ℝ) := by
  rcases le_or_gt N M with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity
  have : ∑ i ∈ Ico M N, 1 / (i ! : ℝ) ≤ 2 / (M ! : ℝ) - 2 / (N ! : ℝ) := by
    induction N, h.le using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ico_succ_top hN]
      have h1 : 2 / ((N + 1)! : ℝ) ≤ 1 / (N ! : ℝ) := by
        rw [Nat.factorial_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (2 : ℝ) ≤ N + 1 := by exact_mod_cast (show 2 ≤ N + 1 by omega)
        have h6 : (0 : ℝ) < (N ! : ℝ) := by positivity
        push_cast; nlinarith
      rcases hN.lt_or_eq with h2 | rfl
      · have h4 : 2 / (N ! : ℝ) = 1 / (N ! : ℝ) + 1 / (N ! : ℝ) := by ring
        linarith [ih h2]
      · rw [Ico_self, sum_empty]
        have h4 : 2 / (M ! : ℝ) = 1 / (M ! : ℝ) + 1 / (M ! : ℝ) := by ring
        linarith
  have : (0 : ℝ) ≤ 2 / (N ! : ℝ) := by positivity
  linarith

theorem sF (N : ℕ) : ∑ i ∈ Ico 2 N, |PowerSeries.coeff i F0s| ≤ 0.11 := by
  have h1 : ∑ i ∈ Ico 2 N, |PowerSeries.coeff i F0s| ≤ ∑ i ∈ Ico 2 (max N 8), |PowerSeries.coeff i F0s| :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (le_max_left _ _)) fun _ _ _ => abs_nonneg _
  refine h1.trans ?_
  rw [← sum_Ico_consecutive _ (by norm_num : 2 ≤ 8) (le_max_right N 8)]
  have h2 := (sum_le_sum fun i (_ : i ∈ Ico 8 (max N 8)) => cF_le i).trans (fac_tail 8 (by norm_num) _)
  have h3 : ∑ i ∈ Ico 2 8, |PowerSeries.coeff i F0s| ≤ 0.1093 := by
    simp only [cF]; norm_num [sum_Ico_succ_top, sum_range_succ, Nat.factorial, abs_of_neg, abs_of_pos]
  norm_num [Nat.factorial] at h2; linarith

theorem sT (N : ℕ) : ∑ i ∈ Ico 1 N, |PowerSeries.coeff i T0s| ≤ 0.4 := by
  have h1 : ∑ i ∈ Ico 1 N, |PowerSeries.coeff i T0s| ≤ ∑ i ∈ Ico 1 (max N 7), |PowerSeries.coeff i T0s| :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (le_max_left _ _)) fun _ _ _ => abs_nonneg _
  refine h1.trans ?_
  rw [← sum_Ico_consecutive _ (by norm_num : 1 ≤ 7) (le_max_right N 7)]
  have h2 := (sum_le_sum fun i (_ : i ∈ Ico 7 (max N 7)) => cT_le i).trans (fac_tail 7 (by norm_num) _)
  have h3 : ∑ i ∈ Ico 1 7, |PowerSeries.coeff i T0s| ≤ 0.389 := by
    simp only [cT]; norm_num [sum_Ico_succ_top, sum_range_succ, Nat.factorial, abs_of_neg, abs_of_pos]
  norm_num [Nat.factorial] at h2; linarith

theorem nuF (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : nu N F0s x ≤ 1 + 0.11 * x ^ 2 := by
  have h2 : nu N F0s x ≤ nu (N + 2) F0s x := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
  refine h2.trans ?_
  rw [nu, range_eq_Ico, ← sum_Ico_consecutive _ (by omega : 0 ≤ 2) (by omega : 2 ≤ N + 2)]
  have e : ∑ i ∈ Ico 0 2, |PowerSeries.coeff i F0s| * x ^ i = 1 := by rw [← range_eq_Ico]; simp [sum_range_succ, cF0, cF1]
  have h3 : ∑ i ∈ Ico 2 (N + 2), |PowerSeries.coeff i F0s| * x ^ i ≤ ∑ i ∈ Ico 2 (N + 2), |PowerSeries.coeff i F0s| * x ^ 2 :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (mem_Ico.1 hi).1) (abs_nonneg _)
  rw [← sum_mul] at h3
  have := mul_le_mul_of_nonneg_right (sF (N + 2)) (sq_nonneg x)
  rw [e]; linarith

theorem nuT (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : nu N T0s x ≤ 1 + 0.4 * x := by
  have h2 : nu N T0s x ≤ nu (N + 1) T0s x := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
  refine h2.trans ?_
  rw [nu, range_eq_Ico, ← sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ N + 1)]
  have e : ∑ i ∈ Ico 0 1, |PowerSeries.coeff i T0s| * x ^ i = 1 := by simp [cT0]
  have h3 : ∑ i ∈ Ico 1 (N + 1), |PowerSeries.coeff i T0s| * x ^ i ≤ ∑ i ∈ Ico 1 (N + 1), |PowerSeries.coeff i T0s| * x :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one h0 h1 (mem_Ico.1 hi).1) (abs_nonneg _)
  rw [← sum_mul] at h3
  have := mul_le_mul_of_nonneg_right (sT (N + 1)) h0
  rw [e]; linarith

/-! ## `C_S` -/

/-- The first coefficients of a product of series with constant term one. -/
theorem coef_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ⟦X⟧) (h : ∀ i ∈ s, PowerSeries.coeff 0 (p i) = 1) :
    PowerSeries.coeff 0 (∏ i ∈ s, p i) = 1 ∧ PowerSeries.coeff 1 (∏ i ∈ s, p i) = ∑ i ∈ s, PowerSeries.coeff 1 (p i) ∧
    PowerSeries.coeff 2 (∏ i ∈ s, p i) = (∑ i ∈ s, PowerSeries.coeff 1 (p i)) ^ 2 / 2 + ∑ i ∈ s, (PowerSeries.coeff 2 (p i) - PowerSeries.coeff 1 (p i) ^ 2 / 2) := by
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert i s hi ih =>
    obtain ⟨a, b, c⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    have d := h i (mem_insert_self i s)
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    refine ⟨?_, ?_, ?_⟩
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp only [sum_range_succ, sum_range_zero, Nat.sub_zero]; rw [a, d]; ring
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self]; rw [a, b, d]; ring
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl]; rw [a, b, c, d]; ring

end
end Every.Band.Small
