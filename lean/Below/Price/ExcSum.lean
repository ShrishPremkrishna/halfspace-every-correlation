import Below.Grid.Exc
import Below.Small.Ser

/-! # The majorant `e_k` of the coefficients of `C_∅`, its sum, and the central error of order six up to `s t² = 2.4` -/
namespace Every.Band.Price
open Real Finset Every.Erasure Every.Band.Copy Every.Band.Small Every.Band.Grid
open scoped PowerSeries Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem exc_scale (c : ℝ) (Λ : ℕ → ℝ) (m : ℕ) : exc (fun i => c ^ i * Λ i) m = c ^ m * exc Λ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [exc_zero, exc_zero]; simp
    · refine mul_left_cancel₀ (show ((m : ℝ) + 1) ≠ 0 by positivity) ?_
      rw [exc_succ, mul_left_comm, exc_succ, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [ih _ (by omega), show m + 1 = i + 1 + (m - i) by omega, pow_add c (i + 1)]; ring

/-- The partial sums are below the exponential of those of `Λ`. -/
theorem exc_sum {Λ : ℕ → ℝ} (h : ∀ i, 1 ≤ i → 0 ≤ Λ i) (N : ℕ) : ∑ i ∈ range (N + 1), exc Λ i ≤ exp (∑ i ∈ range N, Λ (i + 1)) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun x => ∑ i ∈ range (N + 1), exc Λ i * x ^ i := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun x => ∑ i ∈ range N, Λ (i + 1) * x ^ (i + 1) := ⟨_, rfl⟩
  have E := exc_nonneg h
  have dS : ∀ x, HasDerivAt S (∑ j ∈ range N, (j + 1) * exc Λ (j + 1) * x ^ j) x := fun x => by
    have := HasDerivAt.fun_sum (u := range (N + 1)) (A := fun i x => exc Λ i * x ^ i) (A' := fun i => exc Λ i * (i * x ^ (i - 1))) (x := x) fun i _ => (hasDerivAt_pow i x).const_mul _
    rw [hS]; refine this.congr_deriv ?_
    rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel]; push_cast; ring
  have dP : ∀ x, HasDerivAt P (∑ i ∈ range N, (i + 1) * Λ (i + 1) * x ^ i) x := fun x => by
    have := HasDerivAt.fun_sum (u := range N) (A := fun i x => Λ (i + 1) * x ^ (i + 1)) (A' := fun i => Λ (i + 1) * ((i + 1 : ℕ) * x ^ (i + 1 - 1))) (x := x) fun i _ => (hasDerivAt_pow (i + 1) x).const_mul _
    rw [hP]; refine this.congr_deriv (sum_congr rfl fun j _ => ?_)
    rw [Nat.add_sub_cancel]; push_cast; ring
  have key : ∀ x, 0 ≤ x → ∑ j ∈ range N, (j + 1) * exc Λ (j + 1) * x ^ j ≤ (∑ i ∈ range N, (i + 1) * Λ (i + 1) * x ^ i) * S x := fun x hx => by
    have a : ∀ j ∈ range N, (j + 1) * exc Λ (j + 1) * x ^ j = ∑ i ∈ range N, if i ≤ j then (i + 1) * Λ (i + 1) * x ^ i * (exc Λ (j - i) * x ^ (j - i)) else 0 := fun j hj => by
      have hj' := mem_range.1 hj
      rw [exc_succ, sum_mul, ← sum_filter]
      have : (range N).filter (fun i => i ≤ j) = range (j + 1) := by ext i; simp only [mem_filter, mem_range]; omega
      rw [this]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show x ^ j = x ^ i * x ^ (j - i) by rw [← pow_add]; congr 1; omega]; ring
    rw [sum_congr rfl a, sum_comm, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by positivity) (h _ (by omega))) (by positivity))
    have : (range N).filter (fun j => i ≤ j) = Ico i N := by ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range, hS]
    simp only [Nat.add_sub_cancel_left]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => mul_nonneg (E k) (by positivity)
  have dQ : ∀ x, HasDerivAt (fun x => S x * exp (-P x)) ((∑ j ∈ range N, (j + 1) * exc Λ (j + 1) * x ^ j) * exp (-P x) + S x * (exp (-P x) * -(∑ i ∈ range N, (i + 1) * Λ (i + 1) * x ^ i))) x :=
    fun x => (dS x).mul (dP x).neg.exp
  have anti : AntitoneOn (fun x => S x * exp (-P x)) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun x _ => (dQ x).continuousAt.continuousWithinAt) (fun x _ => (dQ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(dQ x).deriv]
    have := mul_le_mul_of_nonneg_right (key x hx.1.le) (exp_pos (-P x)).le
    linarith
  have f := anti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have S0 : S 0 = 1 := by rw [hS]; simp only; rw [sum_range_succ']; simp [exc_zero]
  have P0 : P 0 = 0 := by rw [hP]; simp
  have S1 : S 1 = ∑ i ∈ range (N + 1), exc Λ i := by rw [hS]; simp
  have P1 : P 1 = ∑ i ∈ range N, Λ (i + 1) := by rw [hP]; simp
  simp only [S0, P0, neg_zero, exp_zero, mul_one] at f
  rw [S1, P1, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at f
  exact f

/-- `e_k`. -/
def eF (k : ℕ) : ℝ := exc (fun i => |PowerSeries.coeff i F0s|) k
theorem eF_nonneg (k : ℕ) : 0 ≤ eF k := exc_nonneg (fun _ _ => abs_nonneg _) k

theorem cF_num : |PowerSeries.coeff 1 F0s| = 0 ∧ |PowerSeries.coeff 2 F0s| = 1 / 12 ∧ |PowerSeries.coeff 3 F0s| = 1 / 45 ∧ |PowerSeries.coeff 4 F0s| = 11 / 3360 ∧ |PowerSeries.coeff 5 F0s| = 19 / 56700 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [cF] <;> norm_num [sum_range_succ, Nat.factorial, abs_of_neg, abs_of_pos]

theorem eF_num : eF 0 = 1 ∧ eF 1 = 0 ∧ eF 2 = 1 / 12 ∧ eF 3 = 1 / 45 ∧ eF 4 = 17 / 2520 ∧ eF 5 = 31 / 14175 := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := cF_num
  have h := exc_succ fun i => |PowerSeries.coeff i F0s|
  have e0 : eF 0 = 1 := exc_zero _
  have e1 := h 0; have e2 := h 1; have e3 := h 2; have e4 := h 3; have e5 := h 4
  change _ * eF _ = ∑ i ∈ range _, _ * eF _ at e1 e2 e3 e4 e5
  norm_num [sum_range_succ, f1, f2, f3, f4, f5, e0] at e1 e2 e3 e4 e5
  rw [e1] at e3 e4 e5
  have e2' : eF 2 = 1 / 12 := by linarith
  have e3' : eF 3 = 1 / 45 := by linarith
  rw [e2'] at e4 e5; rw [e3'] at e5
  exact ⟨e0, e1, e2', e3', by linarith, by linarith⟩

/-- `|c_k| ≤ s^k e_k`. -/
theorem cc_le (hs : 0 < s) (s1 : s ≤ 0.13) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) (k : ℕ) : |PowerSeries.coeff k (Cs v ∅)| ≤ s ^ k * eF k := by
  have hd : Dir v s (Dual.D6 v / s ^ 3) := ⟨hv, hs, s1, hB, by field_simp⟩
  refine (coef_ec hd ∅ k).trans (le_of_eq ?_)
  rw [Grid.ec, eF, ← exc_scale]
  congr 1; funext i; simp [Lc, aS]

theorem phi_sum (N : ℕ) : ∑ i ∈ range N, (2.4 : ℝ) ^ (i + 1) * |PowerSeries.coeff (i + 1) F0s| ≤ 0.93178 := by
  have h1 : ∑ i ∈ range N, (2.4 : ℝ) ^ (i + 1) * |PowerSeries.coeff (i + 1) F0s| ≤ ∑ i ∈ range (max N 9), (2.4 : ℝ) ^ (i + 1) * |PowerSeries.coeff (i + 1) F0s| :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _)) fun _ _ _ => by positivity
  have h2 : ∀ M, 9 ≤ M → ∑ i ∈ Ico 9 M, (2.4 : ℝ) ^ (i + 1) * |PowerSeries.coeff (i + 1) F0s| ≤ 2 * (2.4 ^ 10 / (10 ! : ℝ)) - 2 * (2.4 ^ (M + 1) / ((M + 1)! : ℝ)) := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM]
      have c := mul_le_mul_of_nonneg_left (cF_le (M + 1)) (show (0 : ℝ) ≤ 2.4 ^ (M + 1) by positivity)
      have r : 2 * ((2.4 : ℝ) ^ (M + 1 + 1) / ((M + 1 + 1)! : ℝ)) ≤ 2.4 ^ (M + 1) / ((M + 1)! : ℝ) := by
        have hM' : (9 : ℝ) ≤ M := by exact_mod_cast hM
        rw [Nat.factorial_succ (M + 1), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2.4 : ℝ) (M + 1)]
        have h6 : (0 : ℝ) < 2.4 ^ (M + 1) * ((M + 1)! : ℝ) := by positivity
        push_cast; nlinarith
      rw [mul_one_div] at c
      linarith
  have h3 := h2 (max N 9) (le_max_right _ _)
  have h4 : ∑ i ∈ range 9, (2.4 : ℝ) ^ (i + 1) * |PowerSeries.coeff (i + 1) F0s| ≤ 0.928281 := by
    simp only [cF]; norm_num [sum_range_succ, Nat.factorial, abs_of_neg, abs_of_pos]
  have h5 : (0 : ℝ) ≤ 2.4 ^ (max N 9 + 1) / ((max N 9 + 1)! : ℝ) := by positivity
  have h6 : 2 * ((2.4 : ℝ) ^ 10 / (10 ! : ℝ)) ≤ 0.003495 := by norm_num [Nat.factorial]
  refine h1.trans ?_
  rw [← sum_range_add_sum_Ico _ (le_max_right N 9)]
  linarith

theorem exp_num : exp 0.93178 ≤ 2.5395 := by
  have := Real.exp_bound' (x := 0.93178) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at this ⊢; linarith

theorem eF_six : ∑ i ∈ range 6, 2.4 ^ i * eF i ≤ 2.186 ∧ 2.185 ≤ ∑ i ∈ range 6, 2.4 ^ i * eF i := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := eF_num
  constructor <;> norm_num [sum_range_succ, e0, e1, e2, e3, e4, e5]

/-- The tail from the order six. -/
theorem eF_tail (N : ℕ) : ∑ i ∈ Ico 6 N, 2.4 ^ i * eF i ≤ 0.0019 * 2.4 ^ 6 := by
  rcases Nat.lt_or_ge N 6 with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 := exc_sum (Λ := fun i => (2.4 : ℝ) ^ i * |PowerSeries.coeff i F0s|) (fun _ _ => by positivity) M
  simp only [exc_scale] at h1
  have h2 := h1.trans ((exp_le_exp.2 (phi_sum M)).trans exp_num)
  change ∑ i ∈ range (M + 1), 2.4 ^ i * eF i ≤ _ at h2
  rw [← sum_range_add_sum_Ico _ h] at h2
  have := eF_six.2
  norm_num at this h2 ⊢; linarith

/-- The central error of order six. -/
theorem cen6 (hs : 0 < s) (s1 : s ≤ 0.13) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : s * t ^ 2 ≤ 2.4) :
    |exp (t ^ 2 / 2) * ∏ i, cos (t * v i) - ∑ i ∈ range 6, PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i| ≤ 0.0019 * (s * t ^ 2) ^ 6 := by
  obtain ⟨h1, h2⟩ := evl_C hv t
  have h3 := h1.of_norm.hasSum.tendsto_sum_nat
  rw [h2] at h3
  have x0 : 0 ≤ s * t ^ 2 := by positivity
  refine le_of_tendsto ((h3.sub_const _).abs) (Filter.eventually_atTop.2 ⟨6, fun N hN => ?_⟩)
  rw [← sum_range_add_sum_Ico _ hN, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∀ i ∈ Ico 6 N, |PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i| ≤ (s * t ^ 2 / 2.4) ^ 6 * (2.4 ^ i * eF i) := fun i hi => by
    have e0 := eF_nonneg i
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2) ^ i)]
    have y1 : s * t ^ 2 / 2.4 ≤ 1 := by rw [div_le_one (by norm_num)]; exact ht
    have := pow_le_pow_of_le_one (div_nonneg x0 (by norm_num)) y1 (mem_Ico.1 hi).1
    calc _ ≤ s ^ i * eF i * (t ^ 2) ^ i := mul_le_mul_of_nonneg_right (cc_le hs s1 hB hv i) (by positivity)
      _ = (s * t ^ 2 / 2.4) ^ i * (2.4 ^ i * eF i) := by rw [div_pow, mul_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  refine (sum_le_sum h4).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (eF_tail N) (by positivity)).trans (le_of_eq ?_)
  rw [div_pow]; field_simp

end
end Every.Band.Price
