import Below.Small.MomId

/-! # The integral of what is left of the product -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Erasure.Wide Every.Band.Copy Noise MeasureTheory Every.Analytic
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem HI.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {x : ι → ℝ} (h : ∀ i ∈ S, HI (f i) (x i)) : HI (fun t => ∑ i ∈ S, f i t) (∑ i ∈ S, x i) :=
  ⟨integrable_finsetSum _ fun i hi => (h i hi).1, by rw [integral_finsetSum _ fun i hi => (h i hi).1]; exact sum_congr rfl fun i hi => (h i hi).2⟩

theorem Mo10 : HI (Mo 10) (945 * √(π / 2)) := by
  have := Mo_step Mo8; push_cast at this; rwa [show ((8 : ℝ) + 1) * (105 * √(π / 2)) = 945 * √(π / 2) by ring] at this

/-- The product is below its Gaussian and the far part, everywhere. -/
theorem prod_abs (hv : ∑ i, v i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) {t : ℝ} (ht : 0 < t) :
    |∏ i, cos (t * v i)| ≤ exp (-(t ^ 2 / 2)) + Tl m v t := by
  by_cases h1 : t ∈ Set.Ioi (π / (2 * m))
  · rw [Tl, Set.indicator_of_mem h1]; linarith [prod_far hv t, exp_pos (-(t ^ 2 / 2))]
  · rw [Tl, Set.indicator_of_notMem h1, add_zero]
    have h2 : t * m ≤ π / 2 := by
      have : t ≤ π / (2 * m) := not_lt.1 h1
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h4 : ∀ i, |t * v i| ≤ π / 2 := fun i => by rw [abs_mul, abs_of_pos ht]; exact (mul_le_mul_of_nonneg_left (h i) ht.le).trans h2
    have h3 := prod_le_six hv (t := t) h4
    rw [abs_of_nonneg (prod_nonneg fun i _ => cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 (h4 i)).1 (abs_le.1 (h4 i)).2)]
    refine h3.trans (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.2 ?_))
    unfold PB; rw [neg_nonpos]; positivity

/-- `0.033` less the coefficients already taken. -/
def tu (v : Fin n → ℝ) (s : ℝ) (h : ℕ) : ℝ := 0.033 - ∑ i ∈ Ico 3 (h + 2), |cc v i| * (1 / s) ^ i

theorem tu_nonneg (hs : 0 < s) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (h : ℕ) : 0 ≤ tu v s h := sub_nonneg.2 (cS_tail hs hB hvs (h + 2))

theorem Er_pt (hs : 0 < s) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (hvm : ∀ i, |v i| ≤ m)
    {h : ℕ} (hh : 1 ≤ h) {t : ℝ} (ht : 0 < t) :
    |Er v h t| / t ^ (2 * h + 2) ≤ tu v s h * s ^ (h + 2) * Mo 2 t + 2.12 * s ^ (h + 6) * Mo 10 t + s ^ (h - 1) * (Tl m v t / t ^ 4) := by
  have eN : exp (-t ^ 2 / 2) = exp (-(t ^ 2 / 2)) := by congr 1; ring
  have N0 := exp_pos (-(t ^ 2 / 2))
  have T0 := Tl_nonneg m v t
  have u0 := tu_nonneg hs hB hvs h
  have a1 : 0 ≤ tu v s h * s ^ (h + 2) * Mo 2 t := by unfold Mo; positivity
  have a2 : 0 ≤ 2.12 * s ^ (h + 6) * Mo 10 t := by unfold Mo; positivity
  have a3 : 0 ≤ s ^ (h - 1) * (Tl m v t / t ^ 4) := by positivity
  rcases le_or_gt (s * t ^ 2) 1 with c | c
  · have h1 := cen_err hs hB hvs hv (h := h + 2) (by omega) c
    have e : Er v h t = exp (-(t ^ 2 / 2)) * (exp (t ^ 2 / 2) * ∏ i, cos (t * v i) - ∑ i ∈ range (h + 2), PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i) := by
      rw [mul_sub, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]; rfl
    have h2 : |Er v h t| / t ^ (2 * h + 2) ≤ tu v s h * s ^ (h + 2) * Mo 2 t := by
      rw [e, abs_mul, abs_of_pos N0, div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left h1 N0.le).trans (le_of_eq ?_)
      rw [Mo, eN, mul_pow, ← pow_mul, show 2 * (h + 2) = 2 + (2 * h + 2) by ring, pow_add t 2]; simp only [tu, cc]; ring
    linarith
  · have h1 := nuC hs hB hvs ∅ (N := h + 2) (by omega)
    rw [PS, prod_empty, mul_one] at h1
    have h3 : exp 0.11 ≤ 1.12 := by
      have := Real.exp_bound' (x := 0.11) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      norm_num [sum_range_succ, Nat.factorial] at this; linarith
    have x0 : 0 < s * t ^ 2 := by positivity
    have h4 : |∑ k ∈ range (h + 2), cc v k * (t ^ 2) ^ k| ≤ (s * t ^ 2) ^ (h + 1) * 1.12 := by
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k hk => ?_) ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity))))
      have hk' : k ≤ h + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2) ^ k)]
      have e : (t ^ 2) ^ k = (s * t ^ 2) ^ k * (1 / s) ^ k := by rw [← mul_pow]; congr 1; field_simp
      have := pow_le_pow_right₀ c.le hk'
      rw [e]
      calc _ ≤ |cc v k| * ((s * t ^ 2) ^ (h + 1) * (1 / s) ^ k) := by gcongr
        _ = _ := by rw [cc]; ring
    have h5 : (1 : ℝ) ≤ (s * t ^ 2) ^ (h + 1) := one_le_pow₀ c.le
    have h6 : |Er v h t| ≤ exp (-(t ^ 2 / 2)) * (2.12 * (s * t ^ 2) ^ (h + 1)) + Tl m v t := by
      rw [Er]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos N0]
      have := prod_abs hv hm hvm ht
      have h7 := mul_le_mul_of_nonneg_left h4 N0.le
      have h8 := mul_le_mul_of_nonneg_left h5 N0.le
      linarith
    have h9 : |Er v h t| / t ^ (2 * h + 2) ≤ 2.12 * s ^ (h + 6) * Mo 10 t + s ^ (h - 1) * (Tl m v t / t ^ 4) := by
      refine (div_le_div_of_nonneg_right h6 (by positivity)).trans ?_
      rw [add_div]
      refine add_le_add ?_ ?_
      · rw [div_le_iff₀ (by positivity), Mo, eN]
        have : (1 : ℝ) ≤ (s * t ^ 2) ^ 5 := one_le_pow₀ c.le
        have h10 : 0 ≤ exp (-(t ^ 2 / 2)) * (2.12 * (s * t ^ 2) ^ (h + 1)) := by positivity
        refine (le_mul_of_one_le_right h10 this).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * h + 2 = 2 * (h + 1) by ring, pow_add s h 6, pow_add s h 1]; ring
      · obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
        rw [Nat.add_sub_cancel, div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (s * t ^ 2) ^ j := one_le_pow₀ c.le
        refine (le_mul_of_one_le_right T0 this).trans (le_of_eq ?_)
        rw [show 2 * (j + 1) + 2 = 2 * j + 4 by ring, pow_add t, mul_pow, ← pow_mul]; field_simp
    linarith

theorem Jm_small : Jm 0.02 ≤ 0.0239 := by
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have k1 : k0 ≤ 1 := by
    rw [k0]; exact sqrt_le_one.2 (by rw [div_le_one pi_pos]; linarith)
  have k00 : 0 ≤ k0 := by unfold k0; positivity
  have e1 : exp (-(π ^ 2 / (8 * 0.02))) ≤ 0.00003 := by
    have h1 : (60 : ℝ) ≤ π ^ 2 / (8 * 0.02) := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h2 : (60 : ℝ) ^ 3 / (3 ! : ℝ) ≤ exp 60 := Real.pow_div_factorial_le_exp _ (by norm_num) 3
    have h3 := h2.trans (exp_le_exp.2 h1)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num [Nat.factorial] at h3 ⊢; linarith
  have e2 : (2 / π) ^ 5 ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one pi_pos]; linarith)
  have e3 : 0.1 ≤ √0.02 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have e4 : (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * 0.02))) / √0.02 ≤ 0.0003 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul e2 e1 (exp_pos _).le zero_le_one
    linarith
  have e5 : 0 ≤ (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * 0.02))) / √0.02 := by positivity
  have e6 : 28.4 * 0.02 / π ^ 2 ≤ 0.058 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have := mul_le_mul k1 e4 e5 zero_le_one
  unfold Jm; norm_num at this e6 ⊢; linarith

end
end Every.Band.Small
