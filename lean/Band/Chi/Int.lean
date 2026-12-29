import Band.Last
import Band.Near
import Band.Need.ChiZero

/-! # The mean of `χ` as one integral, and the middle integral by an even Taylor polynomial -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide MeasureTheory
noncomputable section
variable {n : ℕ} {r : ℝ}
open Every.Need (gam)

theorem root_sig (h0 : 0 < r) (h1 : r < 1) : √(2 / π) / √(ell r) = k0 * sig r := by
  rw [(ell_eq h0 h1).2, div_div_eq_mul_div, div_one]; rfl

theorem diff_int (l : ℝ) (v : Fin n → ℝ) (hl : 0 < l) :
    IntegrableOn (fun t => (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2 * gam (√l * t)) (Set.Ioi 0) :=
  (Every.Need.isub (Every.Need.miss_mean hl v).1 (Every.Need.base_int l)).congr (.of_forall fun t => by simp only [neg_div]; ring)

/-- Step 1. -/
theorem chi_mean (h0 : 0 < r) (h1 : r < 1) (v : Fin n → ℝ) :
    (Ex fun x => chi r (lin v x)) - chiN r ≤
      k0 * sig r * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell r) * t)) := by
  obtain ⟨hl, hs⟩ := ell_eq h0 h1
  have s0 := sig_pos h0 h1
  obtain ⟨i1, m⟩ := Every.Need.miss_mean hl v
  have i2 := Every.Need.base_int (ell r)
  have b := Every.Need.gam_base hl
  have e : ∫ t in Set.Ioi (0 : ℝ), (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell r) * t) =
      (∫ t in Set.Ioi (0 : ℝ), (1 - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell r) * t)) - √(π / 2) * (1 - √(ell r) * arctan (1 / √(ell r))) := by
    rw [← b, ← integral_sub i1 i2]
    exact integral_congr_ae (.of_forall fun t => by simp only [neg_div]; ring)
  have c : chiN r = k0 * sig r * (2 / π * (√(π / 2) * (1 - √(ell r) * arctan (1 / √(ell r))))) := by
    rw [hs, one_div_one_div, chiN, G, arcsin_eq_arctan ⟨by linarith, h1⟩]
    have k : k0 * (2 / π * √(π / 2)) = 2 / π := by rw [K_root, ← sq, k0_sq]
    change _ - 2 / π * arctan (sig r) = _
    calc _ = 2 / π * (sig r * (1 - 1 / sig r * arctan (sig r))) := by field_simp
      _ = k0 * (2 / π * √(π / 2)) * (sig r * (1 - 1 / sig r * arctan (sig r))) := by rw [k]
      _ = _ := by ring
  simp only [root_sig h0 h1, ← psi_eq, chi_eq h0 h1] at m
  rw [e, c]
  linarith

/-! ## The middle integral -/

/-- Partial sums of `e^{-x}`. -/
def En : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => En n x + (-x) ^ n / n.factorial

theorem En_deriv (n : ℕ) (x : ℝ) : HasDerivAt (En (n + 1)) (-En n x) x := by
  induction n with
  | zero => simpa [En] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have h := ih.add (((hasDerivAt_neg x).pow (n + 1)).div_const ((n + 1).factorial : ℝ))
    refine h.congr_deriv ?_
    have : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [En, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast; field_simp; ring

theorem En_sign (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (-1) ^ n * (exp (-x) - En n x) := by
  induction n generalizing x with
  | zero => simp [En, (exp_pos _).le]
  | succ n ih =>
    have hd (y : ℝ) : HasDerivAt (fun y => (-1) ^ (n + 1) * (exp (-y) - En (n + 1) y)) ((-1) ^ n * (exp (-y) - En n y)) y := by
      refine (((hasDerivAt_neg y).exp.sub (En_deriv n y)).const_mul _).congr_deriv ?_
      ring
    have m : MonotoneOn (fun y => (-1) ^ (n + 1) * (exp (-y) - En (n + 1) y)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        fun y hy => by rw [(hd y).deriv]; exact ih (by simpa using (interior_subset hy : y ∈ Set.Ici (0 : ℝ)))
    have h := m Set.self_mem_Ici hx hx
    have z : En (n + 1) 0 = 1 := by
      clear ih hd m h
      induction n with
      | zero => simp [En]
      | succ n ih => rw [En, ih]; simp
    simpa [z] using h

/-- The weight of the middle term. -/
def mid (a t : ℝ) : ℝ := t ^ 4 * exp (-t ^ 2 / 2) * max 0 (1 - (t / a) ^ 2)

/-- `∑ (-1)^k a^(2k+5)/(2^k k!) (1/(2k+5) - 1/(2k+7))`, without `a^5`; `s = a²`. -/
def Pm : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, s => Pm n s + (-s) ^ n / (2 ^ n * n.factorial) * (2 / ((2 * n + 5) * (2 * n + 7)))

theorem Pm_int {a : ℝ} (ha : 0 < a) (n : ℕ) : ∫ t in (0 : ℝ)..a, t ^ 4 * En n (t ^ 2 / 2) * (1 - (t / a) ^ 2) = a ^ 5 * Pm n (a ^ 2) := by
  have hc (n : ℕ) : Continuous (En n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.add (by fun_prop)
  induction n with
  | zero => simp [En, Pm]
  | succ n ih =>
    have e (t : ℝ) : t ^ 4 * En (n + 1) (t ^ 2 / 2) * (1 - (t / a) ^ 2) = t ^ 4 * En n (t ^ 2 / 2) * (1 - (t / a) ^ 2) +
        (-1) ^ n / (2 ^ n * n.factorial) * (t ^ (2 * n + 4) - 1 / a ^ 2 * t ^ (2 * n + 6)) := by
      rw [En, neg_pow, div_pow, ← pow_mul]; field_simp; ring
    simp only [e]
    have := hc n
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _), ih,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, Pm, neg_pow (a ^ 2), ← pow_mul]
    push_cast; field_simp; ring

theorem mid_int {a : ℝ} (ha : 0 < a) (m : ℕ) : IntegrableOn (mid a) (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), mid a t ≤ a ^ 5 * Pm (2 * m + 1) (a ^ 2) := by
  have c : Continuous (mid a) := by unfold mid; fun_prop
  have z : ∀ t ∈ Set.Ioi (0 : ℝ) \ Set.Ioc 0 a, mid a t = 0 := fun t ht => by
    have h : a < t := by by_contra h; exact ht.2 ⟨ht.1, not_lt.1 h⟩
    have : 1 ≤ (t / a) ^ 2 := one_le_pow₀ ((one_le_div ha).2 h.le)
    rw [mid, max_eq_left (by linarith), mul_zero]
  have i := (c.intervalIntegrable (μ := volume) 0 a).1
  refine ⟨i.of_forall_sdiff_eq_zero measurableSet_Ioi z, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self z, ← Pm_int ha, ← intervalIntegral.integral_of_le ha.le]
  have hc (n : ℕ) : Continuous (En n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.add (by fun_prop)
  have := hc (2 * m + 1)
  refine intervalIntegral.integral_mono_on ha.le (c.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => ?_
  have h1 : (t / a) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg ht.1 ha.le) ((div_le_one ha).2 ht.2)
  have h2 := En_sign (2 * m + 1) (x := t ^ 2 / 2) (by positivity)
  rw [pow_succ, pow_mul] at h2
  norm_num at h2
  rw [mid, max_eq_right (by linarith), neg_div]
  have h3 : 0 ≤ t ^ 4 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h3) (by linarith)

end
end Every.Band
