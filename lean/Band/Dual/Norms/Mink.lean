import Band.Dual.Norms.Moment

/-! # Tools for `Pure` and `Mixed`: Minkowski for a vector of integrals, absolute moments, the geometric tail -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory
noncomputable section
variable {ι : Type*}

theorem Yo_pos : 0 < Yo := by rw [Yo]; norm_num

/-- `‖∫ f‖ ≤ ∫ ‖f‖`, with a majorant. -/
theorem mink {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) (hg : Integrable g μ)
    (g0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h : ∀ᵐ x ∂μ, ∑ a ∈ s, f a x ^ 2 ≤ g x ^ 2) : ∑ a ∈ s, (∫ x, f a x ∂μ) ^ 2 ≤ (∫ x, g x ∂μ) ^ 2 := by
  set A : ι → ℝ := fun a => ∫ x, f a x ∂μ
  set N := √(∑ a ∈ s, A a ^ 2)
  have N0 : 0 ≤ N := sqrt_nonneg _
  have N2 : N ^ 2 = ∑ a ∈ s, A a ^ 2 := sq_sqrt (sum_nonneg fun a _ => sq_nonneg _)
  have G0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae g0
  have k : N ^ 2 ≤ N * ∫ x, g x ∂μ := by
    have e : N ^ 2 = ∫ x, ∑ a ∈ s, A a * f a x ∂μ := by
      rw [N2, integral_finsetSum _ fun a ha => (hf a ha).const_mul _]
      exact sum_congr rfl fun a _ => by rw [integral_const_mul]; exact sq _
    rw [e, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun a ha => (hf a ha).const_mul _) (hg.const_mul _) ?_
    filter_upwards [g0, h] with x h0 h1
    have c := sum_mul_sq_le_sq_mul_sq s A fun a => f a x
    rw [← N2] at c
    refine le_of_sq_le_sq ?_ (mul_nonneg N0 h0)
    rw [mul_pow]; exact c.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg N))
  rw [← N2]
  refine pow_le_pow_left₀ N0 ?_ 2
  rcases N0.eq_or_lt with h' | h'
  · rw [← h']; exact G0
  · rw [sq] at k; exact le_of_mul_le_mul_left k h'

theorem tri (s : Finset ι) {f g : ι → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : ∑ a ∈ s, f a ^ 2 ≤ A ^ 2) (h2 : ∑ a ∈ s, g a ^ 2 ≤ B ^ 2) :
    ∑ a ∈ s, (f a + g a) ^ 2 ≤ (A + B) ^ 2 := by
  have c := sum_mul_sq_le_sq_mul_sq s f g
  have k : ∑ a ∈ s, f a * g a ≤ A * B := by
    refine le_of_sq_le_sq (c.trans ?_) (mul_nonneg hA hB)
    rw [mul_pow]; exact mul_le_mul h1 h2 (sum_nonneg fun a _ => sq_nonneg _) (sq_nonneg _)
  have e : ∑ a ∈ s, (f a + g a) ^ 2 = ∑ a ∈ s, f a ^ 2 + 2 * ∑ a ∈ s, f a * g a + ∑ a ∈ s, g a ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
  rw [e]; linarith

/-- A geometric tail: `t (l+1) ≤ ρ t l` from `J` on, `1/(1-ρ) ≤ c`. -/
theorem geom {t : ℕ → ℝ} {ρ c : ℝ} (J : ℕ) (t0 : ∀ l, 0 ≤ t l) (h : ∀ l, J ≤ l → t (l + 1) ≤ ρ * t l) (h1 : 1 ≤ c * (1 - ρ)) (hρ : ρ < 1) (N : ℕ) :
    ∑ l ∈ range N, t l ≤ ∑ l ∈ range J, t l + c * t J := by
  have r1 : 0 < 1 - ρ := by linarith
  have key (k : ℕ) : ∑ i ∈ range k, t (J + i) + t (J + k) / (1 - ρ) ≤ t J / (1 - ρ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have := h (J + k) (by omega)
      have h2 : t (J + (k + 1)) / (1 - ρ) ≤ ρ * t (J + k) / (1 - ρ) := div_le_div_of_nonneg_right this r1.le
      have e : ρ * t (J + k) / (1 - ρ) = t (J + k) / (1 - ρ) - t (J + k) := by field_simp; ring
      linarith
  have c0 : t J / (1 - ρ) ≤ c * t J := by
    rw [div_le_iff₀ r1]; nlinarith [t0 J]
  have m : ∑ l ∈ range N, t l ≤ ∑ l ∈ range (J + N), t l := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun l _ _ => t0 l
  rw [sum_range_add] at m
  have := key N
  have := div_nonneg (t0 (J + N)) r1.le
  linarith

/-- The absolute moments. -/
theorem abs_mom {M : Mo} (hM : Good M) {q : ℝ} (q0 : 0 ≤ q) (hq : q * M.Z < 1) (i : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (2 * i) * exp (q * x ^ 2 / 2) * |M.W x|) (Set.Ioi 0) ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * i) * exp (q * x ^ 2 / 2) * |M.W x|) ≤ M.ab q i := by
  obtain ⟨h1, h2, h3⟩ := hM.1 q q0 hq i
  have p (x : ℝ) : 0 ≤ x ^ (2 * i) * exp (q * x ^ 2 / 2) := mul_nonneg (by rw [pow_mul]; positivity) (exp_pos _).le
  have e (x : ℝ) : x ^ (2 * i) * exp (q * x ^ 2 / 2) * |M.W x| = |x ^ (2 * i) * exp (q * x ^ 2 / 2) * M.W x| := by rw [abs_mul, abs_of_nonneg (p x)]
  have a : IntegrableOn (fun x : ℝ => x ^ (2 * i) * exp (q * x ^ 2 / 2) * |M.W x|) (Set.Ioi 0) := by simp only [e]; exact h1.abs
  have m (w : ℝ) : max 0 (-w) = (|w| - w) / 2 := by
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring
  have e2 (x : ℝ) : x ^ (2 * i) * exp (q * x ^ 2 / 2) * max 0 (-M.W x) = (x ^ (2 * i) * exp (q * x ^ 2 / 2) * |M.W x| - x ^ (2 * i) * exp (q * x ^ 2 / 2) * M.W x) / 2 := by
    rw [m]; ring
  simp only [e2] at h3
  rw [integral_div, integral_sub a h1] at h3
  refine ⟨a, ?_⟩
  rw [Mo.ab, ← h2]; linarith

end
end Every.Band.Dual.Nrm
