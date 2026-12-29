import Band.Join
import Band.Need.ChiInt

/-! # The last square -/
namespace Every.Band
open Real Finset Noise Every.Erasure MeasureTheory
noncomputable section
variable {n : ℕ} {l r y : ℝ}

theorem psi_eq (l y : ℝ) : psi l y = Every.Need.psi l y := rfl

theorem ell_eq (h0 : 0 < r) (h1 : r < 1) : 0 < ell r ∧ √(ell r) = 1 / sig r := by
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  have e : ell r = (1 - r ^ 2) / r ^ 2 := by rw [ell]; field_simp
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e, sqrt_div h2.le, sqrt_sq h0.le, sig, one_div_div]

/-- `ψ` has the sign of its argument. -/
theorem psi_nonneg (hl : 0 < l) (hy : 0 ≤ y) : 0 ≤ psi l y := by
  rw [psi_eq, Every.Need.psi_clip hl]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun z hz => mul_nonneg (Every.Need.ray_nonneg hz) ?_)
  have h : 0 ≤ √l * z := mul_nonneg (sqrt_nonneg _) (le_of_lt hz)
  have : |y - √l * z| ≤ |y + √l * z| := by rw [abs_of_nonneg (add_nonneg hy h)]; exact abs_le.2 ⟨by linarith, by linarith⟩
  unfold Every.Need.clip; linarith

theorem psi_le (hl : 0 < l) (hy : 0 ≤ y) : psi l y ≤ √(2 / π) / √l * y := by
  have h := Every.Need.miss_diff hl y
  have h2 : 0 ≤ √(2 / π) / √l * ∫ z in Set.Ioi (0 : ℝ), Every.Need.ray z * (y - Every.Need.clip y (√l * z)) := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun z hz => mul_nonneg (Every.Need.ray_nonneg hz) ?_)
    have h : 0 ≤ √l * z := mul_nonneg (sqrt_nonneg _) (le_of_lt hz)
    have : |y + √l * z| - |y - √l * z| ≤ 2 * y := by
      rw [abs_of_nonneg (add_nonneg hy h)]; linarith [neg_abs_le (y - √l * z)]
    unfold Every.Need.clip; linarith
  rw [psi_eq]; linarith

theorem psi_neg (l y : ℝ) : psi l (-y) = -psi l y := by
  simp only [psi, mul_neg, sin_neg, neg_div]; rw [integral_neg, mul_neg]

/-- `χ` is the distance of `ψ` to the line. -/
theorem chi_eq (h0 : 0 < r) (h1 : r < 1) (y : ℝ) : |k0 * sig r * y - psi (ell r) y| = chi r y := by
  obtain ⟨hl, hs⟩ := ell_eq h0 h1
  have key : ∀ y, 0 ≤ y → |k0 * sig r * y - psi (ell r) y| = chi r y := fun y hy => by
    have h2 := psi_le hl hy
    rw [hs, div_div_eq_mul_div, div_one] at h2
    rw [chi, abs_of_nonneg hy, abs_of_nonneg (psi_nonneg hl hy)]
    exact abs_of_nonneg (by change _ ≤ k0 * _ * y at h2; linarith)
  rcases le_total 0 y with h | h
  · exact key y h
  · have := key (-y) (by linarith)
    rw [psi_neg, mul_neg, ← neg_sub', abs_neg] at this
    rw [this, chi, chi, abs_neg, psi_neg, abs_neg]

/-- The last square. -/
theorem square : Square := by
  intro n a r W h0 h1 hx hW
  have hw := hW n (dir a) (dir_unit hx) le_rfl
  change DD r (dir a) - G r + 2 * ((Ex fun x => chi r (lin (dir a) x)) - chiN r) ≤ W * BB a at hw
  set p : Cube n → ℝ := fun x => psi (ell r) (lin (dir a) x)
  have e1 : 2 * (Ex fun x => sgn a x * p x) ≤ stab r (sgn a) + DD r (dir a) := by
    rw [parseval, stab, DD, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have hr : 0 < r ^ A.card := by positivity
    have : (1 / r) ^ A.card = 1 / r ^ A.card := by rw [div_pow, one_pow]
    rw [this]
    have h := div_nonneg (sq_nonneg (r ^ A.card * coeff (sgn a) A - coeff p A)) hr.le
    have e : (r ^ A.card * coeff (sgn a) A - coeff p A) ^ 2 / r ^ A.card =
      r ^ A.card * coeff (sgn a) A ^ 2 + 1 / r ^ A.card * coeff p A ^ 2 - 2 * (coeff (sgn a) A * coeff p A) := by field_simp; ring
    linarith
  have e2 : k0 * sig r * nx a - (Ex fun x => chi r (lin (dir a) x)) ≤ Ex fun x => sgn a x * p x := by
    rw [← mean_dir hx, ← Ex_mul_left, ← Ex_sub]
    refine Ex_mono fun x => ?_
    rw [← chi_eq h0 h1]
    have h2 : sgn a x * (k0 * sig r * lin (dir a) x - p x) ≤ |k0 * sig r * lin (dir a) x - p x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sgn a x)
    linarith
  rw [chiN, ← k0_sq] at hw
  linarith

end
end Every.Band
