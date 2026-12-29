import Band.Chi.Tail

/-! # The mean of `χ` from the numbers of one cap -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide Every.Erasure.OP Every.Analytic MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C q R T V a r t : ℝ}
open Every.Need (gam)

/-- The majorant beyond the radius, divided by `B`. -/
def farM (v : Fin n → ℝ) (C R T V t : ℝ) : ℝ :=
  (2 / π) ^ 4 * (tp 0 0.33 R t + tp 0 0.156 T t) + C / 16 * tp 0 (1 / 2) V t + 1 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)

/-- The majorant of the integrand, divided by `B`. -/
def majM (v : Fin n → ℝ) (C q R T V a l t : ℝ) : ℝ :=
  1 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2)) * gam (√l * t)) + 0.035 * q * mid a t + C / 864 * tp 6 (1 / 2) 0 t + 0.8 * a ^ 2 * farM v C R T V t

theorem farM_nonneg (hC : 0 < C) (ht : 0 < t) : 0 ≤ farM v C R T V t := by
  have hf : 0 ≤ ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (div_nonneg (farb_nonneg _ _) (sq_nonneg _))
  have p1 := tp_nonneg 0 0.33 R ht.le
  have p2 := tp_nonneg 0 0.156 T ht.le
  have p3 := tp_nonneg 0 (1 / 2) V ht.le
  unfold farM; positivity

/-- Step 2 and 3, pointwise. -/
theorem maj_point (h0 : 0 < r) (h1 : r < 1) (H : Cut C q R T V) (hs : 1.5 * sig r ≤ a) (haR : a ≤ R) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (B0 : 0 < B4 v) (ht : 0 < t) :
    (exp (-t ^ 2 / 2) - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell r) * t) ≤ B4 v * majM v C q R T V a (ell r) t := by
  have s0 := sig_pos h0 h1
  have hp := pi_pos
  have a0 : 0 < a := by linarith
  have q0 := H.q0
  have C0 := H.C0
  rw [(ell_eq h0 h1).2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  set b := √(√(B4 v))
  have b0 : 0 < b := sqrt_pos.2 (sqrt_pos.2 B0)
  have b2 : b ^ 2 = √(B4 v) := sq_sqrt (sqrt_nonneg _)
  have b4 : b ^ 4 = B4 v := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, b2, sq_sqrt B0.le]
  have bq : b ^ 2 ≤ q := by rw [b2]; exact (sqrt_le_left q0.le).2 (hB.trans H.hq)
  have hRb : R ≤ π / (2 * b) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h2 : R ^ 2 * (2 * b) ^ 2 ≤ R ^ 2 * (4 * q) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith [H.hR, pi_sq_lo]
  have hang : ∀ t, 0 < t → t ≤ π / (2 * b) → ∀ i, |t * v i| ≤ π / 2 := fun t ht h i => by
    have h3 : |v i| ≤ b := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) b0.le ?_
      rw [Even.pow_abs (by decide), b4]
      exact single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
    rw [abs_mul, abs_of_pos ht]
    calc _ ≤ π / (2 * b) * b := mul_le_mul h h3 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hw : 1.5 ≤ 1 / sig r * (π / (2 * b)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ s0]; linarith
  have key := near_point hv (sq_le_cut H hB) q0.le (one_div_pos.2 s0) hang hw ht
  refine key.trans ?_
  have g1 : max 0 (1 - (1 / sig r * t / 1.5) ^ 2) ≤ max 0 (1 - (t / a) ^ 2) := by
    refine max_le_max le_rfl (sub_le_sub_left (pow_le_pow_left₀ (by positivity) ?_ 2) 1)
    rw [show 1 / sig r * t / 1.5 = t / (1.5 * sig r) by field_simp]
    gcongr
  have eN : exp (-(1 / 2 * t ^ 2)) = exp (-t ^ 2 / 2) := by congr 1; ring
  have eN' : exp (-(t ^ 2 / 2)) = exp (-t ^ 2 / 2) := by congr 1; ring
  have p4 : (if π / (2 * b) < t then |∏ i, cos (t * v i)| * |gam (1 / sig r * t)| else 0) ≤ B4 v * (0.8 * a ^ 2 * farM v C R T V t) * t ^ 2 := by
    split_ifs with h
    · have hbt : π ^ 4 / 16 < B4 v * t ^ 4 := by
        rw [div_lt_iff₀ (by positivity)] at h
        have := pow_lt_pow_left₀ h hp.le (n := 4) (by norm_num)
        rw [← b4]; linarith [show (t * (2 * b)) ^ 4 = 16 * (b ^ 4 * t ^ 4) by ring]
      have f := far_point H hv hB ht hbt
      change _ ≤ B4 v * farM v C R T V t at f
      have hz : 1.5 ≤ 1 / sig r * t := hw.trans (mul_le_mul_of_nonneg_left h.le (by positivity))
      have g := gam_far hz
      have g' : 1.8 / (1 / sig r * t) ^ 2 ≤ 0.8 * a ^ 2 / t ^ 2 := by
        rw [show 1.8 / (1 / sig r * t) ^ 2 = 1.8 * sig r ^ 2 / t ^ 2 by field_simp]
        have : (1.5 * sig r) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
        exact div_le_div_of_nonneg_right (by norm_num at this ⊢; linarith) (sq_nonneg _)
      calc _ ≤ |∏ i, cos (t * v i)| * (0.8 * a ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left (g.trans g') (abs_nonneg _)
        _ = |∏ i, cos (t * v i)| / t ^ 4 * (0.8 * a ^ 2 * t ^ 2) := by field_simp
        _ ≤ B4 v * farM v C R T V t * (0.8 * a ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_right f (by positivity)
        _ = _ := by ring
    · have := farM_nonneg (v := v) (R := R) (T := T) (V := V) C0 ht
      positivity
  have p2 : 0.035 * q * B4 v * (t ^ 6 * exp (-t ^ 2 / 2) * max 0 (1 - (1 / sig r * t / 1.5) ^ 2)) ≤ B4 v * (0.035 * q * mid a t) * t ^ 2 := by
    calc _ ≤ 0.035 * q * B4 v * (t ^ 6 * exp (-t ^ 2 / 2) * max 0 (1 - (t / a) ^ 2)) := by gcongr
      _ = _ := by rw [mid]; ring
  have p3 : B4 v ^ 2 / 864 * (t ^ 8 * exp (-t ^ 2 / 2)) ≤ B4 v * (C / 864 * tp 6 (1 / 2) 0 t) * t ^ 2 := by
    rw [tp_of_lt ht, eN]
    calc _ = B4 v * (B4 v / 864) * (t ^ 8 * exp (-t ^ 2 / 2)) := by ring
      _ ≤ B4 v * (C / 864) * (t ^ 8 * exp (-t ^ 2 / 2)) := by gcongr
      _ = _ := by ring
  have p1 : B4 v / 12 * (t ^ 4 * exp (-t ^ 2 / 2) * gam (1 / sig r * t)) = B4 v * (1 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2)) * gam (1 / sig r * t))) * t ^ 2 := by rw [eN']; ring
  rw [majM, (ell_eq h0 h1).2]
  calc _ ≤ B4 v * (1 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2)) * gam (1 / sig r * t))) * t ^ 2 + B4 v * (0.035 * q * mid a t) * t ^ 2 + B4 v * (C / 864 * tp 6 (1 / 2) 0 t) * t ^ 2
        + B4 v * (0.8 * a ^ 2 * farM v C R T V t) * t ^ 2 := add_le_add (add_le_add (add_le_add p1.le p2) p3) p4
    _ = _ := by ring

end
end Every.Band
