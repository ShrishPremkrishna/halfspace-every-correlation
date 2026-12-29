import Band.Chi.Int
import Band.Mid

/-! # The integrand of the mean of `χ`, pointwise, with the largest `B` of the cap in every majorant -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide Every.Erasure.OP Every.Analytic MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C q R T V a w t : ℝ}
open Every.Need (gam)

/-- The numbers of a cap: `q ≥ √C`, `R ≤ π/(2 C^(1/4))`, `T ≤ 1.4/√C`, `V ≤ 2/√C`. -/
structure Cut (C q R T V : ℝ) : Prop where
  C0 : 0 < C
  q0 : 0 < q
  R0 : 0 < R
  T0 : 0 < T
  V0 : 0 < V
  hq : C ≤ q ^ 2
  hR : R ^ 2 * (4 * q) ≤ 9.869
  hT : T ^ 2 * C ≤ 1.96
  hV : V ^ 2 * C ≤ 4

theorem pi_sq_lo : 9.869 ≤ π ^ 2 := by nlinarith [pi_gt_d4]

theorem sq_le_cut (H : Cut C q R T V) (hB : B4 v ≤ C) (i : Fin n) : v i ^ 2 ≤ q := by
  have h : v i ^ 4 ≤ B4 v := single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  refine le_of_sq_le_sq ?_ H.q0.le
  calc (v i ^ 2) ^ 2 = v i ^ 4 := by ring
    _ ≤ q ^ 2 := (h.trans hB).trans H.hq

/-- Beyond the radius the product is small enough for `1/t⁴ ≤ (2/π)⁴ B`; four pieces. -/
theorem far_point (H : Cut C q R T V) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (ht : 0 < t) (h : π ^ 4 / 16 < B4 v * t ^ 4) :
    |∏ i, cos (t * v i)| / t ^ 4 ≤ B4 v * ((2 / π) ^ 4 * (tp 0 0.33 R t + tp 0 0.156 T t) + C / 16 * tp 0 (1 / 2) V t
      + 1 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) := by
  have hf : 0 ≤ ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (div_nonneg (farb_nonneg _ _) (sq_nonneg _))
  have b0 := B4_nonneg v
  have B0 : 0 < B4 v := b0.lt_of_ne fun h0 => by rw [← h0, zero_mul] at h; have := pi_pos; exact absurd h (not_lt.2 (by positivity))
  have p1 := tp_nonneg 0 0.33 R ht.le
  have p2 := tp_nonneg 0 0.156 T ht.le
  have p3 := tp_nonneg 0 (1 / 2) V ht.le
  have C0 := H.C0
  have t4 : 1 / t ^ 4 ≤ (2 / π) ^ 4 * B4 v := by
    have hp := pi_pos
    rw [div_le_iff₀ (by positivity), div_pow, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rcases le_or_gt (B4 v * t ^ 2) 1.96 with h1 | h1
  · have hRt : R < t := by
      refine lt_of_pow_lt_pow_left₀ 2 ht.le ?_
      have h2 : R ^ 2 * (4 * q) ≤ π ^ 2 := H.hR.trans pi_sq_lo
      have h3 : B4 v * t ^ 4 ≤ (q * t ^ 2) ^ 2 := by
        calc _ ≤ q ^ 2 * t ^ 4 := by gcongr; exact hB.trans H.hq
          _ = _ := by ring
      have h4 : π ^ 2 / 4 < q * t ^ 2 := by
        refine lt_of_pow_lt_pow_left₀ 2 (by have := H.q0; positivity) ?_
        calc _ = π ^ 4 / 16 := by ring
          _ < _ := h.trans_le h3
      have := H.q0
      nlinarith
    have h2 := prod_rate hv h1 (c := 0.33) (by norm_num)
    rw [tp_of_lt hRt, pow_zero, one_mul]
    calc _ = |∏ i, cos (t * v i)| * (1 / t ^ 4) := by ring
      _ ≤ exp (-(0.33 * t ^ 2)) * ((2 / π) ^ 4 * B4 v) := mul_le_mul h2 t4 (by positivity) (exp_pos _).le
      _ = B4 v * ((2 / π) ^ 4 * exp (-(0.33 * t ^ 2))) := by ring
      _ ≤ _ := by refine mul_le_mul_of_nonneg_left ?_ b0; have : 0 ≤ (2 / π) ^ 4 * tp 0 0.156 T t := by positivity
                  have : 0 ≤ C / 16 * tp 0 (1 / 2) V t := by positivity
                  linarith
  rcases le_or_gt (B4 v * t ^ 2) 4 with h2 | h2
  · have hTt : T < t := by
      refine lt_of_pow_lt_pow_left₀ 2 ht.le ?_
      have h3 : B4 v * t ^ 2 ≤ C * t ^ 2 := by gcongr
      have := H.hT
      nlinarith
    have h2 := prod_rate hv h2 (c := 0.156) (by norm_num)
    rw [tp_of_lt hTt, pow_zero, one_mul]
    calc _ = |∏ i, cos (t * v i)| * (1 / t ^ 4) := by ring
      _ ≤ exp (-(0.156 * t ^ 2)) * ((2 / π) ^ 4 * B4 v) := mul_le_mul h2 t4 (by positivity) (exp_pos _).le
      _ = B4 v * ((2 / π) ^ 4 * exp (-(0.156 * t ^ 2))) := by ring
      _ ≤ _ := by refine mul_le_mul_of_nonneg_left ?_ b0; have : 0 ≤ (2 / π) ^ 4 * tp 0 0.33 R t := by positivity
                  have : 0 ≤ C / 16 * tp 0 (1 / 2) V t := by positivity
                  linarith
  · have hVt : V < t := by
      refine lt_of_pow_lt_pow_left₀ 2 ht.le ?_
      have h3 : B4 v * t ^ 2 ≤ C * t ^ 2 := by gcongr
      have := H.hV
      nlinarith
    have h3 : ∑ i, v i ^ 2 * bump |v i| t ≤ exp (-t ^ 2 / 2) + ∑ i, v i ^ 2 * farb |v i| t := by
      calc _ ≤ ∑ i, (v i ^ 2 * exp (-t ^ 2 / 2) + v i ^ 2 * farb |v i| t) := sum_le_sum fun i _ => by
            rw [← mul_add]
            by_cases h0 : v i = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (bump_split (abs_pos.2 h0) ht) (sq_nonneg _)
        _ = _ := by rw [sum_add_distrib, ← sum_mul, hv, one_mul]
    have h4 := (prod_far hv t).trans h3
    have t2 : 1 / t ^ 2 ≤ B4 v / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have eN : exp (-(1 / 2 * t ^ 2)) = exp (-t ^ 2 / 2) := by congr 1; ring
    have eF : ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) = (∑ i, v i ^ 2 * farb |v i| t) * (1 / t ^ 2) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [tp_of_lt hVt, pow_zero, one_mul, eN]
    rw [eF] at hf ⊢
    have N0 := exp_pos (-t ^ 2 / 2)
    have u0 : 0 ≤ 1 / t ^ 2 := by positivity
    generalize ∑ i, v i ^ 2 * farb |v i| t = F at *
    calc _ = |∏ i, cos (t * v i)| * (1 / t ^ 2) * (1 / t ^ 2) := by field_simp
      _ ≤ (exp (-t ^ 2 / 2) + F) * (1 / t ^ 2) * (1 / t ^ 2) := by gcongr
      _ = exp (-t ^ 2 / 2) * (1 / t ^ 2) * (1 / t ^ 2) + F * (1 / t ^ 2) * (1 / t ^ 2) := by ring
      _ ≤ exp (-t ^ 2 / 2) * (C / 4) * (B4 v / 4) + F * (1 / t ^ 2) * (B4 v / 4) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (t2.trans (by linarith)) N0.le) t2 u0 (by positivity)) (mul_le_mul_of_nonneg_left t2 hf)
      _ = B4 v * (C / 16 * exp (-t ^ 2 / 2) + 1 / 4 * (F * (1 / t ^ 2))) := by ring
      _ ≤ _ := by refine mul_le_mul_of_nonneg_left ?_ b0; have : 0 ≤ (2 / π) ^ 4 * (tp 0 0.33 R t + tp 0 0.156 T t) := by positivity
                  linarith

end
end Every.Band
