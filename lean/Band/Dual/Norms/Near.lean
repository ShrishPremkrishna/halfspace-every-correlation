import Band.Dual.Norms.Mink
import Band.Dual.Norms.Draw
import Band.Dual.Norms.Factors2

/-! # The near range of `Pure`, `x² √B ≤ Y_0 √C`: one degree `j = 2l+1` on the ordinary cube -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C B : ℝ} {v : Fin n → ℝ} {M : Mo}

/-- The near range. -/
def Nr (C B : ℝ) : Set ℝ := {x | 0 < x ∧ x ^ 2 * √B ≤ Yo * √C}
theorem Nr_meas (C B : ℝ) : MeasurableSet (Nr C B) :=
  (measurableSet_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun x => x) measurable_const measurable_id).inter
    (measurableSet_le (f := fun x : ℝ => x ^ 2 * √B) (g := fun _ => Yo * √C) (by fun_prop) measurable_const)
theorem Nr_sub (C B : ℝ) : Nr C B ⊆ Set.Ioi 0 := fun _ h => h.1

theorem v_le (v : Fin n → ℝ) (i : Fin n) : v i ^ 2 ≤ √(B4 v) := by
  refine le_sqrt_of_sq_le ?_
  rw [← pow_mul]
  exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
theorem B4_pos (hv : ∑ i, v i ^ 2 = 1) : 0 < B4 v := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, v i ^ 2 ≠ 0 := by by_contra! h; rw [sum_eq_zero h] at hv; norm_num at hv
  exact lt_of_lt_of_le (by have : v i ≠ 0 := fun h => hi (by rw [h]; ring)
                           positivity) (single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i))

/-- `w_S`. -/
def wS (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, v i ^ 2
theorem wS_nonneg (v : Fin n → ℝ) (S : Finset (Fin n)) : 0 ≤ wS v S := sum_nonneg fun _ _ => sq_nonneg _

/-- The quadratic form of the draws in degree `2l+1`. -/
def QO (C : ℝ) (l : ℕ) : ℝ := (2 * l + 1) * √C * As √C ^ (2 * l) + (2 * l + 1) * (2 * l) * C * As √C ^ (2 * l - 1)

theorem As_ge {s : ℝ} (hs : 0 ≤ s) : 1 ≤ As s := by
  have := Yo_pos
  have : 1 ≤ exp (2 * Yo * s / 3) := one_le_exp (by positivity)
  rw [As]; nlinarith

/-- `E[w_S² e^(2 w_S x²/3)]` for the draws, with the ordinary factors. -/
theorem drawO (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) {x : ℝ} (hx : x ∈ Nr C (B4 v)) (l : ℕ) :
    ((2 * l + 1).factorial : ℝ) * lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * (wS v S * exp (wS v S * x ^ 2 / 3))) ^ 2) ≤
      B4 v * QO C l * exp (4 * √C / 3 * x ^ 2 / 2) ^ 2 := by
  have B0 := B4_pos hv
  have C0 : 0 < C := by linarith
  set t := √(B4 v) with ht
  have t0 : 0 < t := sqrt_pos.2 B0
  have t2 : t ^ 2 = B4 v := sq_sqrt B0.le
  have tC : t ≤ √C := sqrt_le_sqrt hB
  set h := 2 * x ^ 2 / 3 with hh
  have h0 : 0 ≤ h := by positivity
  set e := exp (h * t) with he
  have e1 : 1 ≤ e := one_le_exp (by positivity)
  have b0 (i : Fin n) : 0 ≤ v i ^ 2 := sq_nonneg _
  have be (i : Fin n) : exp (h * v i ^ 2) ≤ e := exp_le_exp.2 (mul_le_mul_of_nonneg_left (v_le v i) h0)
  set c : Fin n → ℝ := fun i => v i ^ 2 * exp (h * v i ^ 2) with hc
  have c0 (i : Fin n) : 0 ≤ c i := mul_nonneg (b0 i) (exp_pos _).le
  have D : ∑ i, (v i ^ 2) ^ 2 * v i ^ 2 ≤ t * B4 v := by
    rw [B4, mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [show (v i ^ 2) ^ 2 * v i ^ 2 = v i ^ 2 * v i ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (v_le v i) (by positivity)
  have s1 : ∑ i, (v i ^ 2) ^ 2 * c i ≤ t * B4 v * e := by
    calc _ ≤ ∑ i, (v i ^ 2) ^ 2 * v i ^ 2 * e := sum_le_sum fun i _ => by rw [hc]; simp only; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (be i) (by positivity)
      _ = (∑ i, (v i ^ 2) ^ 2 * v i ^ 2) * e := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right D (by positivity)
  have s2 : ∑ i, v i ^ 2 * c i ≤ B4 v * e := by
    rw [B4, sum_mul]; refine sum_le_sum fun i _ => ?_
    rw [hc]; simp only; rw [← mul_assoc, show v i ^ 2 * v i ^ 2 = v i ^ 4 by ring]; exact mul_le_mul_of_nonneg_left (be i) (by positivity)
  have s3 : ∑ i, c i ≤ As √C := by
    have sec (i : Fin n) : c i ≤ v i ^ 2 + v i ^ 4 * ((e - 1) / t) := by
      have k1 : 0 ≤ 1 - v i ^ 2 / t := by rw [sub_nonneg, div_le_one t0]; exact v_le v i
      have k2 : 0 ≤ v i ^ 2 / t := by positivity
      have k := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (h * t)) k1 k2 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at k
      rw [show v i ^ 2 / t * (h * t) = h * v i ^ 2 by field_simp] at k
      calc c i = v i ^ 2 * exp (h * v i ^ 2) := rfl
        _ ≤ v i ^ 2 * (1 - v i ^ 2 / t + v i ^ 2 / t * e) := mul_le_mul_of_nonneg_left k (b0 i)
        _ = _ := by ring
    calc _ ≤ ∑ i, (v i ^ 2 + v i ^ 4 * ((e - 1) / t)) := sum_le_sum fun i _ => sec i
      _ = 1 + t * (e - 1) := by rw [sum_add_distrib, hv, ← sum_mul, show ∑ i, v i ^ 4 = t ^ 2 by rw [t2]; rfl]; field_simp
      _ ≤ _ := by
        rw [As]
        have : e ≤ exp (2 * Yo * √C / 3) := exp_le_exp.2 (by rw [hh]; linarith [hx.2])
        have := mul_le_mul tC (sub_le_sub_right this 1) (by linarith) (sqrt_nonneg C)
        linarith
  have k := draw2 (b := fun i => v i ^ 2) c0 b0 (2 * l + 1)
  have cs0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => c0 i
  have e' : lv (2 * l + 1) (fun S => (∏ i ∈ S, c i) * (∑ i ∈ S, v i ^ 2) ^ 2) = lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * (wS v S * exp (wS v S * x ^ 2 / 3))) ^ 2) := by
    refine sum_congr rfl fun S _ => ?_
    simp only [hc]
    rw [prod_mul_distrib, ← exp_sum, ← mul_sum, prod_pow, mul_pow, mul_pow, ← exp_natCast_mul, wS]
    rw [show ((2 : ℕ) : ℝ) * ((∑ i ∈ S, v i ^ 2) * x ^ 2 / 3) = h * ∑ i ∈ S, v i ^ 2 by rw [hh]; push_cast; ring]; ring
  rw [e'] at k
  refine k.trans ?_
  have A1 := As_ge (sqrt_nonneg C)
  have ee : e ^ 2 ≤ exp (4 * √C / 3 * x ^ 2 / 2) ^ 2 := by
    refine pow_le_pow_left₀ (by linarith) (exp_le_exp.2 ?_) 2
    rw [hh]; have := mul_le_mul_of_nonneg_right tC (sq_nonneg x); linarith
  have q1 : ((2 * l + 1 : ℕ) : ℝ) * (∑ i, (v i ^ 2) ^ 2 * c i) * (∑ i, c i) ^ (2 * l + 1 - 1) ≤ B4 v * ((2 * l + 1) * √C * As √C ^ (2 * l)) * e ^ 2 := by
    rw [Nat.add_sub_cancel]; push_cast
    calc _ ≤ (2 * (l : ℝ) + 1) * (√C * B4 v * e) * As √C ^ (2 * l) := by gcongr; exact s1.trans (by gcongr)
      _ = B4 v * ((2 * l + 1) * √C * As √C ^ (2 * l)) * e := by ring
      _ ≤ _ := by refine mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have q2 : ((2 * l + 1 : ℕ) : ℝ) * ((2 * l + 1 : ℕ) - 1) * (∑ i, v i ^ 2 * c i) ^ 2 * (∑ i, c i) ^ (2 * l + 1 - 2) ≤ B4 v * ((2 * l + 1) * (2 * l) * C * As √C ^ (2 * l - 1)) * e ^ 2 := by
    rw [show 2 * l + 1 - 2 = 2 * l - 1 by omega]; push_cast; rw [add_sub_cancel_right]
    have : 0 ≤ ∑ i, v i ^ 2 * c i := sum_nonneg fun i _ => mul_nonneg (b0 i) (c0 i)
    calc _ ≤ (2 * (l : ℝ) + 1) * (2 * l) * (B4 v * e) ^ 2 * As √C ^ (2 * l - 1) := by gcongr
      _ = B4 v * ((2 * l + 1) * (2 * l) * B4 v * As √C ^ (2 * l - 1)) * e ^ 2 := by ring
      _ ≤ _ := by gcongr
  have Q0 : 0 ≤ QO C l := by rw [QO]; positivity
  calc _ ≤ B4 v * QO C l * e ^ 2 := by rw [QO]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left ee (by positivity)

end
end Every.Band.Dual.Nrm
