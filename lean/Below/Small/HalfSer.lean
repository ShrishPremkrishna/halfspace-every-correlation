import Below.Small.Alt
import Erasure.Levels

/-! # Partial sums of `∑_m 4^{-m} (2m-1)!! / (2^{m-h} (m-h)!)` -/
namespace Every.Band.Small
open Real Finset Every.Erasure
open scoped Nat
noncomputable section

/-- `(c)_i / (2^i i!) 4^{-i}`, with steps of two. -/
def ha (c : ℝ) (i : ℕ) : ℝ := pp c i / (2 ^ i * (i ! : ℝ)) * (1 / 4) ^ i

theorem ha_nonneg {c : ℝ} (hc : 0 < c) (i : ℕ) : 0 ≤ ha c i := by have := pp_pos hc i; unfold ha; positivity

/-- Pascal: `(1 - x) F_{c+2} = F_c`. -/
theorem ha_pascal (c : ℝ) (i : ℕ) : ha (c + 2) (i + 1) = ha c (i + 1) + 1 / 4 * ha (c + 2) i := by
  have e1 : pp (c + 2) (i + 1) = pp (c + 2) i * (c + 2 + 2 * i) := by rw [pp, prod_range_succ, ← pp]
  have e2 : pp c (i + 1) = c * pp (c + 2) i := pp_succ' c i
  have : (i ! : ℝ) ≠ 0 := by positivity
  rw [ha, ha, ha, e1, e2, Nat.factorial_succ, pow_succ, pow_succ]; push_cast; field_simp; ring

theorem ha_zero (c : ℝ) : ha c 0 = 1 := by simp [ha, pp]

theorem ha_step {c : ℝ} (hc : 0 < c) (L : ℕ) : ∑ i ∈ range (L + 1), ha (c + 2) i ≤ 4 / 3 * ∑ i ∈ range (L + 1), ha c i := by
  have h : ∀ L, 3 / 4 * ∑ i ∈ range (L + 1), ha (c + 2) i = ∑ i ∈ range (L + 1), ha c i - 1 / 4 * ha (c + 2) L := fun L => by
    induction L with
    | zero => simp [ha_zero]; norm_num
    | succ L ih => rw [sum_range_succ, mul_add, ih, sum_range_succ _ (L + 1), ha_pascal]; ring
  have := h L
  have := ha_nonneg (show 0 < c + 2 by linarith) L
  linarith

/-- `∑ ≤ 2 / √3 < 1.1548`. -/
theorem ha_one (L : ℕ) : ∑ i ∈ range L, ha 1 i ≤ 1.1548 := by
  have r : ∀ i, ha 1 (i + 1) ≤ 1 / 4 * ha 1 i := fun i => by
    have e1 : pp 1 (i + 1) = pp 1 i * (1 + 2 * i) := by rw [pp, prod_range_succ, ← pp]
    have h0 := ha_nonneg (show (0 : ℝ) < 1 by norm_num) i
    have : ha 1 (i + 1) = 1 / 4 * ha 1 i * ((1 + 2 * i) / (2 * i + 2)) := by
      have : (i ! : ℝ) ≠ 0 := by positivity
      rw [ha, ha, e1, Nat.factorial_succ, pow_succ, pow_succ]; push_cast; field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  have h2 := sum_geo (u := fun i => ha 1 (i + 5)) (r := 1 / 4) (fun i => ha_nonneg (by norm_num) _) (by norm_num) (by norm_num) (fun i => r (i + 5)) L
  have h3 : ∑ i ∈ range L, ha 1 i ≤ ∑ i ∈ range (5 + L), ha 1 i := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => ha_nonneg (by norm_num) _
  rw [sum_range_add] at h3
  simp only [add_comm 5] at h3
  have h4 : ∑ i ∈ range 5, ha 1 i ≤ 1.15439 := by simp only [ha, pp]; norm_num [sum_range_succ, prod_range_succ, Nat.factorial]
  have h5 : ha 1 5 ≤ 0.000241 := by simp only [ha, pp]; norm_num [prod_range_succ, Nat.factorial]
  simp only [zero_add] at h2; norm_num at h2 h4 h5 ⊢; linarith

theorem ha_all (h L : ℕ) : ∑ i ∈ range L, ha (1 + 2 * h) i ≤ (4 / 3) ^ h * 1.1548 := by
  induction h with
  | zero => simpa using ha_one L
  | succ h ih =>
    rcases L with _ | L
    · simp; positivity
    have := ha_step (show (0 : ℝ) < 1 + 2 * h by positivity) L
    rw [show (1 : ℝ) + 2 * (h + 1 : ℕ) = 1 + 2 * h + 2 by push_cast; ring, pow_succ]
    refine this.trans ?_; linarith

/-- `W_{m h} = (2m-1)!! / (2^{m-h} (m-h)!)`. -/
def Wm (m h : ℕ) : ℝ := dbl m / (2 ^ (m - h) * ((m - h)! : ℝ))
theorem Wm_pos (m h : ℕ) : 0 < Wm m h := by have := dbl_pp m ▸ pp_pos (show (0 : ℝ) < 1 by norm_num) m; unfold Wm; positivity

theorem dbl_split (h i : ℕ) : dbl (h + i) = dbl h * pp (1 + 2 * h) i := by
  rw [dbl_pp, dbl_pp, pp, prod_range_add, pp, pp]; congr 1
  exact prod_congr rfl fun j _ => by push_cast; ring

theorem Wm_ha (h i : ℕ) : (1 / 4) ^ (h + i) * Wm (h + i) h = dbl h * (1 / 4) ^ h * ha (1 + 2 * h) i := by
  rw [Wm, dbl_split, Nat.add_sub_cancel_left, ha, pow_add]; ring

theorem dbl_nn (h : ℕ) : 0 < dbl h := dbl_pp h ▸ pp_pos (show (0 : ℝ) < 1 by norm_num) h

/-- `φ_h` from its first term on. -/
theorem phi_all (h N : ℕ) : ∑ m ∈ Ico h N, (1 / 4) ^ m * Wm m h ≤ dbl h * (1 / 3) ^ h * 1.1548 := by
  rw [sum_Ico_eq_sum_range]
  simp only [Wm_ha]; rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left (ha_all h (N - h)) (show 0 ≤ dbl h * (1 / 4) ^ h by have := dbl_nn h; positivity)
  refine this.trans (le_of_eq ?_)
  rw [show (1 / 3 : ℝ) ^ h = (1 / 4) ^ h * (4 / 3) ^ h by rw [← mul_pow]; norm_num]; ring

/-- The sums from `m = 3` on for `h = 0, 1, 2`. -/
theorem phi0 {N : ℕ} (hN : 3 ≤ N) : ∑ m ∈ Ico 3 N, (1 / 4) ^ m * Wm m 0 ≤ 0.0064 := by
  have h := phi_all 0 N
  rw [← sum_Ico_consecutive _ (by omega : 0 ≤ 3) hN] at h
  have e : ∑ m ∈ Ico 0 3, (1 / 4 : ℝ) ^ m * Wm m 0 = 1 + 1 / 8 + 3 / 128 := by
    rw [← range_eq_Ico]; norm_num [sum_range_succ, Wm, dbl, Nat.factorial]
  rw [e] at h; norm_num [dbl] at h ⊢; linarith
theorem phi1 {N : ℕ} (hN : 3 ≤ N) : ∑ m ∈ Ico 3 N, (1 / 4) ^ m * Wm m 1 ≤ 0.0412 := by
  have h := phi_all 1 N
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 3) hN] at h
  have e : ∑ m ∈ Ico 1 3, (1 / 4 : ℝ) ^ m * Wm m 1 = 11 / 32 := by norm_num [sum_Ico_succ_top, Wm, dbl, Nat.factorial]
  rw [e] at h; norm_num [dbl] at h ⊢; linarith
theorem phi2 {N : ℕ} (hN : 3 ≤ N) : ∑ m ∈ Ico 3 N, (1 / 4) ^ m * Wm m 2 ≤ 0.1975 := by
  have h := phi_all 2 N
  rw [← sum_Ico_consecutive _ (by omega : 2 ≤ 3) hN] at h
  have e : ∑ m ∈ Ico 2 3, (1 / 4 : ℝ) ^ m * Wm m 2 = 3 / 16 := by norm_num [sum_Ico_succ_top, Wm, dbl, Nat.factorial]
  rw [e] at h; norm_num [dbl] at h ⊢; linarith

end
end Every.Band.Small
