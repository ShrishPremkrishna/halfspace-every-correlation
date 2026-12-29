import Below.Small.MomErr
import Band.Dual.Signed.Collide

/-! # The two alternating sums of the Hermite coefficients: all terms of the orders zero and two cancel -/
namespace Every.Band.Small
open Real Finset Every.Erasure
open scoped Nat
noncomputable section

def pp (c : ℝ) (h : ℕ) : ℝ := ∏ i ∈ range h, (c + 2 * i)

theorem pp_succ' (c : ℝ) (h : ℕ) : pp c (h + 1) = c * pp (c + 2) h := by
  rw [pp, prod_range_succ', pp, mul_comm]; congr 1
  · push_cast; ring
  · exact prod_congr rfl fun i _ => by push_cast; ring
theorem pp_pos {c : ℝ} (hc : 0 < c) (h : ℕ) : 0 < pp c h := prod_pos fun i _ => by positivity
theorem dbl_pp : ∀ h, dbl h = pp 1 h
  | 0 => by simp [dbl, pp]
  | h + 1 => by rw [dbl, dbl_pp h, pp, pp, prod_range_succ]; ring
theorem dbl_pp3 (h : ℕ) : dbl (h + 1) = pp 3 h := by rw [dbl_pp, pp_succ']; norm_num

theorem alt_sum (m : ℕ) : ∀ c : ℝ, 0 < c → 2 * m + c - 2 ≠ 0 →
    ∑ h ∈ range (m + 1), (-1) ^ h / (2 ^ (m - h) * ((m - h)! : ℝ) * pp c h) = (c - 2) / ((2 * m + c - 2) * (2 ^ m * (m ! : ℝ))) := by
  induction m with
  | zero => intro c _ h; simp [pp] at h ⊢; rw [div_self h]
  | succ m ih =>
    intro c hc h
    have h' : 2 * (m : ℝ) + (c + 2) - 2 ≠ 0 := by push_cast at h; intro h0; exact h (by linarith)
    have := ih (c + 2) (by linarith) h'
    rw [sum_range_succ']
    have e : ∀ k ∈ range (m + 1), (-1 : ℝ) ^ (k + 1) / (2 ^ (m + 1 - (k + 1)) * ((m + 1 - (k + 1))! : ℝ) * pp c (k + 1)) =
        -(1 / c) * ((-1) ^ k / (2 ^ (m - k) * ((m - k)! : ℝ) * pp (c + 2) k)) := fun k _ => by
      have := (pp_pos (show 0 < c + 2 by linarith) k).ne'
      rw [pp_succ', Nat.add_sub_add_right, pow_succ]; field_simp
    rw [sum_congr rfl e, ← mul_sum, this]
    simp only [pp, range_zero, prod_empty, pow_zero, Nat.sub_zero, mul_one]
    rw [Nat.factorial_succ]; push_cast at h ⊢
    have h2 : 2 * ((m : ℝ) + 1) + c - 2 ≠ 0 := h
    have h3 : (m ! : ℝ) ≠ 0 := by positivity
    rw [show 2 * (m : ℝ) + (c + 2) - 2 = 2 * (m + 1) + c - 2 by ring, pow_succ]
    field_simp; ring

/-- The order zero. -/
theorem alt0 (m : ℕ) : ∑ h ∈ range (m + 1), (-1) ^ h / (2 ^ (m - h) * ((m - h)! : ℝ) * dbl (h + 1)) = 1 / ((2 * m + 1) * (2 ^ m * (m ! : ℝ))) := by
  have := alt_sum m 3 (by norm_num) (by have : (0 : ℝ) ≤ m := by positivity
                                        intro h; linarith)
  simp only [← dbl_pp3] at this; rw [this]; congr 1 <;> ring

/-- The order two, `m ≥ 1`. -/
theorem alt2 (m : ℕ) : ∑ h ∈ range (m + 1), (-1) ^ (h + 1) / (2 ^ (m - h) * ((m - h)! : ℝ) * dbl h) = 1 / ((2 * m - 1) * (2 ^ m * (m ! : ℝ))) := by
  have h0 : 2 * (m : ℝ) + 1 - 2 ≠ 0 := by
    intro h; have h1 : 2 * (m : ℝ) = 1 := by linarith
    have : 2 * m = 1 := by exact_mod_cast h1
    omega
  have := alt_sum m 1 (by norm_num) h0
  simp only [← dbl_pp] at this
  have e : ∀ h ∈ range (m + 1), (-1 : ℝ) ^ (h + 1) / (2 ^ (m - h) * ((m - h)! : ℝ) * dbl h) = -((-1) ^ h / (2 ^ (m - h) * ((m - h)! : ℝ) * dbl h)) := fun h _ => by
    rw [pow_succ]; ring
  rw [sum_congr rfl e, sum_neg_distrib, this, show 2 * (m : ℝ) + 1 - 2 = 2 * m - 1 by ring, ← neg_div]; norm_num

end
end Every.Band.Small
