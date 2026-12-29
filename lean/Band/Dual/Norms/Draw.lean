import Mathlib

/-! # Sums over the sets of a given size: the independent draws -/
namespace Every.Band.Dual
open Finset
noncomputable section
variable {n : ℕ} {c g b : Fin n → ℝ}

/-- The sum over the sets of size `k`. -/
def lv (k : ℕ) (f : Finset (Fin n) → ℝ) : ℝ := ∑ S ∈ powersetCard k univ, f S

theorem lv_mono {k : ℕ} {f f' : Finset (Fin n) → ℝ} (h : ∀ S : Finset (Fin n), S.card = k → f S ≤ f' S) : lv k f ≤ lv k f' :=
  sum_le_sum fun S hS => h S (mem_powersetCard.1 hS).2
theorem lv_nonneg {k : ℕ} {f : Finset (Fin n) → ℝ} (h : ∀ S, 0 ≤ f S) : 0 ≤ lv k f := sum_nonneg fun S _ => h S

/-- Mark one index of `S`. -/
theorem mark (k : ℕ) (φ : Fin n → Finset (Fin n) → ℝ) :
    lv (k + 1) (fun S => ∑ i ∈ S, φ i (S.erase i)) = ∑ i, ∑ S ∈ powersetCard k univ with i ∉ S, φ i S := by
  rw [lv, sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1.erase x.2⟩) (fun x _ => ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_univ, mem_filter] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, notMem_erase i S⟩
  · rintro ⟨i, S⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_univ, mem_filter] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], mem_insert_self i S⟩
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨i, S⟩ h
    simp only [mem_sigma, mem_filter] at h
    simp only [erase_insert h.2.2]
  · rintro ⟨S, i⟩ _; rfl

theorem mark_le (k : ℕ) {φ : Fin n → Finset (Fin n) → ℝ} (h : ∀ i S, 0 ≤ φ i S) :
    lv (k + 1) (fun S => ∑ i ∈ S, φ i (S.erase i)) ≤ ∑ i, lv k (φ i) := by
  rw [mark]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => h i S

theorem prod_pull (c : Fin n → ℝ) {i : Fin n} {S : Finset (Fin n)} (h : i ∈ S) : ∏ j ∈ S, c j = c i * ∏ j ∈ S.erase i, c j := (mul_prod_erase S c h).symm

theorem one_mark (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, 0 ≤ g i) (k : ℕ) :
    lv (k + 1) (fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, g i) ≤ (∑ i, g i * c i) * lv k fun S => ∏ i ∈ S, c i := by
  have e : lv (k + 1) (fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, g i) = lv (k + 1) fun S => ∑ i ∈ S, g i * c i * ∏ j ∈ S.erase i, c j :=
    sum_congr rfl fun S _ => by beta_reduce; rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [prod_pull c hi]; ring
  rw [e]
  refine (mark_le k (φ := fun i S => g i * c i * ∏ j ∈ S, c j) fun i S => mul_nonneg (mul_nonneg (hg i) (hc i)) (prod_nonneg fun j _ => hc j)).trans (le_of_eq ?_)
  rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [lv, lv, mul_sum]

/-- `j!` times the elementary symmetric sum is at most the power of the sum. -/
theorem draw0 (hc : ∀ i, 0 ≤ c i) : ∀ k : ℕ, (k.factorial : ℝ) * lv k (fun S => ∏ i ∈ S, c i) ≤ (∑ i, c i) ^ k
  | 0 => by simp [lv]
  | k + 1 => by
    have h := one_mark hc (g := fun _ => 1) (fun _ => zero_le_one) k
    have e : lv (k + 1) (fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, (1 : ℝ)) = (k + 1) * lv (k + 1) fun S => ∏ i ∈ S, c i := by
      rw [lv, lv, mul_sum]; refine sum_congr rfl fun S hS => ?_
      rw [sum_const, (mem_powersetCard.1 hS).2]; simp; ring
    rw [e] at h
    simp only [one_mul] at h
    have s0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc i
    calc _ = (k.factorial : ℝ) * ((k + 1) * lv (k + 1) fun S => ∏ i ∈ S, c i) := by rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (k.factorial : ℝ) * ((∑ i, c i) * lv k fun S => ∏ i ∈ S, c i) := by gcongr
      _ = (∑ i, c i) * ((k.factorial : ℝ) * lv k fun S => ∏ i ∈ S, c i) := by ring
      _ ≤ (∑ i, c i) * (∑ i, c i) ^ k := mul_le_mul_of_nonneg_left (draw0 hc k) s0
      _ = _ := by ring

theorem draw1 (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, 0 ≤ g i) (k : ℕ) :
    (k.factorial : ℝ) * lv k (fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, g i) ≤ k * (∑ i, g i * c i) * (∑ i, c i) ^ (k - 1) := by
  rcases k with - | k
  · simp [lv]
  have h := one_mark hc hg k
  have g0 : 0 ≤ ∑ i, g i * c i := sum_nonneg fun i _ => mul_nonneg (hg i) (hc i)
  calc _ = ((k : ℝ) + 1) * k.factorial * lv (k + 1) fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, g i := by rw [Nat.factorial_succ]; push_cast; ring
    _ ≤ ((k : ℝ) + 1) * k.factorial * ((∑ i, g i * c i) * lv k fun S => ∏ i ∈ S, c i) := by gcongr
    _ = ((k : ℝ) + 1) * (∑ i, g i * c i) * (k.factorial * lv k fun S => ∏ i ∈ S, c i) := by ring
    _ ≤ _ := by rw [Nat.add_sub_cancel]; push_cast; exact mul_le_mul_of_nonneg_left (draw0 hc k) (by positivity)

/-- `E w_S²` for the draws, with any nonnegative factors. -/
theorem draw2 (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, 0 ≤ b i) (k : ℕ) :
    (k.factorial : ℝ) * lv k (fun S => (∏ i ∈ S, c i) * (∑ i ∈ S, b i) ^ 2) ≤
      k * (∑ i, b i ^ 2 * c i) * (∑ i, c i) ^ (k - 1) + k * (k - 1) * (∑ i, b i * c i) ^ 2 * (∑ i, c i) ^ (k - 2) := by
  rcases k with - | k
  · simp [lv]
  have b0 : 0 ≤ ∑ i, b i * c i := sum_nonneg fun i _ => mul_nonneg (hb i) (hc i)
  have e : lv (k + 1) (fun S => (∏ i ∈ S, c i) * (∑ i ∈ S, b i) ^ 2) =
      lv (k + 1) (fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, b i ^ 2) + lv (k + 1) fun S => ∑ i ∈ S, b i * c i * ((∏ j ∈ S.erase i, c j) * ∑ j ∈ S.erase i, b j) := by
    rw [lv, lv, lv, ← sum_add_distrib]; refine sum_congr rfl fun S _ => ?_
    rw [mul_sum, ← sum_add_distrib, sq, sum_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [prod_pull c hi, ← add_sum_erase S b hi]; ring
  have h2 : lv (k + 1) (fun S => ∑ i ∈ S, b i * c i * ((∏ j ∈ S.erase i, c j) * ∑ j ∈ S.erase i, b j)) ≤ (∑ i, b i * c i) * lv k fun S => (∏ i ∈ S, c i) * ∑ i ∈ S, b i := by
    refine (mark_le k (φ := fun i S => b i * c i * ((∏ j ∈ S, c j) * ∑ j ∈ S, b j)) fun i S => mul_nonneg (mul_nonneg (hb i) (hc i)) (mul_nonneg (prod_nonneg fun j _ => hc j) (sum_nonneg fun j _ => hb j))).trans (le_of_eq ?_)
    rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [lv, lv, mul_sum]
  have h1 := draw1 hc (g := fun i => b i ^ 2) (fun i => sq_nonneg _) (k + 1)
  have h3 := mul_le_mul_of_nonneg_left (draw1 hc hb k) (show 0 ≤ ((k : ℝ) + 1) * ∑ i, b i * c i by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (k + 1).factorial by positivity)
  rw [e, mul_add]
  refine add_le_add h1 (h4.trans (le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))))
  · rw [Nat.factorial_succ]; push_cast; ring
  · rw [show k + 1 - 2 = k - 1 by omega]; push_cast; ring

end
end Every.Band.Dual
