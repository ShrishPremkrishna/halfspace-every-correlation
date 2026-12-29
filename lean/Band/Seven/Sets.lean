import Mathlib

/-! # Sums over the `k`-sets of products of numbers `x i ≥ 0` with sum 1 (the norms of the degree-seven test)

`es x k s w = ∑_{A ⊆ s, |A| = k} w(A) ∏_A x`. -/
namespace Every.Band.Sets
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type*} [DecidableEq ι] {x : ι → ℝ}

def es (x : ι → ℝ) (k : ℕ) (s : Finset ι) (w : Finset ι → ℝ) : ℝ := ∑ A ∈ powersetCard k s, w A * ∏ i ∈ A, x i
def e1 (x : ι → ℝ) (k : ℕ) (s : Finset ι) : ℝ := es x k s fun _ => 1

theorem es_mono (hx : ∀ i, 0 ≤ x i) {k : ℕ} {s : Finset ι} {w w' : Finset ι → ℝ} (h : ∀ A, A ⊆ s → A.card = k → w A ≤ w' A) : es x k s w ≤ es x k s w' :=
  sum_le_sum fun A hA => mul_le_mul_of_nonneg_right (h A (mem_powersetCard.1 hA).1 (mem_powersetCard.1 hA).2) (prod_nonneg fun i _ => hx i)
theorem es_add {k : ℕ} {s : Finset ι} (w w' : Finset ι → ℝ) : (es x k s fun A => w A + w' A) = es x k s w + es x k s w' := by
  simp only [es, add_mul, sum_add_distrib]
theorem es_mul {k : ℕ} {s : Finset ι} (c : ℝ) (w : Finset ι → ℝ) : (es x k s fun A => c * w A) = c * es x k s w := by
  simp only [es, mul_assoc, mul_sum]
theorem es_const {k : ℕ} {s : Finset ι} (c : ℝ) : (es x k s fun _ => c) = c * e1 x k s := by
  rw [e1, ← es_mul]; simp
theorem es_nonneg (hx : ∀ i, 0 ≤ x i) {k : ℕ} {s : Finset ι} {w : Finset ι → ℝ} (h : ∀ A, 0 ≤ w A) : 0 ≤ es x k s w :=
  sum_nonneg fun A _ => mul_nonneg (h A) (prod_nonneg fun i _ => hx i)
theorem e1_nonneg (hx : ∀ i, 0 ≤ x i) (k : ℕ) (s : Finset ι) : 0 ≤ e1 x k s := es_nonneg hx fun _ => zero_le_one

/-- Take one element out. -/
theorem es_out (k : ℕ) (s : Finset ι) (h : ι → Finset ι → ℝ) : (es x (k + 1) s fun A => ∑ i ∈ A, h i (A.erase i)) = ∑ i ∈ s, x i * es x k (s.erase i) (h i) := by
  simp only [es, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1.erase p.2⟩) (fun q _ => ⟨insert q.1 q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact ⟨h1 h3, erase_subset_erase _ h1, by rw [card_erase_of_mem h3, h2]; rfl⟩
  · rintro ⟨i, T⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    have h4 : i ∉ T := fun h => (mem_erase.1 (h2 h)).1 rfl
    exact ⟨⟨insert_subset h1 (h2.trans (erase_subset _ _)), by rw [card_insert_of_notMem h4, h3]⟩, mem_insert_self _ _⟩
  · rintro ⟨A, i⟩ hp
    simp only [mem_sigma] at hp
    simp [insert_erase hp.2]
  · rintro ⟨i, T⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    have h4 : i ∉ T := fun h => (mem_erase.1 (hp.2.1 h)).1 rfl
    simp [erase_insert h4]
  · rintro ⟨A, i⟩ hp
    simp only [mem_sigma] at hp
    simp only
    rw [← mul_prod_erase A x hp.2]; ring

theorem es_sum (k : ℕ) (s : Finset ι) (h : ι → ℝ) : (es x (k + 1) s fun A => ∑ i ∈ A, h i) = ∑ i ∈ s, x i * h i * e1 x k (s.erase i) := by
  rw [es_out k s fun i _ => h i]; exact sum_congr rfl fun i _ => by rw [es_const, mul_assoc]

theorem e1_zero (s : Finset ι) : e1 x 0 s = 1 := by simp [e1, es]

/-- `k! [1]_k ≤ (∑ x)^k`. -/
theorem e1_le (hx : ∀ i, 0 ≤ x i) (k : ℕ) : ∀ s : Finset ι, k.factorial * e1 x k s ≤ (∑ i ∈ s, x i) ^ k := by
  induction k with
  | zero => intro s; simp [e1_zero]
  | succ k ih =>
    intro s
    have h := es_sum (x := x) k s fun _ => 1
    have h2 : (es x (k + 1) s fun A => ∑ _i ∈ A, (1 : ℝ)) = (k + 1) * e1 x (k + 1) s := by
      rw [← es_const]; refine sum_congr rfl fun A hA => ?_
      simp only [sum_const, (mem_powersetCard.1 hA).2]; simp
    rw [h2] at h
    rw [Nat.factorial_succ]; push_cast
    rw [show ((k : ℝ) + 1) * k.factorial * e1 x (k + 1) s = k.factorial * ((k + 1) * e1 x (k + 1) s) by ring, h, mul_sum, pow_succ, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h3 := ih (s.erase i)
    have h4 : ∑ j ∈ s.erase i, x j ≤ ∑ j ∈ s, x j := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hx j
    have h5 := h3.trans (pow_le_pow_left₀ (sum_nonneg fun j _ => hx j) h4 k)
    calc _ = k.factorial * e1 x k (s.erase i) * x i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (hx i)

theorem es_insert (k : ℕ) {a : ι} {s : Finset ι} (h : a ∉ s) : e1 x (k + 1) (insert a s) = e1 x (k + 1) s + x a * e1 x k s := by
  unfold e1 es
  rw [powersetCard_succ_insert h, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun A hA => ?_
    rw [prod_insert fun ha => h ((mem_powersetCard.1 hA).1 ha)]; ring
  · intro A hA B hB hAB
    have ha := fun ha => h ((mem_powersetCard.1 hA).1 ha)
    have hb := fun hb => h ((mem_powersetCard.1 hB).1 hb)
    rw [← erase_insert ha, ← erase_insert hb]; exact congrArg (·.erase a) hAB
  · rw [disjoint_left]
    intro A hA hB
    obtain ⟨B, -, rfl⟩ := mem_image.1 hB
    exact h ((mem_powersetCard.1 hA).1 (mem_insert_self _ _))
theorem e1_empty (k : ℕ) : e1 x (k + 1) ∅ = 0 := by rw [e1, es, powersetCard_eq_empty.2 (by simp), sum_empty]

/-- Newton's identities, sizes 1 to 7. -/
theorem newton (s : Finset ι) : ∀ p : ℕ → ℝ, (∀ k, p k = ∑ i ∈ s, x i ^ k) →
    e1 x 1 s = p 1 ∧ 2 * e1 x 2 s = p 1 ^ 2 - p 2 ∧ 6 * e1 x 3 s = p 1 ^ 3 - 3 * p 1 * p 2 + 2 * p 3 ∧
    24 * e1 x 4 s = p 1 ^ 4 - 6 * p 1 ^ 2 * p 2 + 8 * p 1 * p 3 + 3 * p 2 ^ 2 - 6 * p 4 ∧
    120 * e1 x 5 s = p 1 ^ 5 - 10 * p 1 ^ 3 * p 2 + 20 * p 1 ^ 2 * p 3 + 15 * p 1 * p 2 ^ 2 - 30 * p 1 * p 4 - 20 * p 2 * p 3 + 24 * p 5 ∧
    720 * e1 x 6 s = p 1 ^ 6 - 15 * p 1 ^ 4 * p 2 + 40 * p 1 ^ 3 * p 3 + 45 * p 1 ^ 2 * p 2 ^ 2 - 90 * p 1 ^ 2 * p 4 - 120 * p 1 * p 2 * p 3 + 144 * p 1 * p 5
      - 15 * p 2 ^ 3 + 90 * p 2 * p 4 + 40 * p 3 ^ 2 - 120 * p 6 ∧
    5040 * e1 x 7 s = p 1 ^ 7 - 21 * p 1 ^ 5 * p 2 + 70 * p 1 ^ 4 * p 3 + 105 * p 1 ^ 3 * p 2 ^ 2 - 210 * p 1 ^ 3 * p 4 - 420 * p 1 ^ 2 * p 2 * p 3 + 504 * p 1 ^ 2 * p 5
      - 105 * p 1 * p 2 ^ 3 + 280 * p 1 * p 3 ^ 2 + 630 * p 1 * p 2 * p 4 - 840 * p 1 * p 6 + 210 * p 2 ^ 2 * p 3 - 504 * p 2 * p 5 - 420 * p 3 * p 4 + 720 * p 7 := by
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    have h : ∀ k, p (k + 1) = 0 := fun k => by rw [hp]; simp
    simp [e1_empty, h 0, h 1, h 2, h 3, h 4, h 5, h 6]
  | insert a s h ih =>
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (fun k => ∑ i ∈ s, x i ^ k) fun _ => rfl
    have hq : ∀ k, p k = x a ^ k + ∑ i ∈ s, x i ^ k := fun k => by rw [hp, sum_insert h]
    simp only [es_insert _ h, hq, e1_zero]
    generalize ∑ i ∈ s, x i ^ 1 = p1 at *
    generalize ∑ i ∈ s, x i ^ 2 = p2 at *
    generalize ∑ i ∈ s, x i ^ 3 = p3 at *
    generalize ∑ i ∈ s, x i ^ 4 = p4 at *
    generalize ∑ i ∈ s, x i ^ 5 = p5 at *
    generalize ∑ i ∈ s, x i ^ 6 = p6 at *
    generalize ∑ i ∈ s, x i ^ 7 = p7 at *
    refine ⟨by linear_combination h1, by linear_combination h2 + 2 * x a * h1, by linear_combination h3 + 3 * x a * h2, by linear_combination h4 + 4 * x a * h3,
      by linear_combination h5 + 5 * x a * h4, by linear_combination h6 + 6 * x a * h5, by linear_combination h7 + 7 * x a * h6⟩

end
end Every.Band.Sets
