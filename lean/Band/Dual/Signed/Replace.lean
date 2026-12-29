import Mathlib

/-! # Replacing the factors `F` by `T ≥ F` on a set: both sides -/
namespace Every.Band.Dual.Sig
open Finset
variable {ι : Type*} [DecidableEq ι] {F T : ι → ℝ}

theorem marked_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (d G : ι → ℝ) :
    ∑ i ∈ insert a S, d i * ∏ k ∈ (insert a S).erase i, G k = d a * ∏ k ∈ S, G k + G a * ∑ i ∈ S, d i * ∏ k ∈ S.erase i, G k := by
  rw [sum_insert ha, erase_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h : a ≠ i := fun h => ha (h ▸ hi)
  rw [erase_insert_of_ne h, prod_insert fun h => ha (mem_of_mem_erase h)]; ring

/-- The average of the two endpoint bounds. -/
theorem replace_up (h0 : ∀ i, 0 ≤ F i) (h : ∀ i, F i ≤ T i) (S : Finset ι) :
    ∏ i ∈ S, T i - ∏ i ∈ S, F i ≤ (∑ i ∈ S, (T i - F i) * ∏ k ∈ S.erase i, F k + ∑ i ∈ S, (T i - F i) * ∏ k ∈ S.erase i, T k) / 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [marked_insert ha, marked_insert ha, prod_insert ha, prod_insert ha]
    have m : ∑ i ∈ S, (T i - F i) * ∏ k ∈ S.erase i, F k ≤ ∑ i ∈ S, (T i - F i) * ∏ k ∈ S.erase i, T k :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => h0 k) fun k _ => h k) (sub_nonneg.2 (h i))
    have a1 := mul_le_mul_of_nonneg_left ih (add_nonneg (h0 a) ((h0 a).trans (h a)))
    have a2 := mul_nonneg (sub_nonneg.2 (h a)) (sub_nonneg.2 m)
    linear_combination a1 / 2 + a2 / 4

/-- Single replacements only. -/
theorem replace_low (h0 : ∀ i, 0 ≤ F i) (h : ∀ i, F i ≤ T i) (S : Finset ι) :
    ∏ i ∈ S, F i + ∑ i ∈ S, (T i - F i) * ∏ k ∈ S.erase i, F k ≤ ∏ i ∈ S, T i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [marked_insert ha, prod_insert ha, prod_insert ha]
    have a1 := mul_le_mul_of_nonneg_left ih ((h0 a).trans (h a))
    have a2 := mul_nonneg (sub_nonneg.2 (h a)) (sum_nonneg fun i (_ : i ∈ S) => mul_nonneg (sub_nonneg.2 (h i)) (prod_nonneg fun k (_ : k ∈ S.erase i) => h0 k))
    linear_combination a1 + a2

/-- `∏ (1 - L) ≤ 1 - ∑ L + (ordered pairs)/2` for `0 ≤ L ≤ 1`: for `Signed`. -/
theorem bonferroni {L : ι → ℝ} (h0 : ∀ i, 0 ≤ L i) (h1 : ∀ i, L i ≤ 1) (S : Finset ι) :
    ∏ i ∈ S, (1 - L i) ≤ 1 - ∑ i ∈ S, L i + (∑ i ∈ S, L i * ∑ k ∈ S.erase i, L k) / 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have e : ∑ i ∈ insert a S, L i * ∑ k ∈ (insert a S).erase i, L k = 2 * (L a * ∑ i ∈ S, L i) + ∑ i ∈ S, L i * ∑ k ∈ S.erase i, L k := by
      rw [sum_insert ha, erase_insert ha]
      have : ∀ i ∈ S, L i * ∑ k ∈ (insert a S).erase i, L k = L a * L i + L i * ∑ k ∈ S.erase i, L k := fun i hi => by
        have h : a ≠ i := fun h => ha (h ▸ hi)
        rw [erase_insert_of_ne h, sum_insert fun h => ha (mem_of_mem_erase h)]; ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum]; ring
    rw [e, prod_insert ha, sum_insert ha]
    have a1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 a))
    have a2 : 0 ≤ L a * ((∑ i ∈ S, L i * ∑ k ∈ S.erase i, L k) / 2) :=
      mul_nonneg (h0 a) (div_nonneg (sum_nonneg fun i _ => mul_nonneg (h0 i) (sum_nonneg fun k _ => h0 k)) zero_le_two)
    linear_combination a1 + a2

end Every.Band.Dual.Sig
