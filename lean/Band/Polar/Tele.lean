import Mathlib

/-! # Telescopes for products over a finite set -/
namespace Band
open Finset
variable {ι : Type*} {f g a c e : ι → ℝ}

lemma tele_up (s : Finset ι) (f0 : ∀ i ∈ s, 0 ≤ f i) (fc : ∀ i ∈ s, f i ≤ c i) (a0 : ∀ i ∈ s, 0 ≤ a i)
    (a1 : ∀ i ∈ s, a i ≤ 1) (c1 : ∀ i ∈ s, 1 ≤ c i) (e0 : ∀ i ∈ s, 0 ≤ e i)
    (h : ∀ i ∈ s, f i ≤ a i+e i*c i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, a i+(∑ i ∈ s, e i)*∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have m := mem_insert_self j s
    have k : ∀ {i}, i ∈ s → i ∈ insert j s := fun hi => mem_insert_of_mem hi
    have ih' := ih (fun i hi => f0 i (k hi)) (fun i hi => fc i (k hi)) (fun i hi => a0 i (k hi))
      (fun i hi => a1 i (k hi)) (fun i hi => c1 i (k hi)) (fun i hi => e0 i (k hi)) (fun i hi => h i (k hi))
    rw [prod_insert hj,prod_insert hj,prod_insert hj,sum_insert hj]
    have A0 : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i hi => a0 i (k hi)
    have A1 : ∏ i ∈ s, a i ≤ 1 := prod_le_one₀ (fun i hi => a0 i (k hi)) fun i hi => a1 i (k hi)
    have C1 : 1 ≤ ∏ i ∈ s, c i := by
      have := prod_le_prod₀ (s := s) (f := fun _ => (1:ℝ)) (g := c) (fun _ _ => zero_le_one) fun i hi => c1 i (k hi)
      simpa using this
    have S0 : 0 ≤ ∑ i ∈ s, e i := sum_nonneg fun i hi => e0 i (k hi)
    have t1 := mul_le_mul_of_nonneg_left ih' (f0 j m)
    have t2 := mul_le_mul_of_nonneg_right (h j m) A0
    have t3 := mul_le_mul_of_nonneg_right (fc j m) (mul_nonneg S0 (zero_le_one.trans C1))
    have t4 := mul_le_mul_of_nonneg_left (A1.trans C1) (mul_nonneg (e0 j m) (zero_le_one.trans (c1 j m)))
    linarith

lemma tele_abs (s : Finset ι) (fc : ∀ i ∈ s, |f i| ≤ c i) (gc : ∀ i ∈ s, |g i| ≤ c i)
    (h : ∀ i ∈ s, |f i-g i| ≤ e i*c i) : |∏ i ∈ s, f i-∏ i ∈ s, g i| ≤ (∑ i ∈ s, e i)*∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have m := mem_insert_self j s
    have k : ∀ {i}, i ∈ s → i ∈ insert j s := fun hi => mem_insert_of_mem hi
    have ih' := ih (fun i hi => fc i (k hi)) (fun i hi => gc i (k hi)) (fun i hi => h i (k hi))
    rw [prod_insert hj,prod_insert hj,prod_insert hj,sum_insert hj,
      show f j*∏ i ∈ s, f i-g j*∏ i ∈ s, g i = f j*(∏ i ∈ s, f i-∏ i ∈ s, g i)+(f j-g j)*∏ i ∈ s, g i by ring]
    have G : |∏ i ∈ s, g i| ≤ ∏ i ∈ s, c i := by
      rw [abs_prod]; exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => gc i (k hi)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have c0 := (abs_nonneg _).trans (fc j m)
    have t1 := mul_le_mul (fc j m) ih' (abs_nonneg _) c0
    have t2 := mul_le_mul (h j m) G (abs_nonneg _) ((abs_nonneg _).trans (h j m))
    linarith
end Band
