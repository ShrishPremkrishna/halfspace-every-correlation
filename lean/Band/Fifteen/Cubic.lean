import Band.Basic

/-! # Sums over the triples: Newton's identity and what `Fifteen` needs of the degree three -/
set_option linter.unusedSectionVars false
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ}

section
variable {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
/-- Sum over the `k`-sets of `s` of the product, with a weight. -/
def es (k : ℕ) (s : Finset ι) (w : Finset ι → ℝ) : ℝ := ∑ A ∈ powersetCard k s, w A * ∏ i ∈ A, x i

theorem es_insert (k : ℕ) {a : ι} {s : Finset ι} (h : a ∉ s) (w : Finset ι → ℝ) :
    es x (k + 1) (insert a s) w = es x (k + 1) s w + x a * es x k s fun A => w (insert a A) := by
  unfold es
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

theorem es_empty (k : ℕ) (w : Finset ι → ℝ) : es x (k + 1) ∅ w = 0 := by
  rw [es, powersetCard_eq_empty.2 (by simp), sum_empty]

theorem es_zero (s : Finset ι) (w : Finset ι → ℝ) : es x 0 s w = w ∅ := by simp [es]

theorem newton (s : Finset ι) : (es x 1 s fun _ => 1) = ∑ i ∈ s, x i ∧ 2 * (es x 2 s fun _ => 1) = (∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2 ∧
    6 * (es x 3 s fun _ => 1) = (∑ i ∈ s, x i) ^ 3 - 3 * (∑ i ∈ s, x i) * (∑ i ∈ s, x i ^ 2) + 2 * ∑ i ∈ s, x i ^ 3 := by
  induction s using Finset.induction_on with
  | empty => simp [es_empty x 0, es_empty x 1, es_empty x 2]
  | insert a s h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [es_insert x 0 h, es_insert x 1 h, es_insert x 2 h, es_zero, h1, sum_insert h, sum_insert h, sum_insert h]
    refine ⟨by ring, by linear_combination h2, by linear_combination h3 + 3 * x a * h2⟩

theorem es_weight (hx : ∀ i, 0 ≤ x i) (s : Finset ι) : (es x 1 s fun A => ∑ i ∈ A, x i) = ∑ i ∈ s, x i ^ 2 ∧
    (es x 2 s fun A => ∑ i ∈ A, x i) ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, x i ^ 2 ∧
    2 * (es x 3 s fun A => ∑ i ∈ A, x i) ≤ (∑ i ∈ s, x i) ^ 2 * ∑ i ∈ s, x i ^ 2 := by
  have split : ∀ (k : ℕ) {a : ι} {s : Finset ι}, a ∉ s → (es x k s fun A => ∑ i ∈ insert a A, x i) = x a * (es x k s fun _ => 1) + es x k s fun A => ∑ i ∈ A, x i := by
    intro k a s h
    unfold es
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    simp only
    rw [sum_insert fun ha => h ((mem_powersetCard.1 hA).1 ha)]; ring
  induction s using Finset.induction_on with
  | empty => simp [es_empty x 0, es_empty x 1, es_empty x 2]
  | insert a s h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨n1, n2, -⟩ := newton x s
    have p1 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
    have p2 : 0 ≤ ∑ i ∈ s, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have ha := hx a
    rw [es_insert x 0 h, es_insert x 1 h, es_insert x 2 h, split 1 h, split 2 h, n1, h1, sum_insert h, sum_insert h, es_zero]
    refine ⟨by simp; ring, ?_, ?_⟩
    · nlinarith [mul_nonneg ha p1, mul_nonneg ha p2, pow_nonneg ha 3]
    · have e : 2 * (x a * (x a * es x 2 s fun _ => 1)) = x a ^ 2 * ((∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2) := by rw [← n2]; ring
      have m := mul_le_mul_of_nonneg_left h2 ha
      nlinarith [mul_nonneg (sq_nonneg (x a)) p2, mul_nonneg (pow_nonneg ha 3) p1, pow_nonneg ha 4]
end

theorem es_univ (x : Fin n → ℝ) (k : ℕ) (w : Finset (Fin n) → ℝ) : (∑ A : Finset (Fin n) with A.card = k, w A * ∏ i ∈ A, x i) = es x k univ w := by
  rw [es, powersetCard_eq_filter, powerset_univ]

/-- `‖H_3‖^2`. -/
theorem H3_sq {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) : (∑ A : Finset (Fin n) with A.card = 3, Hc v A ^ 2) = 2 / π * (1 - 3 * B4 v + 2 * ∑ i, v i ^ 6) / 6 := by
  have h := (newton (fun i => v i ^ 2) univ).2.2
  rw [← es_univ, hv] at h
  have e : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 3), Hc v A ^ 2 = 2 / π * (1 * ∏ i ∈ A, v i ^ 2) := fun A hA => by
    rw [Hc, (mem_filter.1 hA).2, mul_pow, ← prod_pow, one_mul]
    congr 1
    simp only [gam]; rw [← k0_sq]; push_cast; ring
  rw [sum_congr rfl e, ← mul_sum]
  rw [show ∑ i, (v i ^ 2) ^ 2 = B4 v from sum_congr rfl fun i _ => by ring, show ∑ i, (v i ^ 2) ^ 3 = ∑ i, v i ^ 6 from sum_congr rfl fun i _ => by ring] at h
  linear_combination 2 / π / 6 * h

/-- The pairing of a sign with `H_3`. -/
theorem H3_pair (F : Cube n → ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    6 * (∑ A : Finset (Fin n) with A.card = 3, coeff F A * Hc v A) = k0 * ((Ex fun x => F x * (3 * lin v x - lin v x ^ 3)) - 2 * ∑ i, v i ^ 3 * coeff F {i}) := by
  have h1 : ∀ x : Cube n, 6 * (∑ A : Finset (Fin n) with A.card = 3, Hc v A * walsh A x) = k0 * (3 * lin v x - lin v x ^ 3 - 2 * ∑ i, v i ^ 3 * sg (x i)) := fun x => by
    have h := (newton (fun i => v i * sg (x i)) univ).2.2
    have s2 : ∀ i, sg (x i) ^ 2 = 1 := fun i => by unfold sg; split_ifs <;> norm_num
    rw [← es_univ] at h
    have e : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => A.card = 3), Hc v A * walsh A x = -k0 * (1 * ∏ i ∈ A, v i * sg (x i)) := fun A hA => by
      rw [Hc, (mem_filter.1 hA).2, prod_mul_distrib, walsh]
      simp only [gam]; push_cast; ring
    rw [sum_congr rfl e, ← mul_sum]
    have t2 : ∑ i, (v i * sg (x i)) ^ 2 = 1 := by rw [← hv]; exact sum_congr rfl fun i _ => by rw [mul_pow, s2, mul_one]
    have t3 : ∑ i, (v i * sg (x i)) ^ 3 = ∑ i, v i ^ 3 * sg (x i) := sum_congr rfl fun i _ => by rw [mul_pow, pow_succ (sg _), s2, one_mul]
    rw [t2, t3] at h
    change 6 * _ = lin v x ^ 3 - 3 * lin v x * 1 + _ at h
    linear_combination -k0 * h
  have h2 : 6 * (∑ A : Finset (Fin n) with A.card = 3, coeff F A * Hc v A) = Ex fun x => F x * (6 * ∑ A : Finset (Fin n) with A.card = 3, Hc v A * walsh A x) := by
    have e : ∀ x, F x * (6 * ∑ A : Finset (Fin n) with A.card = 3, Hc v A * walsh A x) = ∑ A : Finset (Fin n) with A.card = 3, 6 * Hc v A * (F x * walsh A x) := fun x => by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun A _ => by ring
    rw [Ex_congr e, Ex_sum, mul_sum]
    exact sum_congr rfl fun A _ => by rw [Ex_mul_left]; unfold coeff; ring
  rw [h2]
  have e : ∀ x, F x * (6 * ∑ A : Finset (Fin n) with A.card = 3, Hc v A * walsh A x) = k0 * (F x * (3 * lin v x - lin v x ^ 3)) - 2 * k0 * ∑ i, v i ^ 3 * (F x * sg (x i)) := fun x => by
    rw [h1, mul_sum, mul_sub, mul_sub, mul_sub, mul_sum, mul_sum, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  rw [Ex_congr e, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_sum]
  have : ∀ i, (Ex fun x => v i ^ 3 * (F x * sg (x i))) = v i ^ 3 * coeff F {i} := fun i => by rw [Ex_mul_left, coeff_single]
  rw [sum_congr rfl fun i _ => this i]; ring

end
end Every.Band
