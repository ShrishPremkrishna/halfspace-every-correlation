import Below.Tilt.Interfaces

/-! # Norm of an affine element over a tilted product, and the third power of a sum -/
namespace Every.Tilt
open Real Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- `∏_{T} a`, and `∏_{T} a` with the coordinate `j` of `Y_j² ℓ_j` in place of `ℓ_j` (norm of `Z` absorbed). -/
def el (a : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, a i
def em (a : ι → ℝ) (j : ι) (T : Finset ι) : ℝ := if j ∈ T then 3 * el a (T.erase j) else el a T
def ea (a β : ι → ℝ) (α : ℝ) (R T : Finset ι) : ℝ := α * el a T + ∑ j ∈ R, β j * em a j T

theorem el_insert (a : ι → ℝ) {k : ι} {T : Finset ι} (h : k ∉ T) : el a (insert k T) = a k * el a T := prod_insert h

theorem ea_out (a β : ι → ℝ) (α : ℝ) {k : ι} {R T : Finset ι} (h : k ∉ R) (hT : T ⊆ R) : ea a β α (insert k R) T = ea a β α R T + β k * el a T := by
  have : k ∉ T := fun h' => h (hT h')
  rw [ea, sum_insert h, em, ite_eq_right this, ea]; ring

theorem ea_in (a β : ι → ℝ) (α : ℝ) {k : ι} {R T : Finset ι} (h : k ∉ R) (hT : T ⊆ R) : ea a β α (insert k R) (insert k T) = a k * ea a β α R T + 3 * β k * el a T := by
  have hk : k ∉ T := fun h' => h (hT h')
  have e : ∀ j ∈ R, em a j (insert k T) = a k * em a j T := fun j hj => by
    have hjk : j ≠ k := fun e => h (e ▸ hj)
    by_cases h1 : j ∈ T
    · rw [em, em, ite_eq_left (mem_insert_of_mem h1), ite_eq_left h1, erase_insert_of_ne hjk.symm, el_insert a fun h' => hk (mem_of_mem_erase h')]; ring
    · rw [em, em, ite_eq_right (by simp [hjk, h1]), ite_eq_right h1, el_insert a hk]
  rw [ea, sum_insert h, em, ite_eq_left (mem_insert_self k T), erase_insert hk, el_insert a hk, ea, mul_add, mul_sum]
  rw [sum_congr rfl fun j hj => show β j * em a j (insert k T) = a k * (β j * em a j T) by rw [e j hj]; ring]; ring

theorem sum_pow (k : ι) (R : Finset ι) (h : k ∉ R) (F : Finset ι → ℝ) : ∑ T ∈ (insert k R).powerset, F T = ∑ T ∈ R.powerset, (F T + F (insert k T)) := by
  rw [sum_powerset_insert h, sum_add_distrib]

omit [DecidableEq ι] in
theorem el_sq (a : ι → ℝ) (R : Finset ι) : ∑ T ∈ R.powerset, el a T ^ 2 = ∏ i ∈ R, (1 + a i ^ 2) := by
  rw [prod_one_add]; exact sum_congr rfl fun T _ => (prod_pow _ _ _).symm

theorem ea_el (a β : ι → ℝ) (α : ℝ) (R : Finset ι) : ∑ T ∈ R.powerset, ea a β α R T * el a T = (∏ i ∈ R, (1 + a i ^ 2)) * (α + ∑ j ∈ R, β j * ((1 + 3 * a j) / (1 + a j ^ 2))) := by
  induction R using Finset.induction_on with
  | empty => simp [ea, el]
  | insert k R h ih =>
    have e : ∀ T ∈ R.powerset, ea a β α (insert k R) T * el a T + ea a β α (insert k R) (insert k T) * el a (insert k T) =
        (1 + a k ^ 2) * (ea a β α R T * el a T) + β k * (1 + 3 * a k) * el a T ^ 2 := fun T hT => by
      have hT := mem_powerset.1 hT
      rw [ea_out a β α h hT, ea_in a β α h hT, el_insert a fun h' => h (hT h')]; ring
    rw [sum_pow k R h fun T => ea a β α (insert k R) T * el a T, sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, ih, el_sq, prod_insert h, sum_insert h]
    have : 1 + a k ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- The norm: one part along the product, the others orthogonal. -/
theorem ea_sq (a β : ι → ℝ) (α : ℝ) (R : Finset ι) : ∑ T ∈ R.powerset, ea a β α R T ^ 2 =
    (∏ i ∈ R, (1 + a i ^ 2)) * ((α + ∑ j ∈ R, β j * ((1 + 3 * a j) / (1 + a j ^ 2))) ^ 2 + ∑ j ∈ R, β j ^ 2 * ((3 - a j) / (1 + a j ^ 2)) ^ 2) := by
  induction R using Finset.induction_on with
  | empty => simp [ea, el]
  | insert k R h ih =>
    have e : ∀ T ∈ R.powerset, ea a β α (insert k R) T ^ 2 + ea a β α (insert k R) (insert k T) ^ 2 =
        (1 + a k ^ 2) * ea a β α R T ^ 2 + 2 * β k * (1 + 3 * a k) * (ea a β α R T * el a T) + 10 * β k ^ 2 * el a T ^ 2 := fun T hT => by
      have hT := mem_powerset.1 hT
      rw [ea_out a β α h hT, ea_in a β α h hT]; ring
    rw [sum_pow k R h fun T => ea a β α (insert k R) T ^ 2, sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ih, ea_el, el_sq,
      prod_insert h, sum_insert h, sum_insert h]
    have : 1 + a k ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-! ## Elementary symmetric sums -/

/-- The sum of the products of `k` different entries. -/
def es (k : ℕ) (u : ι → ℝ) (R : Finset ι) : ℝ := ∑ S ∈ R.powersetCard k, ∏ i ∈ S, u i

theorem es_insert (u : ι → ℝ) {i : ι} {R : Finset ι} (h : i ∉ R) (k : ℕ) : es (k + 1) u (insert i R) = es (k + 1) u R + u i * es k u R := by
  rw [es, powersetCard_succ_insert h, sum_union, es, es, mul_sum]
  · congr 1
    rw [sum_image]
    · exact sum_congr rfl fun S hS => prod_insert fun h' => h ((mem_powersetCard.1 hS).1 h')
    · intro S hS S' hS' e
      have h1 : i ∉ S := fun h' => h ((mem_powersetCard.1 hS).1 h')
      have h2 : i ∉ S' := fun h' => h ((mem_powersetCard.1 hS').1 h')
      rw [← erase_insert h1, ← erase_insert h2, e]
  · rw [disjoint_left]; intro S hS hS'
    obtain ⟨S', _, rfl⟩ := mem_image.1 hS'
    exact h ((mem_powersetCard.1 hS).1 (mem_insert_self i S'))

omit [DecidableEq ι] in
theorem es_zero (u : ι → ℝ) (R : Finset ι) : es 0 u R = 1 := by simp [es]

theorem es_all (u : ι → ℝ) (R : Finset ι) : es 1 u R = ∑ i ∈ R, u i ∧ 2 * es 2 u R = (∑ i ∈ R, u i) ^ 2 - ∑ i ∈ R, u i ^ 2 ∧
    6 * es 3 u R = (∑ i ∈ R, u i) ^ 3 - 3 * (∑ i ∈ R, u i) * ∑ i ∈ R, u i ^ 2 + 2 * ∑ i ∈ R, u i ^ 3 := by
  induction R using Finset.induction_on with
  | empty =>
    have h : ∀ k, 0 < k → es k u ∅ = 0 := fun k hk => by rw [es, powersetCard_eq_empty.2 (by simpa using hk), sum_empty]
    refine ⟨?_, ?_, ?_⟩ <;> rw [h _ (by norm_num)] <;> simp
  | insert i R h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [es_insert u h, es_insert u h, es_insert u h, es_zero, h1, sum_insert h, sum_insert h, sum_insert h]
    refine ⟨by ring, by linear_combination h2, by linear_combination h3 + 3 * u i * h2⟩
end
end Every.Tilt
