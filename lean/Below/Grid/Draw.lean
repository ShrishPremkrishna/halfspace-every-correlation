import Below.Grid.Defs

/-! # Independent draws without collisions, by peeling one draw at a time

`EA w A k F = k! ∑_{S ⊆ A, |S| = k} (∏_{i ∈ S} w_i) F S`; `EA w univ k F = Ek v k F` at `w = v²`. -/
namespace Every.Band.Grid
open Real Finset
open scoped Nat
set_option linter.unusedSectionVars false
noncomputable section
variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {A : Finset ι}

def EA (w : ι → ℝ) (A : Finset ι) (k : ℕ) (F : Finset ι → ℝ) : ℝ := (k ! : ℝ) * ∑ S ∈ A.powersetCard k, (∏ i ∈ S, w i) * F S
/-- The probability of no collision. -/
def PA (w : ι → ℝ) (A : Finset ι) (k : ℕ) : ℝ := EA w A k fun _ => 1

/-- Mark one draw. -/
theorem mark (w : ι → ℝ) (A : Finset ι) (j : ℕ) (h : ι → Finset ι → ℝ) :
    ∑ S ∈ A.powersetCard (j + 1), (∏ i ∈ S, w i) * ∑ i ∈ S, h i (S.erase i) = ∑ i ∈ A, w i * ∑ S ∈ (A.erase i).powersetCard j, (∏ l ∈ S, w l) * h i S := by
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2, x.1.erase x.2⟩) (fun y => ⟨insert y.1 y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    exact ⟨h.1.1 h.2, erase_subset_erase _ h.1.1, by rw [card_erase_of_mem h.2]; omega⟩
  · rintro ⟨i, S⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    have hi : i ∉ S := fun hi => (mem_erase.1 (h.2.1 hi)).1 rfl
    exact ⟨⟨insert_subset h.1 (h.2.1.trans (erase_subset _ _)), by rw [card_insert_of_notMem hi, h.2.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨i, S⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    have hi : i ∉ S := fun hi => (mem_erase.1 (h.2.1 hi)).1 rfl
    simp only [erase_insert hi]
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma] at h
    simp only []
    rw [← mul_prod_erase S w h.2]; ring

theorem EA_mark (w : ι → ℝ) (A : Finset ι) (j : ℕ) (h : ι → Finset ι → ℝ) :
    EA w A (j + 1) (fun S => ∑ i ∈ S, h i (S.erase i)) = (j + 1) * ∑ i ∈ A, w i * EA w (A.erase i) j (h i) := by
  rw [EA, mark, Nat.factorial_succ]; simp only [EA, mul_sum]; push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => by ring

theorem EA_congr {k : ℕ} {F G : Finset ι → ℝ} (h : ∀ S ⊆ A, S.card = k → F S = G S) : EA w A k F = EA w A k G := by
  unfold EA; congr 1; exact sum_congr rfl fun S hS => by rw [h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2]

/-- Peel one draw. -/
theorem EA_peel (w : ι → ℝ) (A : Finset ι) (j : ℕ) (F : Finset ι → ℝ) : EA w A (j + 1) F = ∑ i ∈ A, w i * EA w (A.erase i) j fun S => F (insert i S) := by
  have h := EA_mark w A j fun i S => F (insert i S)
  have e : EA w A (j + 1) (fun S => ∑ i ∈ S, F (insert i (S.erase i))) = (j + 1) * EA w A (j + 1) F := by
    rw [EA_congr (G := fun S => (j + 1) * F S) fun S _ hS => ?_]
    · rw [EA, EA, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun S _ => by ring
    · rw [sum_congr rfl fun i hi => by rw [insert_erase hi], sum_const, hS]; simp
  rw [e] at h
  exact mul_left_cancel₀ (by positivity) h

theorem EA_zero (w : ι → ℝ) (A : Finset ι) (F : Finset ι → ℝ) : EA w A 0 F = F ∅ := by simp [EA]
theorem PA_zero : PA w A 0 = 1 := EA_zero _ _ _
theorem PA_succ (w : ι → ℝ) (A : Finset ι) (j : ℕ) : PA w A (j + 1) = ∑ i ∈ A, w i * PA w (A.erase i) j := EA_peel _ _ _ _

theorem ch2 (k : ℕ) : ((k + 1).choose 2 : ℝ) = k.choose 2 + k := by rw [Nat.choose_succ_succ' k 1]; push_cast [Nat.choose_one_right]; ring
theorem ch3 (k : ℕ) : ((k + 1).choose 3 : ℝ) = k.choose 3 + k.choose 2 := by rw [Nat.choose_succ_succ' k 2]; push_cast; ring
theorem ch4 (k : ℕ) : ((k + 1).choose 4 : ℝ) = k.choose 4 + k.choose 3 := by rw [Nat.choose_succ_succ' k 3]; push_cast; ring

variable (hw : ∀ i, 0 ≤ w i)
include hw

theorem EA_mono {k : ℕ} {F G : Finset ι → ℝ} (h : ∀ S ⊆ A, S.card = k → F S ≤ G S) : EA w A k F ≤ EA w A k G :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2) (prod_nonneg fun i _ => hw i)) (by positivity)
theorem EA_nonneg {k : ℕ} {F : Finset ι → ℝ} (h : ∀ S ⊆ A, S.card = k → 0 ≤ F S) : 0 ≤ EA w A k F :=
  mul_nonneg (by positivity) (sum_nonneg fun S hS => mul_nonneg (prod_nonneg fun i _ => hw i) (h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2))
theorem EA_sub {k : ℕ} {A' : Finset ι} (hA : A' ⊆ A) {F : Finset ι → ℝ} (h : ∀ S, 0 ≤ F S) : EA w A' k F ≤ EA w A k F :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (powersetCard_mono hA) fun S _ _ => mul_nonneg (prod_nonneg fun i _ => hw i) (h S)) (by positivity)
theorem PA_nonneg (k : ℕ) : 0 ≤ PA w A k := EA_nonneg hw fun _ _ _ => zero_le_one
theorem PA_sub {A' : Finset ι} (hA : A' ⊆ A) (k : ℕ) : PA w A' k ≤ PA w A k := EA_sub hw hA fun _ => zero_le_one

/-- All of `A` is `A` without `i` and the draws that hit `i`. -/
theorem PA_erase {i : ι} (hi : i ∈ A) (j : ℕ) : PA w A (j + 1) = PA w (A.erase i) (j + 1) + (j + 1) * (w i * PA w (A.erase i) j) := by
  have hn : i ∉ A.erase i := notMem_erase i A
  have e : ∑ S ∈ A.powersetCard (j + 1), (∏ l ∈ S, w l) = ∑ S ∈ (A.erase i).powersetCard (j + 1), (∏ l ∈ S, w l) + w i * ∑ S ∈ (A.erase i).powersetCard j, ∏ l ∈ S, w l := by
    conv_lhs => rw [← insert_erase hi, powersetCard_succ_insert hn]
    rw [sum_union, sum_image, mul_sum]
    · congr 1; refine sum_congr rfl fun S hS => ?_
      rw [prod_insert fun h => hn ((mem_powersetCard.1 hS).1 h)]
    · intro S hS T hT h
      have h1 : i ∉ S := fun h => hn ((mem_powersetCard.1 hS).1 h)
      have h2 : i ∉ T := fun h => hn ((mem_powersetCard.1 hT).1 h)
      rw [← erase_insert h1, ← erase_insert h2, h]
    · rw [disjoint_left]; intro S hS hT
      obtain ⟨T, _, rfl⟩ := mem_image.1 hT
      exact hn ((mem_powersetCard.1 hS).1 (mem_insert_self _ _))
  simp only [PA, EA, mul_one]
  rw [e, Nat.factorial_succ]; push_cast; ring

theorem PA_le_pow {m : ℝ} (hm : ∑ i ∈ A, w i ≤ m) (k : ℕ) : PA w A k ≤ m ^ k := by
  induction k generalizing A with
  | zero => rw [PA_zero, pow_zero]
  | succ k ih =>
    have m0 : 0 ≤ m := (sum_nonneg fun i _ => hw i).trans hm
    rw [PA_succ]
    calc _ ≤ ∑ i ∈ A, w i * m ^ k := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => hw i).trans hm)) (hw i)
      _ ≤ _ := by rw [← sum_mul, pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hm (by positivity)


theorem PA_ge {m β : ℝ} (hm : m ≤ ∑ i ∈ A, w i) (m0 : 0 ≤ m) (h1 : ∑ i ∈ A, w i ≤ 1) (hβ : ∑ i ∈ A, w i ^ 2 ≤ β) (k : ℕ) : m ^ k - k.choose 2 * β ≤ PA w A k := by
  have b0 : 0 ≤ β := (sum_nonneg fun i _ => sq_nonneg _).trans hβ
  induction k with
  | zero => rw [PA_zero]; simp
  | succ k ih =>
    have h : ∀ i ∈ A, w i * PA w A k - k * w i ^ 2 ≤ w i * PA w (A.erase i) k := fun i hi => by
      rcases k with _ | k
      · simp [PA_zero]
      · rw [PA_erase hw hi]
        have h2 := PA_le_pow hw ((sum_le_sum_of_subset_of_nonneg (erase_subset i A) fun i _ _ => hw i).trans h1) k
        rw [one_pow] at h2
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((k : ℝ) + 1) * w i ^ 2 by positivity)
        push_cast; nlinarith
    have h3 := sum_le_sum h
    rw [← PA_succ, sum_sub_distrib, ← sum_mul, ← mul_sum] at h3
    have h4 : m * (m ^ k - k.choose 2 * β) ≤ (∑ i ∈ A, w i) * PA w A k :=
      (mul_le_mul_of_nonneg_left ih m0).trans (mul_le_mul_of_nonneg_right hm (PA_nonneg hw k))
    have h5 : m * (k.choose 2 * β) ≤ 1 * (k.choose 2 * β) := mul_le_mul_of_nonneg_right (hm.trans h1) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hβ (show (0 : ℝ) ≤ k by positivity)
    rw [ch2, pow_succ]; nlinarith

/-- One index left out. -/
theorem PA_ge_erase (h1 : ∑ i ∈ A, w i = 1) {B : ℝ} (hB : ∑ i ∈ A, w i ^ 2 ≤ B) {i : ι} (hi : i ∈ A) (k : ℕ) :
    (1 - w i) ^ k - k.choose 2 * B ≤ PA w (A.erase i) k ∧ 1 - k * w i - k.choose 2 * B ≤ PA w (A.erase i) k := by
  have e := add_sum_erase A w hi
  rw [h1] at e
  have w1 : 0 ≤ 1 - w i := by have := sum_nonneg fun l (_ : l ∈ A.erase i) => hw l; linarith
  have h := PA_ge hw (A := A.erase i) (m := 1 - w i) (β := B) (by linarith) w1 (by linarith [hw i]) ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => sq_nonneg _).trans hB) k
  refine ⟨h, le_trans ?_ h⟩
  have := one_add_mul_le_pow (a := -w i) (by linarith) k
  rw [← sub_eq_add_neg] at this; linarith

/-- No collision among all draws, from above. -/
theorem PA_le_av (h1 : ∑ i ∈ A, w i = 1) (k : ℕ) :
    PA w A k ≤ 1 - k.choose 2 * ∑ i ∈ A, w i ^ 2 + 2 * k.choose 3 * ∑ i ∈ A, w i ^ 3 + 3 * k.choose 4 * (∑ i ∈ A, w i ^ 2) ^ 2 := by
  set B := ∑ i ∈ A, w i ^ 2
  set D := ∑ i ∈ A, w i ^ 3
  induction k with
  | zero => rw [PA_zero]; simp
  | succ k ih =>
    rcases k with _ | k
    · have e3 : Nat.choose 1 3 = 0 := rfl
      have e4 : Nat.choose 1 4 = 0 := rfl
      rw [PA_succ]; simp [PA_zero, h1, e3, e4]
    have h : ∀ i ∈ A, w i * PA w (A.erase i) (k + 1) ≤ w i * PA w A (k + 1) - (k + 1) * (w i ^ 2 - k * w i ^ 3 - k.choose 2 * B * w i ^ 2) := fun i hi => by
      rw [PA_erase hw hi]
      have h2 := mul_le_mul_of_nonneg_left (PA_ge_erase hw h1 le_rfl hi k).2 (show 0 ≤ ((k : ℝ) + 1) * w i ^ 2 by positivity)
      change ((k : ℝ) + 1) * w i ^ 2 * (1 - k * w i - k.choose 2 * B) ≤ _ at h2
      linarith
    have h3 := sum_le_sum h
    rw [← PA_succ, sum_sub_distrib, ← sum_mul, h1, one_mul, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h3
    have c : (k.choose 2 : ℝ) = k * (k - 1) / 2 := Nat.cast_choose_two ℝ k
    have c3 : ((k + 1).choose 3 : ℝ) * 6 = (k + 1) * k * (k - 1) := by
      have : (k + 1) * (k.choose 2) = (k + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq k 2
      have : ((k : ℝ) + 1) * k.choose 2 = (k + 1).choose 3 * 3 := by exact_mod_cast this
      rw [c] at this; linarith
    have c2 := ch2 k
    rw [ch2 (k + 1), ch3 (k + 1), ch4 (k + 1)]
    change PA w A (k + 1 + 1) ≤ PA w A (k + 1) - (k + 1) * (B - k * D - k.choose 2 * B * B) at h3
    rw [c] at h3 c2
    refine h3.trans ?_
    rw [c2] at ih ⊢
    push_cast
    have c3' : ((k + 1).choose 3 : ℝ) = (k + 1) * k * (k - 1) / 6 := by linarith
    rw [c3'] at ih ⊢
    nlinarith

/-- One index left out, from above. -/
theorem PA_erase_le (h1 : ∑ i ∈ A, w i = 1) {B s : ℝ} (hB : ∑ i ∈ A, w i ^ 2 ≤ B) (hs : ∀ i ∈ A, w i ≤ s) (s1 : s ≤ 1) {i : ι} (hi : i ∈ A) (k : ℕ) :
    PA w (A.erase i) (k + 1) ≤ PA w A (k + 1) - (k + 1) * w i * max 0 ((1 - s) ^ k - k.choose 2 * B) := by
  rw [PA_erase hw hi]
  have h2 : max 0 ((1 - s) ^ k - k.choose 2 * B) ≤ PA w (A.erase i) k :=
    max_le (PA_nonneg hw k) (le_trans (sub_le_sub_right (pow_le_pow_left₀ (by linarith) (by linarith [hs i hi]) k) _) (PA_ge_erase hw h1 hB hi k).1)
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((k : ℝ) + 1) * w i from mul_nonneg (by positivity) (hw i))
  linarith

/-- The second moment of a centered sum over the draws. -/
theorem EA_var (h1 : ∑ i ∈ A, w i = 1) {g : ι → ℝ} (hg : ∑ i ∈ A, w i * g i = 0) (k : ℕ) (c : ℝ) :
    EA w A k (fun S => (c + ∑ i ∈ S, g i) ^ 2) ≤ c ^ 2 + k * ∑ i ∈ A, w i * g i ^ 2 := by
  induction k generalizing c with
  | zero => rw [EA_zero]; simp
  | succ k ih =>
    rw [EA_peel]
    have h : ∀ i ∈ A, w i * EA w (A.erase i) k (fun S => (c + ∑ l ∈ insert i S, g l) ^ 2) ≤ w i * ((c + g i) ^ 2 + k * ∑ l ∈ A, w l * g l ^ 2) := fun i hi => by
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (EA_congr fun S hS _ => ?_)) ((EA_sub hw (erase_subset i A) fun S => sq_nonneg _).trans (ih (c + g i)))) (hw i)
      rw [sum_insert fun h => (mem_erase.1 (hS h)).1 rfl, add_assoc]
    refine (sum_le_sum h).trans (le_of_eq ?_)
    have e : ∀ i ∈ A, w i * ((c + g i) ^ 2 + k * ∑ l ∈ A, w l * g l ^ 2) = c ^ 2 * w i + 2 * c * (w i * g i) + w i * g i ^ 2 + (k * ∑ l ∈ A, w l * g l ^ 2) * w i := fun i _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, hg]; push_cast; ring

end
end Every.Band.Grid
