import Band.Interfaces

/-! # Repeated draws: (11.1) and the marked bounds

`QQ s b j = j! e_j(b on s)` is the probability that `j` independent draws with weights `b` are distinct and in `s`.
Everything follows from `QQ (j+2) = QQ (j+1) - (j+1) ∑ b i ^ 2 QQ (without i) j`. -/
namespace Every.Band.Dual.Sig
open Real Finset
open scoped Nat
noncomputable section
variable {n : ℕ} {b g h : Fin n → ℝ} {s : Finset (Fin n)} {i : Fin n} {j : ℕ}

def QQ (s : Finset (Fin n)) (g : Fin n → ℝ) (j : ℕ) : ℝ := (j ! : ℝ) * ∑ S ∈ s.powersetCard j, ∏ i ∈ S, g i

/-- Mark one element of a set. -/
theorem mark (s : Finset (Fin n)) (j : ℕ) (f : Fin n → Finset (Fin n) → ℝ) :
    ∑ S ∈ s.powersetCard (j + 1), ∑ i ∈ S, f i (S.erase i) = ∑ i ∈ s, ∑ T ∈ (s.erase i).powersetCard j, f i T := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2, x.1.erase x.2⟩) (fun x => ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx ⊢
    exact ⟨hx.1.1 hx.2, erase_subset_erase _ hx.1.1, by rw [card_erase_of_mem hx.2, hx.1.2]; rfl⟩
  · rintro ⟨i, T⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx ⊢
    have hi : i ∉ T := fun h => (mem_erase.1 (hx.2.1 h)).1 rfl
    exact ⟨⟨insert_subset hx.1 (hx.2.1.trans (erase_subset _ _)), by rw [card_insert_of_notMem hi, hx.2.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨S, i⟩ hx
    simp only [mem_sigma] at hx
    simp [insert_erase hx.2]
  · rintro ⟨i, T⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx
    have hi : i ∉ T := fun h => (mem_erase.1 (hx.2.1 h)).1 rfl
    simp [erase_insert hi]
  · rintro ⟨S, i⟩ _; rfl

/-- One marked factor `h i`, the others `g`. -/
theorem mark_mul (s : Finset (Fin n)) (j : ℕ) (g h : Fin n → ℝ) :
    ((j + 1)! : ℝ) * ∑ S ∈ s.powersetCard (j + 1), ∑ i ∈ S, h i * ∏ k ∈ S.erase i, g k = (j + 1) * ∑ i ∈ s, h i * QQ (s.erase i) g j := by
  rw [mark s j fun i T => h i * ∏ k ∈ T, g k, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [QQ, ← mul_sum, Nat.factorial_succ]; push_cast; ring

theorem QQ_zero : QQ s g 0 = 1 := by simp [QQ]

theorem QQ_rec (s : Finset (Fin n)) (g : Fin n → ℝ) (j : ℕ) : QQ s g (j + 1) = ∑ i ∈ s, g i * QQ (s.erase i) g j := by
  have h := mark_mul s j g g
  have e : ∑ S ∈ s.powersetCard (j + 1), ∑ i ∈ S, g i * ∏ k ∈ S.erase i, g k = (j + 1) * ∑ S ∈ s.powersetCard (j + 1), ∏ i ∈ S, g i := by
    rw [mul_sum]; refine sum_congr rfl fun S hS => ?_
    rw [sum_congr rfl fun i hi => mul_prod_erase S g hi, sum_const, (mem_powersetCard.1 hS).2, nsmul_eq_mul]; push_cast; ring
  rw [e] at h
  have h0 : (j : ℝ) + 1 ≠ 0 := by positivity
  refine mul_left_cancel₀ h0 ?_
  rw [← h, QQ]; ring

theorem QQ_del (hi : i ∈ s) (g : Fin n → ℝ) (j : ℕ) : QQ s g (j + 1) = QQ (s.erase i) g (j + 1) + (j + 1) * (g i * QQ (s.erase i) g j) := by
  have hn : i ∉ s.erase i := notMem_erase _ _
  unfold QQ
  conv_lhs => rw [← insert_erase hi, powersetCard_succ_insert hn, sum_union (by
    rw [disjoint_left]; rintro S h1 h2
    obtain ⟨T, _, rfl⟩ := mem_image.1 h2
    exact hn ((mem_powersetCard.1 h1).1 (mem_insert_self _ _))), sum_image (by
    intro S h1 T h2 h
    have a1 : i ∉ S := fun h => hn ((mem_powersetCard.1 (mem_coe.1 h1)).1 h)
    have a2 : i ∉ T := fun h => hn ((mem_powersetCard.1 (mem_coe.1 h2)).1 h)
    rw [← erase_insert a1, ← erase_insert a2]; exact congrArg (·.erase i) h)]
  rw [sum_congr rfl fun S hS => prod_insert (fun h => hn ((mem_powersetCard.1 hS).1 h) : i ∉ S), ← mul_sum, Nat.factorial_succ]
  push_cast; ring

theorem QQ_nonneg (hg : ∀ i, 0 ≤ g i) : 0 ≤ QQ s g j := mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun i _ => hg i)

theorem QQ_le (hg : ∀ i, 0 ≤ g i) (s : Finset (Fin n)) (j : ℕ) : QQ s g j ≤ (∑ i ∈ s, g i) ^ j := by
  induction j generalizing s with
  | zero => simp [QQ_zero]
  | succ j ih =>
    rw [QQ_rec, pow_succ', sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((ih _).trans ?_) (hg i)
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => hg i) (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => hg i) _

/-! ## Probabilities -/

/-- The mean of the sum of the marked weights, over `j + 1`. -/
def MM (b : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i, b i ^ 2 * QQ (univ.erase i) b j

theorem mark_one (b : Fin n → ℝ) (j : ℕ) :
    ((j + 1)! : ℝ) * ∑ S ∈ univ.powersetCard (j + 1), (∏ i ∈ S, b i) * ∑ i ∈ S, b i = (j + 1) * MM b j := by
  have h := mark_mul univ j b fun i => b i ^ 2
  rw [MM, ← h]; congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase S b hi]; ring

theorem QQ_step (h1 : ∑ i, b i = 1) (j : ℕ) : QQ univ b (j + 2) = QQ univ b (j + 1) - (j + 1) * MM b j := by
  rw [QQ_rec univ b (j + 1), MM, mul_sum]
  calc _ = ∑ i, (b i * QQ univ b (j + 1) - (j + 1) * (b i ^ 2 * QQ (univ.erase i) b j)) := sum_congr rfl fun i _ => by
        rw [QQ_del (mem_univ i) b j]; ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, h1, one_mul]

variable (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i = 1)
include hb

theorem MM_nonneg (j : ℕ) : 0 ≤ MM b j := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (QQ_nonneg hb)

include h1

theorem QQ_le_one (s : Finset (Fin n)) (j : ℕ) : QQ s b j ≤ 1 :=
  (QQ_le hb s j).trans (pow_le_one₀ (sum_nonneg fun i _ => hb i) (h1 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => hb i))

theorem MM_le (j : ℕ) : MM b j ≤ ∑ i, b i ^ 2 :=
  sum_le_sum fun _ _ => mul_le_of_le_one_right (sq_nonneg _) (QQ_le_one hb h1 _ _)

/-- (11.1), left. -/
theorem QQ_ge (j : ℕ) : 1 - j * (j - 1) / 2 * ∑ i, b i ^ 2 ≤ QQ univ b j := by
  induction j with
  | zero => simp [QQ_zero]
  | succ j ih =>
    rcases j with _ | j
    · rw [QQ_rec]; simp [QQ_zero, h1]
    · rw [QQ_step h1]
      have := mul_le_mul_of_nonneg_left (MM_le hb h1 j) (show (0 : ℝ) ≤ j + 1 by positivity)
      push_cast at ih ⊢; linarith

theorem QQ_erase_ge (i : Fin n) (j : ℕ) : 1 - j * (j - 1) / 2 * ∑ i, b i ^ 2 - j * b i ≤ QQ (univ.erase i) b j := by
  rcases j with _ | j
  · simp [QQ_zero]
  · have e := QQ_del (mem_univ i) b j
    have a := QQ_ge hb h1 (j + 1)
    have c := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hb i) (QQ_le_one hb h1 (univ.erase i) j)) (show (0 : ℝ) ≤ j + 1 by positivity)
    push_cast at a ⊢; linarith

theorem MM_ge (j : ℕ) : (∑ i, b i ^ 2) * (1 - j * (j - 1) / 2 * ∑ i, b i ^ 2) - j * ∑ i, b i ^ 3 ≤ MM b j := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ i, b i ^ 2 := ⟨_, rfl⟩
  have k (i : Fin n) := QQ_erase_ge hb h1 i j
  rw [← hB] at k ⊢
  have e : B * (1 - j * (j - 1) / 2 * B) - j * ∑ i, b i ^ 3 = ∑ i, b i ^ 2 * (1 - j * (j - 1) / 2 * B - j * b i) := by
    have : ∀ i, b i ^ 2 * (1 - j * (j - 1) / 2 * B - j * b i) = b i ^ 2 * (1 - j * (j - 1) / 2 * B) - j * b i ^ 3 := fun i => by ring
    simp only [this]; rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← hB]
  rw [e]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k i) (sq_nonneg _)

/-- (11.1), right. -/
theorem QQ_up (j : ℕ) : QQ univ b j ≤ 1 - j * (j - 1) / 2 * ∑ i, b i ^ 2 + j * (j - 1) * (j - 2) / 3 * ∑ i, b i ^ 3
    + j * (j - 1) * (j - 2) * (j - 3) / 8 * (∑ i, b i ^ 2) ^ 2 := by
  induction j with
  | zero => simp [QQ_zero]
  | succ j ih =>
    rcases j with _ | j
    · rw [QQ_rec]; simp [QQ_zero, h1]
    · rw [QQ_step h1]
      have := mul_le_mul_of_nonneg_left (MM_ge hb h1 j) (show (0 : ℝ) ≤ j + 1 by positivity)
      push_cast at ih ⊢; linarith

/-- Two marked weights. -/
theorem mark_two (j : ℕ) :
    ((j + 2)! : ℝ) * ∑ S ∈ univ.powersetCard (j + 2), (∏ i ∈ S, b i) * ∑ i ∈ S, b i * ∑ k ∈ S.erase i, b k ≤ (j + 2) * (j + 1) * (∑ i, b i ^ 2) ^ 2 := by
  have e : ∑ S ∈ univ.powersetCard (j + 2), (∏ i ∈ S, b i) * ∑ i ∈ S, b i * ∑ k ∈ S.erase i, b k =
      ∑ S ∈ univ.powersetCard (j + 1 + 1), ∑ i ∈ S, b i ^ 2 * ∑ k ∈ S.erase i, b k ^ 2 * ∏ l ∈ (S.erase i).erase k, b l := by
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase S b hi, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_prod_erase _ b hk]; ring
  have p (i : Fin n) : ((j + 1)! : ℝ) * ∑ T ∈ (univ.erase i).powersetCard (j + 1), ∑ k ∈ T, b k ^ 2 * ∏ l ∈ T.erase k, b l ≤ (j + 1) * ∑ i, b i ^ 2 := by
    rw [mark_mul (univ.erase i) j b fun k => b k ^ 2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (QQ_le_one hb h1 _ _)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => sq_nonneg _
  rw [e, mark univ (j + 1) fun i T => b i ^ 2 * ∑ k ∈ T, b k ^ 2 * ∏ l ∈ T.erase k, b l]
  calc _ = (j + 2) * ∑ i, b i ^ 2 * (((j + 1)! : ℝ) * ∑ T ∈ (univ.erase i).powersetCard (j + 1), ∑ k ∈ T, b k ^ 2 * ∏ l ∈ T.erase k, b l) := by
        rw [Nat.factorial_succ (j + 1), mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]; push_cast; ring
    _ ≤ (j + 2) * ∑ i, b i ^ 2 * ((j + 1) * ∑ i, b i ^ 2) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p i) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [← sum_mul]; ring

end
end Every.Band.Dual.Sig
