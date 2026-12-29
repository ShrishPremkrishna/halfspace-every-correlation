import Vote.Kalai
import Band.Fifteen.Const

/-! # The remarks on the theorem and on Corollary 1.2: the end points, the decimals, the bound from the first degree, five voters -/
noncomputable section
namespace EveryCorrelation.Vote
open Every Every.Noise Real Finset
variable {n : ℕ}

theorem half_sq (a : Fin n → ℝ) (t : ℝ) {b : ℝ} (hb : b = 1 ∨ b = -1) (x : Fin n → Bool) : half a t b x * half a t b x = 1 := by
  unfold half; split_ifs with h
  · rcases hb with rfl | rfl <;> norm_num
  · rcases Real.sign_apply_eq_of_ne_zero _ (sub_ne_zero.2 h) with e | e <;> rw [e] <;> norm_num

/-- The correlations 0 and 1: the inequality holds, with equality at 1. -/
theorem ends (a : Fin n → ℝ) (t : ℝ) {b : ℝ} (hb : b = 1 ∨ b = -1) :
    2 / π * arcsin 0 ≤ stability 0 (half a t b) ∧ stability 1 (half a t b) = 2 / π * arcsin 1 := by
  constructor
  · rw [arcsin_zero, mul_zero]; exact sum_nonneg fun A _ => by positivity
  · have h := Erasure.parseval (half a t b) (half a t b)
    rw [Ex_congr (half_sq a t hb), Ex_const] at h
    have e : 2 / π * arcsin 1 = 1 := by rw [arcsin_one]; have := pi_ne_zero; field_simp
    rw [e]
    exact (sum_congr rfl fun A _ => by rw [one_pow, one_mul, sq]; rfl).trans h.symm

/-- `.91226…`. -/
theorem guilbaud_num : 0.91226 < guilbaud ∧ guilbaud < 0.91227 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have l : (0.3398366 : ℝ) < arcsin (1 / 3) := by
    rw [lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
    exact (Every.Band.Fix.sin_up7 (by norm_num)).trans_lt (by norm_num)
  have u : arcsin (1 / 3) < 0.33984 := by
    rw [arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
    exact lt_of_lt_of_le (by norm_num) (Every.Band.Fix.sin_low6 (by norm_num))
  have e : guilbaud = 3 / 4 + 3 * arcsin (1 / 3) / (2 * π) := by rw [guilbaud]; ring
  rw [e]
  constructor
  · have : (0.16226 : ℝ) < 3 * arcsin (1 / 3) / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · have : 3 * arcsin (1 / 3) / (2 * π) < 0.16227 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

/-- What a bound `c` for the squared first coefficients gives. At `c = 1/2` it is `7/8`, at `c = 2/π` it is `3/4 + 1/(2π)`. -/
theorem from_first (a : Fin n → ℝ) (h : NoTies a) {c : ℝ} (hc : c ≤ ∑ i, mean (fun x => rule a x * if x i then 1 else -1) ^ 2) :
    3 / 4 + c / 4 ≤ probability a := by
  have k : 1 / 3 * ∑ i, mean (fun x => rule a x * if x i then 1 else -1) ^ 2 ≤ stability (1 / 3) (rule a) := by
    rw [stability, mul_sum]
    calc _ = ∑ A ∈ univ.image fun i : Fin n => ({i} : Finset (Fin n)), (1 / 3 : ℝ) ^ A.card * mean (fun x => rule a x * ∏ i ∈ A, (if x i then (1 : ℝ) else -1)) ^ 2 := by
          rw [sum_image fun i _ j _ h => singleton_injective h]
          exact sum_congr rfl fun i _ => by simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  rw [kalai a h]; linarith

/-! ## Five voters, by exact calculation -/

def zsign (w : Fin 5 → ℤ) (x : Fin 5 → Bool) : ℤ := Int.sign (∑ i, w i * if x i then 1 else -1)
def zstab (w : Fin 5 → ℤ) : ℚ :=
  ∑ A : Finset (Fin 5), (1 / 3) ^ A.card * (((∑ x : Fin 5 → Bool, zsign w x * ∏ i ∈ A, if x i then 1 else -1 : ℤ) : ℚ) / 32) ^ 2

theorem zstab_eq (w : Fin 5 → ℤ) : stability (1 / 3) (rule fun i => (w i : ℝ)) = zstab w := by
  have s : ∀ x, rule (fun i => (w i : ℝ)) x = (zsign w x : ℝ) := fun x => by
    have e : score (fun i => (w i : ℝ)) x = ((∑ i, w i * if x i then 1 else -1 : ℤ) : ℝ) := by
      rw [score]; push_cast; rfl
    rw [rule, e, zsign, Real.sign_intCast]
  have d : ∀ b : Bool, ((if b then 1 else -1 : ℚ) : ℝ) = if b then 1 else -1 := fun b => by cases b <;> simp
  rw [stability, zstab, Rat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mean]; simp only [s]; push_cast; norm_num; simp only [d]

def split5 : Fin 5 → ℤ := ![1, 1, 1, 2, 2]
theorem zstab_split : zstab split5 = 58 / 243 := by decide +kernel
theorem zstab_equal : zstab (fun _ => 1) = 13 / 54 := by decide +kernel
theorem odd5 : ∀ x : Fin 5 → Bool, (∑ i, split5 i * if x i then 1 else -1) ≠ 0 ∧ (∑ _i : Fin 5, (1 : ℤ) * if x _i then 1 else -1) ≠ 0 := by decide +kernel

theorem noTies5 (w : Fin 5 → ℤ) (h : ∀ x : Fin 5 → Bool, (∑ i, w i * if x i then 1 else -1) ≠ 0) : NoTies fun i => (w i : ℝ) := fun x hx => h x (by
  have e : score (fun i => (w i : ℝ)) x = ((∑ i, w i * if x i then 1 else -1 : ℤ) : ℝ) := by rw [score]; push_cast; rfl
  rw [e] at hx; exact_mod_cast hx)

/-- The weights `(1, 1, 1, 2, 2)` elect a Condorcet winner less often than equal weights. -/
theorem five : probability (fun i => (split5 i : ℝ)) = 301 / 324 ∧ probability (fun _ : Fin 5 => (1 : ℝ)) = 67 / 72 := by
  constructor
  · rw [kalai _ (noTies5 split5 fun x => (odd5 x).1), zstab_eq, zstab_split]; norm_num
  · have h := kalai _ (noTies5 (fun _ => 1) fun x => (odd5 x).2)
    rw [zstab_eq, zstab_equal] at h
    simpa using h.trans (by norm_num)

end EveryCorrelation.Vote
