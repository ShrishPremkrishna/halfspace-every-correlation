import Band.Dual.Signed.Collide

/-! # The contraction `𝒜` at a fixed frequency `x`, and its marked bounds

`b i = v i ^ 2`, `N = e^(x²/2)`. For a function `h` of the set `S`, `AA b x h = ∑_{|S| odd} (|S|-2)!! x^(|S|-1) (∏_S b) h S`; this is D's `𝒜 h`. -/
namespace Every.Band.Dual.Sig
open Real Finset
open scoped Nat
noncomputable section
variable {n : ℕ} {b g h : Fin n → ℝ} {x : ℝ}

def AA (b : Fin n → ℝ) (x : ℝ) (h : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), if Odd S.card then ((S.card - 2)‼ : ℕ) * x ^ (S.card - 1) * (∏ i ∈ S, b i) * h S else 0

theorem AA_mono (hb : ∀ i, 0 ≤ b i) {h k : Finset (Fin n) → ℝ} (hk : ∀ S, h S ≤ k S) : AA b x h ≤ AA b x k := by
  refine sum_le_sum fun S _ => ?_
  split_ifs with ho
  · obtain ⟨l, hl⟩ := ho
    refine mul_le_mul_of_nonneg_left (hk S) (mul_nonneg (mul_nonneg (by positivity) ?_) (prod_nonneg fun i _ => hb i))
    rw [hl, Nat.add_sub_cancel, pow_mul]; positivity
  · exact le_rfl
theorem AA_add (b : Fin n → ℝ) (x : ℝ) (h k : Finset (Fin n) → ℝ) : AA b x (fun S => h S + k S) = AA b x h + AA b x k := by
  rw [AA, AA, AA, ← sum_add_distrib]; refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring
theorem AA_mul (b : Fin n → ℝ) (x c : ℝ) (h : Finset (Fin n) → ℝ) : AA b x (fun S => c * h S) = c * AA b x h := by
  rw [AA, AA, mul_sum]; refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

theorem odd_fac (l : ℕ) : (((2 * l + 1)! : ℕ) : ℝ) * ep l = (2 * l + 1) * ((2 * l - 1)‼ : ℕ) := by
  induction l with
  | zero => simp [ep]
  | succ l ih =>
    have := ep_step l
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * l + 1 + 1), Nat.factorial_succ (2 * l + 1), dfac_succ]
    push_cast
    linear_combination (2 * (l : ℝ) + 3) * (2 * l + 1)! * this + (2 * (l : ℝ) + 3) * ih

/-- By size, `|S| = 2l+1`. -/
theorem AA_sum (b : Fin n → ℝ) (x : ℝ) (h : Finset (Fin n) → ℝ) :
    HasSum (fun l : ℕ => ep l / (2 * l + 1) * (x ^ 2) ^ l * (((2 * l + 1)! : ℕ) * ∑ S ∈ univ.powersetCard (2 * l + 1), (∏ i ∈ S, b i) * h S)) (AA b x h) := by
  refine (odd_sum (F := fun S => if Odd S.card then ((S.card - 2)‼ : ℕ) * x ^ (S.card - 1) * (∏ i ∈ S, b i) * h S else 0) fun S hS => ite_eq_right hS).congr_fun fun l => ?_
  have e : ∀ S ∈ univ.powersetCard (2 * l + 1), (if Odd S.card then ((S.card - 2)‼ : ℕ) * x ^ (S.card - 1) * (∏ i ∈ S, b i) * h S else 0) =
      ((2 * l - 1)‼ : ℕ) * (x ^ 2) ^ l * ((∏ i ∈ S, b i) * h S) := fun S hS => by
    rw [(mem_powersetCard.1 hS).2, ite_eq_left ⟨l, rfl⟩, show 2 * l + 1 - 2 = 2 * l - 1 by omega, Nat.add_sub_cancel, pow_mul]; ring
  rw [sum_congr rfl e, ← mul_sum]
  have := odd_fac l
  have h0 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination ((x ^ 2) ^ l * ∑ S ∈ univ.powersetCard (2 * l + 1), (∏ i ∈ S, b i) * h S) * this

/-- `F_0`. -/
def F0 (x : ℝ) : ℝ := ∑' l : ℕ, ep l / (2 * l + 1) * (x ^ 2) ^ l

theorem F0_sum (x : ℝ) : HasSum (fun l : ℕ => ep l / (2 * l + 1) * (x ^ 2) ^ l) (F0 x) := by
  refine (Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) (ep_sums (x ^ 2)).1.summable).hasSum
  · have := ep_nonneg l; positivity
  · exact mul_le_mul_of_nonneg_right (div_le_self (ep_nonneg l) (by linarith [l.cast_nonneg (α := ℝ)])) (by positivity)

theorem F0_le (x : ℝ) : F0 x ≤ exp (x ^ 2 / 2) :=
  hasSum_le (fun l => mul_le_mul_of_nonneg_right (div_le_self (ep_nonneg l) (by linarith [l.cast_nonneg (α := ℝ)])) (by positivity)) (F0_sum x) (ep_sums (x ^ 2)).1

theorem wt_nonneg (x : ℝ) (l : ℕ) : 0 ≤ ep l / (2 * l + 1) * (x ^ 2) ^ l := by have := ep_nonneg l; positivity

variable (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i = 1)
include hb h1

theorem AA_one : AA b x (fun _ => 1) ≤ F0 x ∧ F0 x - (∑ i, b i ^ 2) * (x ^ 2 * exp (x ^ 2 / 2)) / 2 ≤ AA b x fun _ => 1 := by
  have a := AA_sum b x fun _ => 1
  have e (l : ℕ) : (((2 * l + 1)! : ℕ) : ℝ) * ∑ S ∈ univ.powersetCard (2 * l + 1), (∏ i ∈ S, b i) * 1 = QQ univ b (2 * l + 1) := by simp [QQ]
  simp only [e] at a
  constructor
  · exact hasSum_le (fun l => mul_le_of_le_one_right (wt_nonneg x l) (QQ_le_one hb h1 _ _)) a (F0_sum x)
  · have k := (F0_sum x).sub (((ep_sums (x ^ 2)).2.1.mul_left (∑ i, b i ^ 2)).div_const 2)
    refine hasSum_le (fun l => ?_) k a
    have q := mul_le_mul_of_nonneg_left (QQ_ge hb h1 (2 * l + 1)) (wt_nonneg x l)
    refine le_trans (le_of_eq ?_) q
    have : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- The marked sum `w_S = ∑_{i ∈ S} b i`. -/
theorem AA_w : AA b x (fun S => ∑ i ∈ S, b i) ≤ (∑ i, b i ^ 2) * exp (x ^ 2 / 2) ∧
    (∑ i, b i ^ 2) * exp (x ^ 2 / 2) - (∑ i, b i ^ 3) * (x ^ 2 * exp (x ^ 2 / 2)) - (∑ i, b i ^ 2) ^ 2 * ((x ^ 2 + (x ^ 2) ^ 2) * exp (x ^ 2 / 2)) / 2 ≤
      AA b x fun S => ∑ i ∈ S, b i := by
  have a := AA_sum b x fun S => ∑ i ∈ S, b i
  have e (l : ℕ) : ep l / (2 * l + 1) * (x ^ 2) ^ l * (((2 * l + 1)! : ℕ) * ∑ S ∈ univ.powersetCard (2 * l + 1), (∏ i ∈ S, b i) * ∑ i ∈ S, b i) =
      ep l * (x ^ 2) ^ l * MM b (2 * l) := by
    rw [mark_one b (2 * l)]
    have : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  simp only [e] at a
  obtain ⟨s0, s1, s2⟩ := ep_sums (x ^ 2)
  have w (l : ℕ) : 0 ≤ ep l * (x ^ 2) ^ l := mul_nonneg (ep_nonneg l) (by positivity)
  constructor
  · refine hasSum_le (fun l => ?_) a (s0.mul_left (∑ i, b i ^ 2))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (MM_le hb h1 _) (w l)
  · refine hasSum_le (fun l => ?_) (((s0.mul_left (∑ i, b i ^ 2)).sub (s1.mul_left (∑ i, b i ^ 3))).sub ((s2.mul_left ((∑ i, b i ^ 2) ^ 2)).div_const 2)) a
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (MM_ge hb h1 (2 * l)) (w l))
    push_cast; ring

/-- Ordered pairs. -/
theorem AA_pair : AA b x (fun S => ∑ i ∈ S, b i * ∑ k ∈ S.erase i, b k) ≤ (∑ i, b i ^ 2) ^ 2 * (x ^ 2 * exp (x ^ 2 / 2)) := by
  refine hasSum_le (fun l => ?_) (AA_sum b x fun S => ∑ i ∈ S, b i * ∑ k ∈ S.erase i, b k) ((ep_sums (x ^ 2)).2.1.mul_left ((∑ i, b i ^ 2) ^ 2))
  rcases l with _ | l
  · have : ∑ S ∈ univ.powersetCard (2 * 0 + 1), (∏ i ∈ S, b i) * ∑ i ∈ S, b i * ∑ k ∈ S.erase i, b k = 0 := sum_eq_zero fun S hS => by
      obtain ⟨i, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hS).2
      simp
    rw [this]; simp
  · refine (mul_le_mul_of_nonneg_left (mark_two hb h1 (2 * l + 1)) (wt_nonneg x (l + 1))).trans (le_of_eq ?_)
    have : (2 * (l : ℝ) + 1 + 2) ≠ 0 := by positivity
    have : (2 * ((l : ℝ) + 1) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

omit h1 in
/-- One marked factor, the other factors `g`: for the replacements in `Signed`. -/
theorem AA_mark (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) :
    AA b x (fun S => ∑ i ∈ S, h i * ∏ k ∈ S.erase i, g k) ≤ ∑ i, b i * h i * exp ((x * ∑ k ∈ univ.erase i, b k * g k) ^ 2 / 2) := by
  have r := hasSum_sum (s := univ) (f := fun (i : Fin n) (l : ℕ) => b i * h i * (ep l * ((x * ∑ k ∈ univ.erase i, b k * g k) ^ 2) ^ l))
    fun i _ => (ep_sums ((x * ∑ k ∈ univ.erase i, b k * g k) ^ 2)).1.mul_left (b i * h i)
  refine hasSum_le (fun l => ?_) (AA_sum b x fun S => ∑ i ∈ S, h i * ∏ k ∈ S.erase i, g k) r
  have e : ∑ S ∈ univ.powersetCard (2 * l + 1), (∏ i ∈ S, b i) * ∑ i ∈ S, h i * ∏ k ∈ S.erase i, g k =
      ∑ S ∈ univ.powersetCard (2 * l + 1), ∑ i ∈ S, b i * h i * ∏ k ∈ S.erase i, b k * g k := by
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase S b hi, prod_mul_distrib]; ring
  rw [e, mark_mul univ (2 * l) (fun k => b k * g k) fun i => b i * h i, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have q := QQ_le (fun k => mul_nonneg (hb k) (hg k)) (univ.erase i) (2 * l)
  have w : 0 ≤ ep l * (x ^ 2) ^ l * (b i * h i) := mul_nonneg (mul_nonneg (ep_nonneg l) (by positivity)) (mul_nonneg (hb i) (hh i))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left q w).trans (le_of_eq ?_))
  · have : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  · rw [mul_pow, mul_pow _ _ l, pow_mul (∑ k ∈ univ.erase i, b k * g k)]; ring

end
end Every.Band.Dual.Sig
