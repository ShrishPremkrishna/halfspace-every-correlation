import Challenge
import Gauss.Kernel

/-! # Kalai's formula for three candidates and one weight vector -/
noncomputable section
namespace EveryCorrelation.Vote
open Every Every.Noise Real Finset
variable {n : ℕ}

def rule (a : Fin n → ℝ) (x : Fin n → Bool) := Real.sign (score a x)

lemma flip_rule (a : Fin n → ℝ) (x : Fin n → Bool) : rule a (fun i => !x i) = -rule a x := by
  rw [rule, rule, ← Real.sign_neg]
  congr 1
  rw [score, score, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- The mean over all profiles. -/
def avg (F : (Fin n → Ranking) → ℝ) : ℝ := (∑ p, F p) / 6 ^ n

lemma avg_sub (F G : (Fin n → Ranking) → ℝ) : avg (fun p => F p - G p) = avg F - avg G := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

lemma avg_const (c : ℝ) : avg (fun _ : Fin n → Ranking => c) = c := by
  rw [avg, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- The law of one voter's bits in two comparisons, the second one reversed: correlation `1/3`. -/
def law (x y : Bool) : ℝ := (1 + 1 / 3 * sg x * sg y) / 4

def Agrees (u v : Ranking → Bool) : Prop :=
  ∀ x y : Bool, (∑ t, if u t = x ∧ (!v t) = y then (1 : ℝ) / 6 else 0) = law x y

lemma pairs : Agrees ab bc ∧ Agrees bc ca ∧ Agrees ca ab := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;>
    norm_num [ab, bc, ca, law, sg, Fin.sum_univ_succ]

/-- The mean of a product over the profiles is the mean over pairs with the law of one voter's bits. -/
lemma push {u v : Ranking → Bool} (h : Agrees u v) (f g : (Fin n → Bool) → ℝ) :
    avg (fun p => f (u ∘ p) * g (fun i => !(v ∘ p) i)) = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (∏ i, law (x i) (y i)) * (f x * g y) := by
  have e (x y : Fin n → Bool) : ∏ i, law (x i) (y i) = ∑ p : Fin n → Ranking, if u ∘ p = x ∧ (fun i => !(v ∘ p) i) = y then (1 / 6 : ℝ) ^ n else 0 := by
    simp only [← h _ _]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with hh
    · rw [prod_congr rfl fun i _ => ite_eq_left ⟨congrFun hh.1 i, congrFun hh.2 i⟩, prod_const, card_univ, Fintype.card_fin]
    · have : ∃ i, ¬(u (p i) = x i ∧ (!v (p i)) = y i) := by
        by_contra hc; push Not at hc
        exact hh ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
      obtain ⟨i, hi⟩ := this
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [e, sum_mul, ite_mul, zero_mul]
  rw [(sum_congr rfl fun x _ => sum_comm).trans sum_comm, avg, sum_div]
  refine sum_congr rfl fun p _ => ?_
  simp only [ite_and, sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
  rw [one_div, inv_pow]; ring

lemma pair_stab (f : (Fin n → Bool) → ℝ) : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (∏ i, law (x i) (y i)) * (f x * f y) = stability (1 / 3) f := by
  change _ = stab (1 / 3) f
  rw [stab_eq_kernel]
  unfold Ex
  simp only [law, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, kernel, mul_sum, sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
  ring

lemma pair_avg (a : Fin n → ℝ) {u v : Ranking → Bool} (h : Agrees u v) :
    avg (fun p => rule a (u ∘ p) * rule a (v ∘ p)) = -stability (1 / 3) (rule a) := by
  have e := push h (rule a) (rule a)
  rw [pair_stab] at e
  rw [← e, avg, avg, ← neg_div, ← sum_neg_distrib]
  simp only [flip_rule, mul_neg, neg_neg]

open Classical in
lemma point (a : Fin n → ℝ) (h : NoTies a) (p : Fin n → Ranking) :
    4 * (if winner a p then (1 : ℝ) else 0) =
      3 - rule a (ab ∘ p) * rule a (bc ∘ p) - rule a (bc ∘ p) * rule a (ca ∘ p) - rule a (ca ∘ p) * rule a (ab ∘ p) := by
  have aux (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
      4 * (if (0 < x ∧ z < 0) ∨ (0 < y ∧ x < 0) ∨ (0 < z ∧ y < 0) then (1 : ℝ) else 0) =
        3 - x.sign * y.sign - y.sign * z.sign - z.sign * x.sign := by
    rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b <;>
      rcases lt_or_gt_of_ne hz with c | c <;>
      norm_num [a, b, c, a.not_gt, b.not_gt, c.not_gt, Real.sign_of_neg, Real.sign_of_pos]
  convert aux _ _ _ (h (ab ∘ p)) (h (bc ∘ p)) (h (ca ∘ p)) using 1
  · congr 2
  · rfl

theorem kalai (a : Fin n → ℝ) (h : NoTies a) : probability a = 3 / 4 + 3 / 4 * stability (1 / 3) (rule a) := by
  classical
  have e : avg (fun p => 4 * (if winner a p then (1 : ℝ) else 0)) = 4 * probability a := by
    rw [avg, probability, ← mul_sum, mul_div_assoc]
  have eq := congrArg avg (funext (point a h))
  rw [avg_sub, avg_sub, avg_sub, avg_const, pair_avg a pairs.1, pair_avg a pairs.2.1, pair_avg a pairs.2.2, e] at eq
  linarith

lemma half_eq (a : Fin n → ℝ) (ha : NoTies a) : half a 0 1 = rule a := by
  funext x
  change (if score a x = 0 then (1 : ℝ) else Real.sign (score a x - 0)) = _
  rw [ite_eq_right (ha x), sub_zero, rule]

/-- The strict bound, from the comparison at `r = 1/3`. -/
theorem condorcet_of (h : comparison) : condorcet := by
  intro n a ha
  have hh := h (1 / 3) (by norm_num) (by norm_num) n a 0 1 (.inl rfl)
  rw [half_eq a ha] at hh
  rw [kalai a ha, guilbaud, show 3 / (2 * π) * arcsin (1 / 3) = 3 / 4 * (2 / π * arcsin (1 / 3)) by ring]
  linarith only [hh]

/-- The table lists the six strict orders: no repetition and no cycle. -/
example : Function.Injective (fun i => (ab i, bc i, ca i)) ∧ ∀ i, ¬(ab i = bc i ∧ bc i = ca i) := by decide

end EveryCorrelation.Vote
