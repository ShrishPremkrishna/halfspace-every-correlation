import Below.Small.Brak
import Below.Small.ScalA

/-! # The moments of the disagreement (`A_*`) -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure
open scoped Nat
noncomputable section
variable {n : ℕ} {v w : Fin n → ℝ}

theorem range_even (F : ℕ → ℝ) (hF : ∀ j, F (2 * j + 1) = 0) (k : ℕ) : ∑ i ∈ range (2 * k + 1), F i = ∑ j ∈ range (k + 1), F (2 * j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, hF, sum_range_succ _ (k + 1), add_zero]; rfl

theorem even_part (y a : ℝ) (k : ℕ) : ((a * 1 + y) ^ (2 * k) + (a * -1 + y) ^ (2 * k)) / 2 = ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) * a ^ (2 * j) * y ^ (2 * k - 2 * j) := by
  rw [add_pow, add_pow, ← sum_add_distrib, sum_div,
    range_even (fun i => ((a * 1) ^ i * y ^ (2 * k - i) * ((2 * k).choose i : ℝ) + (a * -1) ^ i * y ^ (2 * k - i) * ((2 * k).choose i : ℝ)) / 2) fun j => by
      rw [mul_pow a (-1), Odd.neg_one_pow ⟨j, rfl⟩]; ring]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow a (-1), Even.neg_one_pow ⟨j, by ring⟩]; ring

theorem dbl_fac (k : ℕ) : dbl k * (2 ^ k * (k ! : ℝ)) = ((2 * k)! : ℝ) := by
  induction k with
  | zero => simp [dbl]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k, dbl, pow_succ]
    push_cast; linear_combination (2 * (k : ℝ) + 1) * (2 * k + 2) * ih

theorem choose_dbl {k j : ℕ} (hj : j ≤ k) : ((2 * k).choose (2 * j) : ℝ) * dbl (k - j) ≤ (k.choose j : ℝ) * dbl k := by
  have a := dbl_fac k
  have b := dbl_fac (k - j)
  have c : (2 ^ j * (j ! : ℝ)) ≤ ((2 * j)! : ℝ) := by exact_mod_cast fac_two j
  rw [Nat.cast_choose ℝ (by omega : 2 * j ≤ 2 * k), Nat.cast_choose ℝ hj, show 2 * k - 2 * j = 2 * (k - j) by omega, ← a, ← b]
  have d1 := dbl_pos (k - j)
  have d2 := dbl_pos k
  have f1 : (0 : ℝ) < ((k - j)! : ℝ) := by positivity
  have f2 : (0 : ℝ) < (j ! : ℝ) := by positivity
  have f3 : (0 : ℝ) < ((2 * j)! : ℝ) := by positivity
  have e : (2 : ℝ) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  have e1 : dbl k * (2 ^ k * (k ! : ℝ)) / (((2 * j)! : ℝ) * (dbl (k - j) * (2 ^ (k - j) * ((k - j)! : ℝ)))) * dbl (k - j) = dbl k * (k ! : ℝ) / ((k - j)! : ℝ) * (2 ^ j / ((2 * j)! : ℝ)) := by
    rw [e]; field_simp
  have e2 : (k ! : ℝ) / ((j ! : ℝ) * ((k - j)! : ℝ)) * dbl k = dbl k * (k ! : ℝ) / ((k - j)! : ℝ) * (1 / (j ! : ℝ)) := by field_simp
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ f3 f2]; linarith

/-- The even moments of a sign sum are at most the Gaussian ones. -/
theorem even_mom (w : Fin n → ℝ) : ∀ k : ℕ, (Ex fun x => lin w x ^ (2 * k)) ≤ dbl k * dot w w ^ k := by
  induction n with
  | zero =>
    intro k; rcases k with _ | k
    · simp [Ex, lin, dot, dbl]
    · simp [Ex, lin, dot]
  | succ n ih =>
    intro k
    have h : ∀ x : Cube n, (lin w (Fin.cons true x) ^ (2 * k) + lin w (Fin.cons false x) ^ (2 * k)) / 2 =
        ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) * w 0 ^ (2 * j) * lin (Fin.tail w) x ^ (2 * k - 2 * j) := fun x => by
      simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]; exact even_part _ _ k
    rw [Ex_succ, Ex_congr h, Ex_sum, dot_succ, add_pow, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [Ex_mul_left, show 2 * k - 2 * j = 2 * (k - j) by omega]
    have d0 : 0 ≤ dot (Fin.tail w) (Fin.tail w) := sum_nonneg fun i _ => mul_self_nonneg _
    have p : 0 ≤ w 0 ^ (2 * j) := by rw [pow_mul]; positivity
    calc _ ≤ ((2 * k).choose (2 * j) : ℝ) * w 0 ^ (2 * j) * (dbl (k - j) * dot (Fin.tail w) (Fin.tail w) ^ (k - j)) := mul_le_mul_of_nonneg_left (ih _ _) (by positivity)
      _ = ((2 * k).choose (2 * j) : ℝ) * dbl (k - j) * (w 0 ^ (2 * j) * dot (Fin.tail w) (Fin.tail w) ^ (k - j)) := by ring
      _ ≤ (k.choose j : ℝ) * dbl k * (w 0 ^ (2 * j) * dot (Fin.tail w) (Fin.tail w) ^ (k - j)) := mul_le_mul_of_nonneg_right (choose_dbl hj') (by positivity)
      _ = _ := by rw [pow_mul, sq]; ring

/-- The moments of the disagreement from a direction `w` that dominates `v` where `A > 0`. -/
theorem AM_bounds {f : Cube n → ℝ} {d a : ℝ} (hd : 0 < d) (hw : dot w w ≤ d ^ 2) (h0 : ∀ x, 0 ≤ Af f v x) (h2 : ∀ x, Af f v x ≤ 2)
    (hA : ∀ x, 0 < Af f v x → |lin v x| ≤ |lin w x|) (ha : (Ex fun x => Af f v x * |lin v x|) ≤ a) :
    AM f v 1 ≤ a / 4 + 240 * d ^ 6 ∧ ∀ h, AM f v h ≤ 2 * (d ^ (2 * h + 1) * dbl (h + 1)) := by
  have w0 : 0 ≤ dot w w := sum_nonneg fun i _ => mul_self_nonneg _
  have em : ∀ k, (Ex fun x => lin w x ^ (2 * k)) ≤ dbl k * d ^ (2 * k) := fun k => (even_mom w k).trans (by
    rw [pow_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 hw k) (dbl_pos k).le)
  constructor
  · have p : ∀ x, Af f v x * |lin v x| ^ (2 * 1 + 1) ≤ 1 / 4 * (Af f v x * |lin v x|) + 16 * lin w x ^ (2 * 3) := fun x => by
      have u0 := abs_nonneg (lin v x)
      have e6 : lin w x ^ (2 * 3) = |lin w x| ^ 6 := (Even.pow_abs (by decide) _).symm
      rcases (h0 x).eq_or_lt with c | c
      · rw [← c, zero_mul, zero_mul]; rw [e6]; positivity
      have uw := hA x c
      rw [e6]
      rcases le_total |lin v x| (1 / 2) with b | b
      · have : Af f v x * |lin v x| ^ (2 * 1 + 1) ≤ 1 / 4 * (Af f v x * |lin v x|) := by
          have : |lin v x| ^ 2 ≤ 1 / 4 := by nlinarith
          calc _ = |lin v x| ^ 2 * (Af f v x * |lin v x|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
        have : 0 ≤ 16 * |lin w x| ^ 6 := by positivity
        linarith
      · have b1 : |lin v x| ^ 3 ≤ |lin w x| ^ 3 := pow_le_pow_left₀ u0 uw 3
        have b2 : 1 / 8 ≤ |lin w x| ^ 3 := by have := pow_le_pow_left₀ (by norm_num) (b.trans uw) 3; norm_num at this ⊢; linarith
        have b3 : |lin v x| ^ 3 ≤ 8 * |lin w x| ^ 6 := by nlinarith
        have b4 : Af f v x * |lin v x| ^ (2 * 1 + 1) ≤ 2 * (8 * |lin w x| ^ 6) := mul_le_mul (h2 x) b3 (by positivity) (by norm_num)
        have : 0 ≤ 1 / 4 * (Af f v x * |lin v x|) := by positivity
        rw [show 2 * 1 + 1 = 3 from rfl] at b4 ⊢; linarith
    refine (Ex_mono p).trans ?_
    rw [Ex_add, Ex_mul_left, Ex_mul_left]
    have := em 3
    norm_num [dbl] at this ⊢; linarith
  · intro h
    have p : ∀ x, Af f v x * |lin v x| ^ (2 * h + 1) ≤ d * lin w x ^ (2 * h) + 1 / d * lin w x ^ (2 * (h + 1)) := fun x => by
      have u0 := abs_nonneg (lin v x)
      have y0 := abs_nonneg (lin w x)
      have e1 : lin w x ^ (2 * h) = |lin w x| ^ (2 * h) := (Even.pow_abs ⟨h, by ring⟩ _).symm
      have e2 : lin w x ^ (2 * (h + 1)) = |lin w x| ^ (2 * h) * |lin w x| ^ 2 := by rw [← pow_add]; exact (Even.pow_abs ⟨h + 1, by ring⟩ _).symm
      rw [e1, e2]
      have r0 : 0 ≤ d * |lin w x| ^ (2 * h) + 1 / d * (|lin w x| ^ (2 * h) * |lin w x| ^ 2) := by positivity
      rcases (h0 x).eq_or_lt with c | c
      · rw [← c, zero_mul]; exact r0
      have b1 : Af f v x * |lin v x| ^ (2 * h + 1) ≤ 2 * |lin w x| ^ (2 * h + 1) := mul_le_mul (h2 x) (pow_le_pow_left₀ u0 (hA x c) _) (by positivity) (by norm_num)
      have b2 : 2 * |lin w x| ≤ d + 1 / d * |lin w x| ^ 2 := by
        have : d + 1 / d * |lin w x| ^ 2 - 2 * |lin w x| = (d - |lin w x|) ^ 2 / d := by field_simp; ring
        have : 0 ≤ (d - |lin w x|) ^ 2 / d := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ |lin w x| ^ (2 * h) by positivity)
      rw [pow_succ |lin w x|] at b1; linarith
    refine (Ex_mono p).trans ?_
    rw [Ex_add, Ex_mul_left, Ex_mul_left]
    have a1 := mul_le_mul_of_nonneg_left (em h) hd.le
    have a2 := mul_le_mul_of_nonneg_left (em (h + 1)) (show 0 ≤ 1 / d by positivity)
    have e3 : 1 / d * (dbl (h + 1) * d ^ (2 * (h + 1))) = d ^ (2 * h + 1) * dbl (h + 1) := by rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, pow_succ d (2 * h + 1)]; field_simp
    have e4 : d * (dbl h * d ^ (2 * h)) = d ^ (2 * h + 1) * dbl h := by rw [pow_succ]; ring
    have e5 : dbl h ≤ dbl (h + 1) := by rw [dbl]; have := dbl_pos h; nlinarith [mul_nonneg (show (0 : ℝ) ≤ h by positivity) this.le]
    have := mul_le_mul_of_nonneg_left e5 (show 0 ≤ d ^ (2 * h + 1) by positivity)
    rw [e3] at a2; rw [e4] at a1; linarith

end
end Every.Band.Small
