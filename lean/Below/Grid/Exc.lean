import Below.Grid.Interfaces
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # The coefficients of `C_S`: each is below that of the exponential of the absolute sums -/
namespace Every.Band.Grid
open Real Finset Every.Erasure Every.Band.Copy Every.Band.Small
open scoped PowerSeries
set_option linter.unusedSectionVars false
noncomputable section

theorem exc_zero (Λ : ℕ → ℝ) : exc Λ 0 = 1 := by rw [exc]
theorem exc_succ (Λ : ℕ → ℝ) (j : ℕ) : (j + 1) * exc Λ (j + 1) = ∑ i ∈ range (j + 1), (i + 1) * Λ (i + 1) * exc Λ (j - i) := by
  rw [exc, mul_div_cancel₀ _ (by positivity), Finset.sum_range fun i => ((i : ℝ) + 1) * Λ (i + 1) * exc Λ (j - i)]

theorem exc_nonneg {Λ : ℕ → ℝ} (h : ∀ i, 1 ≤ i → 0 ≤ Λ i) (m : ℕ) : 0 ≤ exc Λ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [exc_zero]; exact zero_le_one
    · have : 0 ≤ ((m : ℝ) + 1) * exc Λ (m + 1) := by
        rw [exc_succ]; exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg (by positivity) (h _ (by omega))) (ih _ (by omega))
      exact nonneg_of_mul_nonneg_right this (by positivity)

theorem exc_mono {Λ Λ' : ℕ → ℝ} (h : ∀ i, 1 ≤ i → 0 ≤ Λ i) (h' : ∀ i, 1 ≤ i → Λ i ≤ Λ' i) (m : ℕ) : exc Λ m ≤ exc Λ' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [exc_zero, exc_zero]
    · refine le_of_mul_le_mul_left (?_ : ((m : ℝ) + 1) * exc Λ (m + 1) ≤ (m + 1) * exc Λ' (m + 1)) (by positivity)
      rw [exc_succ, exc_succ]
      exact sum_le_sum fun i hi => mul_le_mul (mul_le_mul_of_nonneg_left (h' _ (by omega)) (by positivity)) (ih _ (by omega)) (exc_nonneg h _)
        (mul_nonneg (by positivity) ((h _ (by omega)).trans (h' _ (by omega))))

theorem exc_ge {Λ : ℕ → ℝ} (h : ∀ i, 1 ≤ i → 0 ≤ Λ i) {m : ℕ} (hm : 1 ≤ m) : Λ m ≤ exc Λ m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine le_of_mul_le_mul_left (?_ : ((m : ℝ) + 1) * Λ (m + 1) ≤ (m + 1) * exc Λ (m + 1)) (by positivity)
  rw [exc_succ]
  have := single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) * Λ (i + 1) * exc Λ (m - i)) (fun i _ => mul_nonneg (mul_nonneg (by positivity) (h _ (by omega))) (exc_nonneg h _)) (mem_range.2 (Nat.lt_succ_self m))
  simpa [exc_zero] using this

/-! ## The product of two exponentials -/

def EE (Λ : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk (exc Λ)
def LE (Λ : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun i => ((i : ℝ) + 1) * Λ (i + 1)

theorem EE_deriv (Λ : ℕ → ℝ) : PowerSeries.derivative (EE Λ) = LE Λ * EE Λ := by
  ext m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, EE, LE]
  simp only [PowerSeries.coeff_mk]
  rw [mul_comm, exc_succ]

theorem EE_unique {Λ : ℕ → ℝ} {f : ℝ⟦X⟧} (h0 : PowerSeries.coeff 0 f = 1) (h : PowerSeries.derivative f = LE Λ * f) (m : ℕ) : PowerSeries.coeff m f = exc Λ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [h0, exc_zero]
    · have h1 := congrArg (PowerSeries.coeff m) h
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, LE] at h1
      simp only [PowerSeries.coeff_mk] at h1
      refine mul_left_cancel₀ (show ((m : ℝ) + 1) ≠ 0 by positivity) ?_
      rw [exc_succ, mul_comm, h1]
      exact sum_congr rfl fun i hi => by rw [ih _ (by omega)]

theorem EE_mul (Λ Λ' : ℕ → ℝ) (m : ℕ) : PowerSeries.coeff m (EE Λ * EE Λ') = exc (fun i => Λ i + Λ' i) m := by
  refine EE_unique ?_ ?_ m
  · simp [PowerSeries.coeff_mul, EE, exc_zero]
  · rw [Derivation.leibniz, EE_deriv, EE_deriv]
    have : LE (fun i => Λ i + Λ' i) = LE Λ + LE Λ' := by ext i; simp [LE]; ring
    rw [this]; simp only [smul_eq_mul]; ring

/-- Coefficients of a product. -/
theorem prod_dom {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ⟦X⟧) (A : ι → ℕ → ℝ) (h0 : ∀ i, PowerSeries.coeff 0 (p i) = 1) (hA : ∀ i m, |PowerSeries.coeff m (p i)| ≤ A i m) (m : ℕ) :
    |PowerSeries.coeff m (∏ i ∈ s, p i)| ≤ exc (fun j => ∑ i ∈ s, A i j) m := by
  have A0 : ∀ i m, 0 ≤ A i m := fun i m => (abs_nonneg _).trans (hA i m)
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty, PowerSeries.coeff_one]; split_ifs with h
    · subst h; rw [exc_zero]; simp
    · rw [abs_zero]; exact exc_nonneg (fun i _ => by simp) m
  | insert i s hi ih =>
    rw [prod_insert hi]
    have e : (fun j => ∑ l ∈ insert i s, A l j) = fun j => A i j + ∑ l ∈ s, A l j := by funext j; rw [sum_insert hi]
    have h1 : ∀ m, |PowerSeries.coeff m (p i)| ≤ exc (A i) m := fun m => by
      rcases m with _ | m
      · rw [h0, exc_zero]; simp
      · exact (hA i _).trans (exc_ge (fun j _ => A0 i j) (by omega))
    rw [e, ← EE_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]; simp only [EE, PowerSeries.coeff_mk]
    exact mul_le_mul (h1 _) (ih _) (abs_nonneg _) (exc_nonneg (fun j _ => A0 i j) _)

variable {n : ℕ} {v : Fin n → ℝ} {s d : ℝ}

theorem Lc_nonneg (hs : 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : 0 ≤ Lc s a i := by unfold Lc; positivity

/-- The coefficients of `C_S`. -/
theorem coef_ec (h : Dir v s d) (S : Finset (Fin n)) (m : ℕ) : |PowerSeries.coeff m (Cs v S)| ≤ ec s (aS v S) m := by
  have s0 := h.s0
  have hb : ∀ i, v i ^ 2 ≤ s := fun i => by
    have h1 : (v i ^ 2) ^ 2 ≤ s ^ 2 := by rw [← h.B, B4, ← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
    exact le_of_sq_le_sq h1 s0.le
  refine (prod_dom univ _ (fun i m => (v i ^ 2) ^ m * |PowerSeries.coeff m (if i ∈ S then T0s else F0s)|) (fun i => ?_) (fun i m => ?_) m).trans ?_
  · rw [PowerSeries.coeff_rescale]; split_ifs
    · rw [cT0]; simp
    · rw [cF0]; simp
  · rw [PowerSeries.coeff_rescale, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v i ^ 2) ^ m)]
  refine exc_mono (fun i _ => sum_nonneg fun l _ => by positivity) (fun m hm => ?_) m
  have e : ∀ i, (v i ^ 2) ^ m * |PowerSeries.coeff m (if i ∈ S then T0s else F0s)| ≤ (v i ^ 2) ^ m * |PowerSeries.coeff m F0s| + if i ∈ S then (v i ^ 2) ^ m * |PowerSeries.coeff m T0s| else 0 := fun i => by
    split_ifs
    · have : 0 ≤ (v i ^ 2) ^ m * |PowerSeries.coeff m F0s| := by positivity
      linarith
    · rw [add_zero]
  refine (sum_le_sum fun i _ => e i).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_ite_mem, univ_inter, ← sum_mul, Lc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  · rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      rw [cF1]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      calc ∑ i, (v i ^ 2) ^ (j + 2) ≤ ∑ i, s ^ j * v i ^ 4 := sum_le_sum fun i _ => by
            rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hb i) j) (le_of_eq (by ring)) (by positivity) (by positivity)
        _ = s ^ (j + 2) := by rw [← mul_sum]; have := h.B; rw [B4] at this; rw [this]; ring
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, aS, sum_mul]
    exact sum_le_sum fun i _ => by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hb i) j) (sq_nonneg _)

end
end Every.Band.Grid
