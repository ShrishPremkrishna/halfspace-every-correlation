import Band.Interfaces

/-! # First facts on a strict homogeneous sign and its first coefficients -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

theorem abs_sgn (a : Fin n → ℝ) (x : Cube n) : |sgn a x| ≤ 1 := by
  unfold sgn; rcases Real.sign_apply_eq (lin a x) with h | h | h <;> rw [h] <;> simp

theorem sgn_opp (a : Fin n → ℝ) (x : Cube n) : sgn a (opp x) = -sgn a x := by
  unfold sgn; rw [lin_opp, Real.sign_neg]

theorem nx_sq (a : Fin n → ℝ) : nx a ^ 2 = ∑ i, coeff (sgn a) {i} ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem dir_unit (h : 0 < nx a) : ∑ i, dir a i ^ 2 = 1 := by
  simp only [dir, div_pow]; rw [← sum_div, ← nx_sq, div_self (by positivity)]

theorem dir_sq_le_one (h : 0 < nx a) (i : Fin n) : dir a i ^ 2 ≤ 1 := by
  rw [← dir_unit h]; exact single_le_sum (f := fun i => dir a i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem BB_pos (h : 0 < nx a) : 0 < BB a := by
  refine (B4_nonneg (dir a)).lt_of_ne fun h0 => ?_
  have h1 := B4_pos (dir_unit h)
  rw [← h0] at h1; norm_num at h1

/-- A large coefficient makes `B` large. -/
theorem pow_le_BB (a : Fin n → ℝ) (i : Fin n) : dir a i ^ 4 ≤ BB a :=
  single_le_sum (f := fun i => dir a i ^ 4) (fun _ _ => by positivity) (mem_univ i)

theorem mean_dir (h : 0 < nx a) : (Ex fun x => sgn a x * lin (dir a) x) = nx a := by
  rw [Ex_mul_lin, dot]
  have e : ∀ i, dir a i * (Ex fun x => sgn a x * sg (x i)) = coeff (sgn a) {i} ^ 2 / nx a := fun i => by rw [← coeff_single, dir]; ring
  simp only [e]; rw [← sum_div, ← nx_sq, sq, mul_div_cancel_right₀ _ h.ne']

/-- Level one, and the rest. -/
theorem stab_split (r : ℝ) (a : Fin n → ℝ) : stab r (sgn a) = r * nx a ^ 2 + r ^ 2 * tail r (sgn a) := by
  have h0 : ∀ A : Finset (Fin n), r ^ A.card * coeff (sgn a) A ^ 2 = (if A.card = 1 then r * coeff (sgn a) A ^ 2 else 0) +
      r ^ 2 * (if 3 ≤ A.card then r ^ (A.card - 2) * coeff (sgn a) A ^ 2 else 0) := fun A => by
    rcases Nat.even_or_odd A.card with h | h
    · rw [coeff_odd (sgn_opp a) h]; simp
    · by_cases h1 : A.card = 1
      · simp [h1]
      · have h3 : 3 ≤ A.card := by obtain ⟨k, hk⟩ := h; omega
        rw [ite_eq_right h1, ite_eq_left h3, zero_add, ← mul_assoc, ← pow_add, show 2 + (A.card - 2) = A.card by omega]
  rw [stab, sum_congr rfl fun A _ => h0 A, sum_add_distrib, ← mul_sum, tail, sum_filter]
  congr 1
  have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
    ext A; simp [card_eq_one, eq_comm]
  rw [← sum_filter, e, sum_image (by intro i _ j _ h; simpa using h), nx_sq, mul_sum]

theorem k0_sq : k0 ^ 2 = 2 / π := sq_sqrt (by positivity)

theorem sig_pos (h0 : 0 < r) (h1 : r < 1) : 0 < sig r := div_pos h0 (sqrt_pos.2 (by nlinarith))

/-- `Joint` from the inverse bound and the mean of `χ`. -/
theorem joint_of {C R Xi : ℝ} (h : Polar r C R) (h' : ChiBound r C Xi) : Joint r C (R + 2 * k0 * sig r * Xi) := fun n v hv hB => by
  linarith [h n v hv hB, h' n v hv hB]

end
end Every.Band
