import Band.Dual.Cert.Iv

/-! # The exponential of an interval -/
namespace Every.Band.Dual.Cert
open Real
noncomputable section

/-- An upper bound of a nonnegative number. -/
def Ub (x : ℝ) (a : ℕ) : Prop := 0 ≤ x ∧ x * N ≤ a
theorem Ub.mu {x y : ℝ} {a b : ℕ} (h : Ub x a) (g : Ub y b) : Ub (x * y) (Iv.mu a b) := by
  have n := N0
  refine ⟨mul_nonneg h.1 g.1, le_trans ?_ (ndiv_hi (a * b) N)⟩
  rw [le_div_iff₀ n]; push_cast
  linarith [mul_le_mul h.2 g.2 (mul_nonneg g.1 n.le) (Nat.cast_nonneg a)]
theorem Ub.sq10 {x : ℝ} {a : ℕ} (h : Ub (exp (x / 1024)) a) : Ub (exp x) (Iv.sq10 a) := by
  have s {y : ℝ} {b : ℕ} (h : Ub (exp y) b) : Ub (exp (2 * y)) (Iv.mu b b) := by rw [two_mul, exp_add]; exact h.mu h
  have := s (s (s (s (s (s (s (s (s (s h)))))))))
  rwa [show 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (x / 1024)))))))))) = x by ring] at this

theorem exp_two {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1 - x + x * x / 2 := by
  have q := quadratic_le_exp_of_nonneg h
  have e : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have s : exp (-x) * (1 + x + x ^ 2 / 2) ≤ 1 := (mul_le_mul_of_nonneg_left q (exp_pos _).le).trans e.le
  refine le_of_mul_le_mul_right (s.trans ?_) (show 0 < 1 + x + x ^ 2 / 2 by positivity)
  have : 0 ≤ x ^ 4 := by positivity
  linarith [show (1 - x + x * x / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 by ring]

theorem expU_le {x : ℝ} {a : ℤ} (h : x * N ≤ a) (h1 : a ≤ N) : exp x * N ≤ (Iv.expU a : ℕ) := by
  have n := N0
  cases a with
  | ofNat a =>
    set z : ℝ := ((a / 1024 + 1 : ℕ) : ℝ) / N with hz
    have e : z * N = ((a / 1024 + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ n.ne'
    have z0 : 0 ≤ z := by positivity
    have z1 : z ≤ 1 := by
      rw [hz, div_le_one n]
      have : a ≤ N := Int.ofNat_le.1 h1
      have : a / 1024 + 1 ≤ N := by unfold N at *; omega
      exact_mod_cast this
    have xz : x / 1024 ≤ z := by
      refine le_of_mul_le_mul_right ?_ n
      rw [e]; refine le_trans ?_ (ndiv_hi a 1024)
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    refine (Ub.sq10 ⟨(exp_pos _).le, ?_⟩).2
    have k := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := z) (by rwa [abs_of_nonneg z0]))).2
    have m := (Ub.mu ⟨z0, e.le⟩ ⟨z0, e.le⟩).2
    refine (mul_le_mul_of_nonneg_right ((exp_le_exp.2 xz).trans (show exp z ≤ 1 + z + z * z by linarith)) n.le).trans ?_
    change _ ≤ ((N + (a / 1024 + 1) + Iv.mu (a / 1024 + 1) (a / 1024 + 1) : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_add, ← e]; linarith
  | negSucc a =>
    set z : ℝ := ((a / 1024 : ℕ) : ℝ) / N with hz
    have e : z * N = ((a / 1024 : ℕ) : ℝ) := div_mul_cancel₀ _ n.ne'
    have z0 : 0 ≤ z := by positivity
    have xz : x / 1024 ≤ -z := by
      refine le_of_mul_le_mul_right ?_ n
      have := ndiv_lo a 1024
      change ((a / 1024 : ℕ) : ℝ) ≤ _ at this
      rw [neg_mul, e]
      rw [Int.cast_negSucc] at h
      push_cast at h this ⊢
      linarith
    refine (Ub.sq10 ⟨(exp_pos _).le, ?_⟩).2
    have m := (Ub.mu ⟨z0, e.le⟩ ⟨z0, e.le⟩).2
    refine (mul_le_mul_of_nonneg_right ((exp_le_exp.2 xz).trans (exp_two z0)) n.le).trans ?_
    have d := ndiv_hi (Iv.mu (a / 1024) (a / 1024)) 2
    have s : (N : ℝ) ≤ ((N - a / 1024 : ℕ) : ℝ) + ((a / 1024 : ℕ) : ℝ) := by exact_mod_cast le_tsub_add
    change _ ≤ ((N - a / 1024 + Nat.succ (Nat.div (Iv.mu (a / 1024) (a / 1024)) 2) : ℕ) : ℝ)
    rw [Nat.cast_add]; rw [← e] at s; push_cast at d ⊢; linarith

theorem In.exp {x : ℝ} {I : Iv} (h : In x I) : In (exp x) I.exp := fun k => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 k
  have b := nn_iff.1 b
  change 0 ≤ (N : ℤ) - I.hi at b
  exact ⟨by simpa [Iv.exp] using mul_nonneg (exp_pos x).le N0.le, expU_le (h a).2 (by omega)⟩
end
end Every.Band.Dual.Cert
