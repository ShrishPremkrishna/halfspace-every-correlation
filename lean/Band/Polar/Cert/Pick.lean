import Band.Polar.Cert.Env

/-! # The choices in the minima, and what increases in `B` -/
noncomputable section
namespace Band.Cert
open Real

variable {l u c i s d100 : ℕ} {r q B D T a z Z C : ℝ}

/-- The two choices in a minimum: `(1,0)` or `(0,2y)`. -/
lemma pick {A A' : ℕ} {α β : ℝ} (hr : 0 < r) (hq : 0 < q) (h : i ≠ 0 → Up (1/q*α) A) (h' : Up (2*(r*β)) A') :
    ∃ cA cB : ℝ, 0 ≤ cA ∧ 0 ≤ cB ∧ (∀ X, 0 < X → 1-exp (-(2*(r*q)*X)) ≤ cA+cB*X) ∧ Up (cA/q*α+cB/q*β) (mn i A A') := by
  have o : ∃ cA cB : ℝ, 0 ≤ cA ∧ 0 ≤ cB ∧ (∀ X, 0 < X → 1-exp (-(2*(r*q)*X)) ≤ cA+cB*X) ∧ Up (cA/q*α+cB/q*β) A' := by
    refine ⟨0,2*(r*q),le_rfl,by positivity,fun X _ => by linarith [add_one_le_exp (-(2*(r*q)*X))],?_⟩
    rwa [show 0/q*α+2*(r*q)/q*β = 2*(r*β) by field_simp; ring]
  unfold mn
  split
  · exact o
  · next hi =>
    rcases le_total A A' with k|k
    · rw [min_eq_left k]
      refine ⟨1,0,zero_le_one,le_rfl,fun X _ => by linarith [exp_pos (-(2*(r*q)*X))],?_⟩
      rw [show 1/q*α+0/q*β = 1/q*α by ring]; exact h hi
    · rwa [min_eq_right k]

/-- The same for `min (2y) (2/T)`. -/
lemma pickτ {A A' : ℕ} {ε : ℝ} (hr : 0 < r) (hq : 0 < q) (hT : 0 < T) (h : i ≠ 0 → Up (1/q*(2/T*ε)) A) (h' : Up (2*(r*ε)) A') :
    ∃ τ : ℝ, 0 ≤ τ ∧ (∀ X, T < X → min (2*(r*q)*X) 2 ≤ τ*X) ∧ Up (τ/q*ε) (mn i A A') := by
  have o : ∃ τ : ℝ, 0 ≤ τ ∧ (∀ X, T < X → min (2*(r*q)*X) 2 ≤ τ*X) ∧ Up (τ/q*ε) A' := by
    refine ⟨2*(r*q),by positivity,fun X _ => min_le_left _ _,?_⟩
    rwa [show 2*(r*q)/q*ε = 2*(r*ε) by field_simp]
  unfold mn
  split
  · exact o
  · next hi =>
    rcases le_total A A' with k|k
    · rw [min_eq_left k]
      refine ⟨2/T,by positivity,fun X hX => (min_le_right _ _).trans ?_,?_⟩
      · rw [div_mul_eq_mul_div,le_div_iff₀ hT]; linarith
      · rw [show 2/T/q*ε = 1/q*(2/T*ε) by ring]; exact h hi
    · rwa [min_eq_right k]

section mono
variable (hB : 0 < B) (hC : B ≤ C) (hZ : 0 < Z)
include hB hC hZ
/-- The growing exponential: `e^(-.3848/B) T^k` increases in `B`. -/
lemma f_le (k : ℕ) (hk : k*C ≤ 0.3848) : exp (-(0.3848/B))*(1.4/(B*Z))^k ≤ exp (-(0.3848/C))*(1.4/(C*Z))^k := by
  have C0 : 0 < C := hB.trans_le hC
  have := pow_exp_anti (c := 0.3848*Z/1.4) (x0 := 1.4/(C*Z)) (x := 1.4/(B*Z)) k (by positivity)
    (by rw [show 0.3848*Z/1.4*(1.4/(C*Z)) = 0.3848/C by field_simp,le_div_iff₀ C0]; exact hk)
    (by gcongr)
  rw [show 0.3848*Z/1.4*(1.4/(C*Z)) = 0.3848/C by field_simp,show 0.3848*Z/1.4*(1.4/(B*Z)) = 0.3848/B by field_simp] at this
  linarith
/-- The tail: `e^(-aT)/B` increases in `B`. -/
lemma g_le (ha : 1 ≤ a*(1.4/(C*Z))) : exp (-(a*(1.4/(B*Z))))/B ≤ exp (-(a*(1.4/(C*Z))))/C := by
  have C0 : 0 < C := hB.trans_le hC
  have := pow_exp_anti (c := a) (x0 := 1.4/(C*Z)) (x := 1.4/(B*Z)) 1 (by positivity) (by simpa using ha) (by gcongr)
  have := mul_le_mul_of_nonneg_right this (show 0 ≤ Z/1.4 by positivity)
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
end mono

lemma all_ok (h : okU u c i = true) : 0 < N-mu (yU u i) (yU u i) ∧ 2*N*N ≤ (N-yU u i)*TL c (yU u i) ∧ N*N ≤ aL u i*TL c (yU u i) := by
  simp only [okU,Bool.and_eq_true,Nat.ble_eq] at h; exact ⟨h.1.1,h.1.2,h.2⟩

lemma T_up {y : ℝ} {y' : ℕ} (hc : 0 < c) (hy : 0 ≤ y) (h : Lo y y') : Up (1.4/((c:ℝ)/100000*(1+y))) (TU c y') := by
  have c0 : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have n := N0
  refine ⟨by positivity,le_trans ?_ (div_up _ _)⟩
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by push_cast; positivity)]
  unfold Lo at h
  push_cast
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1.4*N*(c:ℝ) by positivity)
  linarith
lemma T_lo {y : ℝ} {y' : ℕ} (hc : 0 < c) (h : Up y y') : Lo (1.4/((c:ℝ)/100000*(1+y))) (TL c y') := by
  have c0 : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have n := N0
  have := h.nn
  refine (div_lo _ _).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by push_cast; positivity) (by positivity)]
  push_cast
  have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 1.4*N*(c:ℝ) by positivity)
  linarith
lemma one_le_of {x y : ℝ} {a b k : ℕ} (hx : Lo x a) (hy : Lo y b) (h0 : 0 ≤ x) (h : k*N*N ≤ a*b) : (k:ℝ) ≤ x*y := by
  have h' : (k:ℝ)*N*N ≤ a*b := by exact_mod_cast h
  have n := N0
  have := mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity)
  refine le_of_mul_le_mul_right ?_ (mul_pos n n)
  linarith
end Band.Cert
