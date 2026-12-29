import Below.Tilt.Interfaces

/-! # The triple at one half, and the inequality for any test -/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual
noncomputable section
variable {n : ℕ} {ι : Type*}

/-- The pairs of disjoint sets. -/
def RR (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) := univ.filter fun q => Disjoint q.1 q.2
theorem s2 (F : Finset (Fin n) → Finset (Fin n) → ℝ) : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, F S T = ∑ q ∈ RR n, F q.1 q.2 := by
  rw [RR, sum_filter, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun S _ => sum_filter _ _

theorem s_empty (S : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (h : ∀ T, T ≠ ∅ → F T = 0) : ∑ T : Finset (Fin n) with Disjoint S T, F T = F ∅ :=
  sum_eq_single_of_mem ∅ (by simp) fun T _ hT => h T hT

theorem pp_half : pp (1 / 2) = 1 / 4 := by unfold pp; norm_num
theorem et_half : et (1 / 2) = 1 / 3 := by unfold et; rw [pp_half]; norm_num
theorem prm_half : Prm (1 / 2) := prm le_rfl (by norm_num)

theorem tri_f (α : Fin n → ℝ) : ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * coeff (sgn α) S ^ 2 = 2 / 3 + dl α := by
  rw [dl, stab, add_sub_cancel, eq_div_iff (by norm_num), sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rcases Nat.even_or_odd S.card with h | h
  · rw [sgn_even α h]; ring
  · rw [pow_card (1 / 2) h.pos]; ring

theorem tri_fg {α : Fin n → ℝ} (ha : Strict α) : ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * coeff (sgn α) S * cq (1 / 4) (vis α) S ∅ = 2 / 3 - dl α / 2 := by
  have hs : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have h := peres (1 / 4) ha
  have h2 : (EQ (1 / 4) fun I x => sgn α x * vis α I x) = ∑ A, coeff (sgn α) A * ((1 / 2) ^ A.card * cq (1 / 4) (vis α) A ∅) := by
    simp only [EQ, parseval, EI_sum, EI_mul_left]
    refine sum_congr rfl fun A _ => ?_
    have e : cq (1 / 4) (vis α) A ∅ = EQ (1 / 4) fun I x => vis α I x * YS (1 / 4) A I x := EQ_congr fun I x => by rw [ZS, prod_empty, mul_one]
    rw [e, EQ_YS (vis_dep α) A, qc, hs]; field_simp
  change 1 - stab (1 - 2 * (1 / 4)) (sgn α) = 2 * EQ (1 / 4) fun I x => sgn α x * vis α I x at h
  rw [h2, show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num, mul_sum] at h
  have e : ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * coeff (sgn α) S * cq (1 / 4) (vis α) S ∅ = 1 - stab (1 / 2) (sgn α) := by
    rw [h]; refine sum_congr rfl fun S _ => ?_
    rcases Nat.even_or_odd S.card with h | h
    · rw [sgn_even α h]; ring
    · rw [pow_card (1 / 2) h.pos]; ring
  rw [e, dl]; ring

theorem tri_g (α : Fin n → ℝ) : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, (1 / 2) ^ (S.card - 1) * (1 / 3) ^ T.card * cq (1 / 4) (vis α) S T ^ 2 ≤ 2 / 3 := by
  have h := one_gram prm_half (by norm_num) (by norm_num) α
  have hJ : Jz (1 / 2) = 2 / 3 := by rw [Jz, G_half]; norm_num
  rw [hJ] at h
  refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) h
  rw [Band.Dual.sum_split, gc, pp_half, et_half]; simp

theorem triple : Triple := fun n α ha => by
  refine ⟨tri_f α, tri_fg ha, tri_g α, ?_⟩
  have h1 := tri_f α; have h2 := tri_fg ha; have h3 := tri_g α
  have e1 : ∀ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, (1 / 2 : ℝ) ^ (S.card - 1) * (1 / 3) ^ T.card *
      ((if T = ∅ then coeff (sgn α) S else 0) - cq (1 / 4) (vis α) S T) ^ 2 =
      ((1 / 2) ^ (S.card - 1) * coeff (sgn α) S ^ 2 - 2 * ((1 / 2) ^ (S.card - 1) * coeff (sgn α) S * cq (1 / 4) (vis α) S ∅)) +
        ∑ T : Finset (Fin n) with Disjoint S T, (1 / 2) ^ (S.card - 1) * (1 / 3) ^ T.card * cq (1 / 4) (vis α) S T ^ 2 := fun S => by
    have h := s_empty S (fun T => if T = ∅ then (1 / 2 : ℝ) ^ (S.card - 1) * coeff (sgn α) S ^ 2 - 2 * ((1 / 2) ^ (S.card - 1) * coeff (sgn α) S * cq (1 / 4) (vis α) S ∅) else 0)
      fun T hT => by simp [hT]
    simp only [ite_true] at h
    rw [← h, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : T = ∅
    · subst hT; simp; ring
    · simp [hT]
  simp only [e1]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]; linarith

/-- Projection, then Cauchy. -/
theorem gate_abs (R : Finset ι) {w A g τ : ι → ℝ} (hw : ∀ i ∈ R, 0 < w i) {d N p q : ℝ} (hN : 0 < N) (h1 : ∑ i ∈ R, w i * A i ^ 2 = N)
    (h2 : ∑ i ∈ R, w i * A i * g i = N - 3 * d / 2) (h3 : ∑ i ∈ R, w i * (A i - g i) ^ 2 ≤ 2 * d) (h4 : ∑ i ∈ R, τ i * A i = p) (h5 : ∑ i ∈ R, τ i * g i = q) :
    0 ≤ ∑ i ∈ R, τ i ^ 2 / w i - p ^ 2 / N ∧ (p * (1 - 3 * d / (2 * N)) - q) ^ 2 ≤ (∑ i ∈ R, τ i ^ 2 / w i - p ^ 2 / N) * (2 * d) := by
  have e1 : ∑ i ∈ R, (τ i - p / N * (w i * A i)) ^ 2 / w i = ∑ i ∈ R, τ i ^ 2 / w i - p ^ 2 / N := by
    have : ∀ i ∈ R, (τ i - p / N * (w i * A i)) ^ 2 / w i = τ i ^ 2 / w i - 2 * (p / N) * (τ i * A i) + (p / N) ^ 2 * (w i * A i ^ 2) := fun i hi => by
      have := (hw i hi).ne'; field_simp; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h4]; field_simp; ring
  have h6 := sum_nonneg fun i hi => div_nonneg (sq_nonneg (τ i - p / N * (w i * A i))) (hw i hi).le
  rw [e1] at h6
  refine ⟨h6, ?_⟩
  have h7 := sum_mul_sq_le_sq_mul_sq R (fun i => (τ i - p / N * (w i * A i)) / √(w i)) fun i => √(w i) * (A i - g i)
  have e2 : ∑ i ∈ R, (τ i - p / N * (w i * A i)) / √(w i) * (√(w i) * (A i - g i)) = p * (1 - 3 * d / (2 * N)) - q := by
    have : ∀ i ∈ R, (τ i - p / N * (w i * A i)) / √(w i) * (√(w i) * (A i - g i)) =
        τ i * A i - τ i * g i - (p / N * (w i * A i ^ 2) - p / N * (w i * A i * g i)) := fun i hi => by
      have := (sqrt_pos.2 (hw i hi)).ne'; field_simp
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2, h4, h5]; field_simp; ring
  have e3 : ∑ i ∈ R, ((τ i - p / N * (w i * A i)) / √(w i)) ^ 2 = ∑ i ∈ R, (τ i - p / N * (w i * A i)) ^ 2 / w i := sum_congr rfl fun i hi => by
    rw [div_pow, sq_sqrt (hw i hi).le]
  have e4 : ∑ i ∈ R, (√(w i) * (A i - g i)) ^ 2 = ∑ i ∈ R, w i * (A i - g i) ^ 2 := sum_congr rfl fun i hi => by rw [mul_pow, sq_sqrt (hw i hi).le]
  rw [e2, e3, e4, e1] at h7
  exact h7.trans (mul_le_mul_of_nonneg_left h3 h6)

theorem N_le (α : Fin n → ℝ) : 2 / 3 + dl α ≤ 1 := by
  rw [← tri_f]
  have h := Ex_sq_eq (sgn α)
  have h1 : (Ex fun x => sgn α x ^ 2) ≤ 1 := (Ex_mono fun x => (sq_le_one_iff_abs_le_one _).2 (abs_sgn α x)).trans_eq (Ex_const 1)
  rw [h] at h1
  exact (sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans h1

theorem dl_nonneg {α : Fin n → ℝ} (ha : Strict α) : 0 ≤ dl α := by
  have h := (triple n α ha).2.2.2
  have h1 : 0 ≤ 2 * dl α := le_trans (sum_nonneg fun S _ => sum_nonneg fun T _ => by positivity) h
  linarith

theorem gate : Gate := fun n α F s P Q U D ha hF hP hp hq hU hD => by
  obtain ⟨h1, h2, h3, h4⟩ := triple n α ha
  have d0 := dl_nonneg ha
  have hN := N_le α
  have hp4 := parsevalQ (p := 1 / 4) (by norm_num) (by norm_num) hF (vis_vis α)
  rw [s2] at h4 hp4
  have k1 : ∑ q ∈ RR n, (1 / 2 : ℝ) ^ (q.1.card - 1) * (1 / 3) ^ q.2.card * (if q.2 = ∅ then coeff (sgn α) q.1 else 0) ^ 2 = 2 / 3 + dl α := by
    rw [← h1, ← s2 fun S T => (1 / 2 : ℝ) ^ (S.card - 1) * (1 / 3) ^ T.card * (if T = ∅ then coeff (sgn α) S else 0) ^ 2]
    exact sum_congr rfl fun S _ => by rw [s_empty]; · simp
                                      · intro T hT; simp [hT]
  have k2 : ∑ q ∈ RR n, (1 / 2 : ℝ) ^ (q.1.card - 1) * (1 / 3) ^ q.2.card * (if q.2 = ∅ then coeff (sgn α) q.1 else 0) * cq (1 / 4) (vis α) q.1 q.2 = 2 / 3 + dl α - 3 * dl α / 2 := by
    rw [← s2 fun S T => (1 / 2 : ℝ) ^ (S.card - 1) * (1 / 3) ^ T.card * (if T = ∅ then coeff (sgn α) S else 0) * cq (1 / 4) (vis α) S T, show 2 / 3 + dl α - 3 * dl α / 2 = 2 / 3 - dl α / 2 by ring, ← h2]
    exact sum_congr rfl fun S _ => by rw [s_empty]; · simp
                                      · intro T hT; simp [hT]
  have k4 : ∑ q ∈ RR n, cq (1 / 4) F q.1 q.2 * (if q.2 = ∅ then coeff (sgn α) q.1 else 0) = pairf α F := by
    rw [← s2 fun S T => cq (1 / 4) F S T * (if T = ∅ then coeff (sgn α) S else 0), pairf]
    exact sum_congr rfl fun S _ => by rw [s_empty]; · simp [mul_comm]
                                      · intro T hT; simp [hT]
  have k6 : ∑ q ∈ RR n, cq (1 / 4) F q.1 q.2 ^ 2 / ((1 / 2 : ℝ) ^ (q.1.card - 1) * (1 / 3) ^ q.2.card) = dual F := by
    rw [dual, s2]; refine sum_congr rfl fun q _ => ?_
    have e : (1 / 2 : ℝ) ^ (q.1.card - 1) * (1 / 3) ^ q.2.card = (2 ^ (q.1.card - 1) * 3 ^ q.2.card)⁻¹ := by rw [mul_inv, ← inv_pow, ← inv_pow]; norm_num
    rw [e, div_inv_eq_mul, mul_comm]
  have N0 : 0 < 2 / 3 + dl α := by linarith
  have DN : 0 < 2 / 3 + D := by linarith
  obtain ⟨m1, m2⟩ := gate_abs (RR n) (fun q _ => by positivity) N0 k1 k2 h4 k4 hp4.symm
  rw [k6] at m1 m2
  have g1 := le_sqrt_of_sq_le m2
  have hEQ : (EQ (1 / 4) fun I x => F I x * vis α I x) ≤ Q := (EQ_congr fun I x => mul_comm _ _).trans_le hq
  have f0 : 0 ≤ 1 - 3 * dl α / (2 * (2 / 3 + dl α)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have f1 : 1 - 3 * D / (2 * (2 / 3 + D)) ≤ 1 - 3 * dl α / (2 * (2 / 3 + dl α)) := by
    refine sub_le_sub_left ?_ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have f2 := (mul_le_mul_of_nonneg_left f1 hP).trans (mul_le_mul_of_nonneg_right hp f0)
  have f3 : P ^ 2 / (2 / 3 + D) ≤ pairf α F ^ 2 / (2 / 3 + dl α) := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hP hp 2) N0 (by linarith)
  have f4 : (dual F - pairf α F ^ 2 / (2 / 3 + dl α)) * (2 * dl α) ≤ 2 * D * (U - P ^ 2 / (2 / 3 + D)) := by
    rw [mul_comm (2 * D)]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have := g1.trans (sqrt_le_sqrt f4)
  exact ⟨by linarith, by linarith⟩
end
end Every.Tilt
