import Mathlib

/-! # The secant in the exponent

For two geometric sequences `X > 1 > Y > 0` and `α, γ ≥ 0` with `α X ^ i + γ Y ^ i = 1` at `i = 2` and `i = N`, the sum is at most 1 between and at least 1 outside.
No convexity of functions of a real exponent is used. -/
namespace Every.Band.Copy
open Finset

/-- The coefficients: `τ = t²`, `θ = q²`, `ρ = r²`. -/
theorem secant_coef {ρ τ θ : ℝ} (h0 : 0 < ρ) (h1 : ρ < τ) (h2 : τ < θ) (h3 : θ ≤ 1) {N : ℕ} (hN : 3 ≤ N) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ A ≤ (τ / θ) ^ N ∧ τ ^ 2 = A * θ ^ 2 + C * ρ ^ 2 ∧
      τ ^ 0 - A * θ ^ 0 - C * ρ ^ 0 ≤ τ ^ 1 - A * θ ^ 1 - C * ρ ^ 1 ∧ τ ^ 1 - A * θ ^ 1 - C * ρ ^ 1 ≤ 0 ∧
      (∀ i, 2 ≤ i → i ≤ N → 0 ≤ τ ^ i - A * θ ^ i - C * ρ ^ i ∧ τ ^ i - A * θ ^ i - C * ρ ^ i ≤ τ ^ i - (τ / θ) ^ N * θ ^ i) ∧
      (∀ i, N ≤ i → τ ^ i - A * θ ^ i - C * ρ ^ i ≤ 0 ∧ -(τ ^ i - A * θ ^ i - C * ρ ^ i) ≤ (τ / θ) ^ N * θ ^ i - τ ^ i) := by
  have t0 : 0 < τ := h0.trans h1
  have q0 : 0 < θ := t0.trans h2
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have d0 : 0 < θ ^ (k + 1) - ρ ^ (k + 1) := sub_pos.2 (pow_lt_pow_left₀ (h1.trans h2) h0.le (by omega))
  have d1 : 0 < τ ^ (k + 1) - ρ ^ (k + 1) := sub_pos.2 (pow_lt_pow_left₀ h1 h0.le (by omega))
  have d2 : 0 < θ ^ (k + 1) - τ ^ (k + 1) := sub_pos.2 (pow_lt_pow_left₀ h2 t0.le (by omega))
  set a := (τ ^ (k + 1) - ρ ^ (k + 1)) / (θ ^ (k + 1) - ρ ^ (k + 1)) with ha
  set c := (θ ^ (k + 1) - τ ^ (k + 1)) / (θ ^ (k + 1) - ρ ^ (k + 1)) with hc
  have a0 : 0 < a := div_pos d1 d0
  have c0 : 0 < c := div_pos d2 d0
  have ac : a + c = 1 := by rw [ha, hc, ← add_div, div_eq_one_iff_eq d0.ne']; ring
  have acN : a * θ ^ (k + 1) + c * ρ ^ (k + 1) = τ ^ (k + 1) := by
    rw [ha, hc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d0.ne']; ring
  -- the power mean
  have pm : a * θ + c * ρ ≤ τ := by
    have h := (convexOn_pow (𝕜 := ℝ) (k + 1)).2 (Set.mem_Ici.2 q0.le) (Set.mem_Ici.2 h0.le) a0.le c0.le ac
    simp only [smul_eq_mul] at h
    rw [acN] at h
    exact le_of_pow_le_pow_left₀ (by omega) t0.le h
  set A := τ ^ 2 * a / θ ^ 2 with hA
  set C := τ ^ 2 * c / ρ ^ 2 with hC
  have eA : A * θ ^ 2 = τ ^ 2 * a := by rw [hA]; field_simp
  have eC : C * ρ ^ 2 = τ ^ 2 * c := by rw [hC]; field_simp
  have A0 : 0 < A := by positivity
  have C0 : 0 < C := by positivity
  -- the two contacts
  have k2 : τ ^ 2 = A * θ ^ 2 + C * ρ ^ 2 := by rw [eA, eC, ← mul_add, ac, mul_one]
  have kN : τ ^ (k + 3) = A * θ ^ (k + 3) + C * ρ ^ (k + 3) := by
    calc τ ^ (k + 3) = τ ^ 2 * τ ^ (k + 1) := by ring
      _ = (A * θ ^ 2) * θ ^ (k + 1) + (C * ρ ^ 2) * ρ ^ (k + 1) := by rw [← acN, eA, eC]; ring
      _ = _ := by ring
  have AN : A ≤ (τ / θ) ^ (k + 3) := by
    rw [div_pow, le_div_iff₀ (by positivity)]; have : 0 ≤ C * ρ ^ (k + 3) := by positivity
    linarith
  -- between the contacts, by the weighted mean of the powers
  have low : ∀ j, j ≤ k + 1 → a * θ ^ j + c * ρ ^ j ≤ τ ^ j := fun j hj => by
    -- `x ^ (k+1)` is convex in `x ^ j`; elementary: `(a θ^j + c ρ^j)` is increasing towards the power mean
    rcases Nat.eq_zero_or_pos j with h | hj0
    · subst h; simp [ac]
    set p : ℝ := ((k + 1 : ℕ) : ℝ) / j with hp
    have hp1 : 1 ≤ p := by rw [hp, one_le_div (by positivity)]; exact_mod_cast hj
    have h := (convexOn_rpow hp1).2 (Set.mem_Ici.2 (pow_pos q0 j).le) (Set.mem_Ici.2 (pow_pos h0 j).le) a0.le c0.le ac
    simp only [smul_eq_mul] at h
    have e : ∀ x : ℝ, 0 < x → (x ^ j) ^ p = x ^ (k + 1) := fun x hx => by
      rw [← Real.rpow_natCast x j, ← Real.rpow_mul hx.le, hp, mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
    rw [e θ q0, e ρ h0, acN, ← e τ t0] at h
    exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by linarith)).1 h
  have up : ∀ j, k + 1 ≤ j → τ ^ j ≤ a * θ ^ j + c * ρ ^ j := fun j hj => by
    set p : ℝ := (j : ℝ) / ((k + 1 : ℕ) : ℝ) with hp
    have hp1 : 1 ≤ p := by rw [hp, one_le_div (by positivity)]; exact_mod_cast hj
    have h := (convexOn_rpow hp1).2 (Set.mem_Ici.2 (pow_pos q0 (k + 1)).le) (Set.mem_Ici.2 (pow_pos h0 (k + 1)).le) a0.le c0.le ac
    simp only [smul_eq_mul] at h
    have e : ∀ x : ℝ, 0 < x → (x ^ (k + 1)) ^ p = x ^ j := fun x hx => by
      rw [← Real.rpow_natCast x (k + 1), ← Real.rpow_mul hx.le, hp, mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
    rwa [e θ q0, e ρ h0, acN, e τ t0] at h
  have split : ∀ j, τ ^ (j + 2) - A * θ ^ (j + 2) - C * ρ ^ (j + 2) = τ ^ 2 * (τ ^ j - (a * θ ^ j + c * ρ ^ j)) := fun j => by
    have h5 : A * θ ^ (j + 2) = A * θ ^ 2 * θ ^ j := by ring
    have h6 : C * ρ ^ (j + 2) = C * ρ ^ 2 * ρ ^ j := by ring
    rw [h5, h6, eA, eC]; ring
  -- the degrees below two
  have l1 : A * θ + C * ρ ≥ τ := by
    -- `a / θ + c / ρ ≥ 1 / (a θ + c ρ) ≥ 1 / τ`
    have h : 1 ≤ (a * θ + c * ρ) * (a / θ + c / ρ) := by
      have e : (a * θ + c * ρ) * (a / θ + c / ρ) = (a + c) ^ 2 + a * c * (θ - ρ) ^ 2 / (θ * ρ) := by field_simp; ring
      have : 0 ≤ a * c * (θ - ρ) ^ 2 / (θ * ρ) := by positivity
      rw [e, ac]; linarith
    have h' : 1 ≤ τ * (a / θ + c / ρ) := h.trans (mul_le_mul_of_nonneg_right pm (by positivity))
    have e : A * θ + C * ρ = τ * (τ * (a / θ + c / ρ)) := by rw [hA, hC]; field_simp
    rw [e]; nlinarith
  have l0 : A * (1 - θ) + C * (1 - ρ) ≥ 1 - τ := by
    -- `h x = x⁻² - x⁻¹` lies above its tangent at `τ`
    have tan : ∀ x, 0 < x → (1 - τ) + (-(2 - τ) / τ) * (x - τ) ≤ τ ^ 2 * ((1 - x) / x ^ 2) := fun x hx => by
      have e : τ ^ 2 * ((1 - x) / x ^ 2) - ((1 - τ) + (-(2 - τ) / τ) * (x - τ)) = (x - τ) ^ 2 * (τ + (2 - τ) * x) / (τ * x ^ 2) := by field_simp; ring
      have : 0 ≤ (x - τ) ^ 2 * (τ + (2 - τ) * x) / (τ * x ^ 2) := by
        have h8 : 0 < 2 - τ := by linarith
        positivity
      linarith
    have g1 := mul_le_mul_of_nonneg_left (tan θ q0) a0.le
    have g2 := mul_le_mul_of_nonneg_left (tan ρ h0) c0.le
    have e : A * (1 - θ) + C * (1 - ρ) = a * (τ ^ 2 * ((1 - θ) / θ ^ 2)) + c * (τ ^ 2 * ((1 - ρ) / ρ ^ 2)) := by rw [hA, hC]; ring
    have h9 : 0 ≤ (2 - τ) / τ * (τ - (a * θ + c * ρ)) := mul_nonneg (div_nonneg (by linarith) t0.le) (by linarith)
    have e' : a * ((1 - τ) + (-(2 - τ) / τ) * (θ - τ)) + c * ((1 - τ) + (-(2 - τ) / τ) * (ρ - τ)) = (a + c) * (1 - τ) + (2 - τ) / τ * ((a + c) * τ - (a * θ + c * ρ)) := by ring
    rw [ac, one_mul, one_mul] at e'
    rw [e]; linarith
  -- the sizes
  have qN : (τ / θ) ^ (k + 3) * θ ^ (k + 3) = τ ^ (k + 3) := by rw [div_pow]; field_simp
  have rest : ∀ i, C * ρ ^ i ≥ 0 := fun i => by positivity
  refine ⟨A, C, A0.le, C0.le, AN, k2, ?_, ?_, fun i h4 h5 => ?_, fun i h4 => ?_⟩
  · simp only [pow_zero, pow_one]; linarith
  · simp only [pow_one]; linarith
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    refine ⟨by rw [split]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (low j (by omega))), ?_⟩
    -- `(τ/θ)^N θ^i ≤ A θ^i + C ρ^i`
    obtain ⟨e, he⟩ : ∃ e, k + 3 = j + 2 + e := ⟨k + 3 - (j + 2), by omega⟩
    have h6 : (τ / θ) ^ (k + 3) * θ ^ (j + 2) * θ ^ e = A * θ ^ (j + 2) * θ ^ e + C * ρ ^ (j + 2) * ρ ^ e := by
      have := qN.trans kN
      rw [he] at this ⊢; simp only [pow_add] at this ⊢; linarith
    have h7 : C * ρ ^ (j + 2) * ρ ^ e ≤ C * ρ ^ (j + 2) * θ ^ e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le (h1.trans h2).le e) (rest _)
    have h8 : (τ / θ) ^ (k + 3) * θ ^ (j + 2) ≤ A * θ ^ (j + 2) + C * ρ ^ (j + 2) := le_of_mul_le_mul_right (by linarith) (pow_pos q0 e)
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    refine ⟨by rw [split]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 (up j (by omega))), ?_⟩
    obtain ⟨e, he⟩ : ∃ e, j + 2 = k + 3 + e := ⟨j + 2 - (k + 3), by omega⟩
    have h6 : (τ / θ) ^ (k + 3) * θ ^ (j + 2) = A * θ ^ (j + 2) + C * ρ ^ (k + 3) * θ ^ e := by
      rw [he, pow_add θ (k + 3) e, ← mul_assoc, qN, kN]; ring
    have h7 : C * ρ ^ (k + 3) * ρ ^ e ≤ C * ρ ^ (k + 3) * θ ^ e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le (h1.trans h2).le e) (rest _)
    have h8 : C * ρ ^ (j + 2) = C * ρ ^ (k + 3) * ρ ^ e := by rw [he]; ring
    linarith

/-- The interpolation for sequences: `W i ≥ 0` the weights at the odd degrees `2 i + 1`, `G i` the Gaussian ones, `Dq ≥ 0` any upper bound of the difference at `θ`. -/
theorem secant_seq {ρ τ θ : ℝ} (h0 : 0 < ρ) (h1 : ρ < τ) (h2 : τ < θ) (h3 : θ ≤ 1) {N : ℕ} (hN : 3 ≤ N) {W G : ℕ → ℝ} (W0 : ∀ i, 0 ≤ W i) (G0 : ∀ i, 0 ≤ G i)
    (sW : Summable fun i => W i * θ ^ i) (sG : Summable fun i => G i * θ ^ i) (L : G 0 ≤ W 0) (C : G 0 + G 1 ≤ W 0 + W 1) {Dq : ℝ} (hq0 : 0 ≤ Dq)
    (hq : ∑' i, W i * θ ^ i - ∑' i, G i * θ ^ i ≤ Dq) (hr : ∑' i, W i * ρ ^ i ≤ ∑' i, G i * ρ ^ i) :
    ∑' i, W i * τ ^ i - ∑' i, G i * τ ^ i ≤ (τ / θ) ^ N * Dq + (∑' i, ((τ / θ) ^ N * θ ^ (N + i) - τ ^ (N + i)) * G (N + i)) +
      ∑ i ∈ Ico 3 N, (τ ^ i - (τ / θ) ^ N * θ ^ i) * max (W i - G i) 0 := by
  have t0 : 0 < τ := h0.trans h1
  have q0 : 0 < θ := t0.trans h2
  obtain ⟨A, K, A0, K0, AN, k2, m0, m1, mid, top⟩ := secant_coef h0 h1 h2 h3 hN
  have sm : ∀ {X : ℕ → ℝ}, (∀ i, 0 ≤ X i) → (Summable fun i => X i * θ ^ i) → ∀ x, 0 < x → x < θ → Summable fun i => X i * x ^ i := fun X0 sX x hx hx' =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (X0 i) (pow_pos hx i).le) (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx'.le i) (X0 i)) sX
  have wt := sm W0 sW τ t0 h2
  have gt := sm G0 sG τ t0 h2
  have wr := sm W0 sW ρ h0 (h1.trans h2)
  have gr := sm G0 sG ρ h0 (h1.trans h2)
  set F : ℕ → ℝ := fun i => (τ ^ i - A * θ ^ i - K * ρ ^ i) * (W i - G i) with hF
  have eF : HasSum F ((∑' i, W i * τ ^ i - ∑' i, G i * τ ^ i) - A * (∑' i, W i * θ ^ i - ∑' i, G i * θ ^ i) - K * (∑' i, W i * ρ ^ i - ∑' i, G i * ρ ^ i)) := by
    refine (((wt.hasSum.sub gt.hasSum).sub ((sW.hasSum.sub sG.hasSum).mul_left A)).sub ((wr.hasSum.sub gr.hasSum).mul_left K)).congr_fun fun i => ?_
    simp only [hF]; ring
  have sT : Summable fun i => ((τ / θ) ^ N * θ ^ (N + i) - τ ^ (N + i)) * G (N + i) := by
    have h := ((summable_nat_add_iff N).2 sG).mul_left ((τ / θ) ^ N) |>.sub ((summable_nat_add_iff N).2 gt)
    refine h.congr fun i => ?_
    rw [add_comm i N]; ring
  have tail : ∑' i, F (N + i) ≤ ∑' i, ((τ / θ) ^ N * θ ^ (N + i) - τ ^ (N + i)) * G (N + i) := by
    have sF : Summable fun i => F (N + i) := by simpa only [add_comm] using (summable_nat_add_iff N).2 eF.summable
    refine sF.tsum_le_tsum (fun i => ?_) sT
    obtain ⟨u1, u2⟩ := top (N + i) (by omega)
    have a1 := mul_nonneg_of_nonpos_of_nonpos u1 (neg_nonpos.2 (W0 (N + i)))
    have a2 := mul_le_mul_of_nonneg_right u2 (G0 (N + i))
    simp only [hF]; linarith
  have head : ∑ i ∈ range N, F i ≤ ∑ i ∈ Ico 3 N, (τ ^ i - (τ / θ) ^ N * θ ^ i) * max (W i - G i) 0 := by
    rw [range_eq_Ico, ← sum_Ico_consecutive F (Nat.zero_le 3) hN]
    have b1 : ∑ i ∈ Ico 0 3, F i ≤ 0 := by
      rw [← range_eq_Ico, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
      have c1 := mul_nonneg_of_nonpos_of_nonpos m1 (show -(W 0 + W 1 - (G 0 + G 1)) ≤ 0 by linarith)
      have c2 := mul_nonneg (sub_nonneg.2 m0) (sub_nonneg.2 L)
      have c3 : F 2 = 0 := by simp only [hF]; rw [k2]; ring
      rw [c3]; simp only [hF]; linarith
    have b2 : ∑ i ∈ Ico 3 N, F i ≤ ∑ i ∈ Ico 3 N, (τ ^ i - (τ / θ) ^ N * θ ^ i) * max (W i - G i) 0 := sum_le_sum fun i hi => by
      obtain ⟨g1, g2⟩ := mem_Ico.1 hi
      obtain ⟨u1, u2⟩ := mid i (by omega) g2.le
      exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) u1).trans (mul_le_mul_of_nonneg_right u2 (le_max_right _ _))
    linarith
  have e := eF.summable.sum_add_tsum_nat_add N
  rw [eF.tsum_eq] at e
  simp only [add_comm _ N] at e
  have z1 : A * (∑' i, W i * θ ^ i - ∑' i, G i * θ ^ i) ≤ (τ / θ) ^ N * Dq := (mul_le_mul_of_nonneg_left hq A0).trans (mul_le_mul_of_nonneg_right AN hq0)
  have z2 : K * (∑' i, W i * ρ ^ i - ∑' i, G i * ρ ^ i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos K0 (by linarith)
  linarith

end Every.Band.Copy
