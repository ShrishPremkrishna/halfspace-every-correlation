import Band.Seven.Rest
import Band.Dual.Norms.Local

/-! # One coordinate: `1 - p (1 - cos z)` from below, `1 + p (cosh z - 1)` from above, `1/4 ≤ p ≤ 3/8` -/
namespace Every.Tilt
open Real Finset Every.Band
noncomputable section

theorem cus0 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 16) : 0 ≤ 18 - 6 * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800) - 18 * (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880) := by
  have k : ∀ i j : ℕ, 0 ≤ s ^ i * (16 - s) ^ j := fun i j => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have e : 18 - 6 * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800) - 18 * (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880) = s ^ 2 * ((1 / 40960) * (s ^ 0 * (16 - s) ^ 3) + (47 / 860160) * (s ^ 1 * (16 - s) ^ 2) + (109 / 2580480) * (s ^ 2 * (16 - s) ^ 1) + (401 / 38707200) * (s ^ 3 * (16 - s) ^ 0)) := by ring
  rw [e]; refine mul_nonneg (pow_nonneg h0 _) ?_; repeat' apply add_nonneg
  all_goals exact mul_nonneg (by norm_num) (k _ _)

theorem cus1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 16) : 0 ≤ 18 - 6 * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800) - 18 * (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880) + 1 / 8 * (3 * s - (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800) * (s + 6) - 1 / 8 * s * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800)) := by
  have k : ∀ i j : ℕ, 0 ≤ s ^ i * (16 - s) ^ j := fun i j => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have e : 18 - 6 * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800) - 18 * (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880) + 1 / 8 * (3 * s - (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800) * (s + 6) - 1 / 8 * s * (s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800)) = s ^ 2 * ((39 / 41943040) * (s ^ 0 * (16 - s) ^ 4) + (137 / 36700160) * (s ^ 1 * (16 - s) ^ 3) + (1405 / 264241152) * (s ^ 2 * (16 - s) ^ 2) + (2689 / 825753600) * (s ^ 3 * (16 - s) ^ 1) + (1033 / 1468006400) * (s ^ 4 * (16 - s) ^ 0)) := by ring
  rw [e]; refine mul_nonneg (pow_nonneg h0 _) ?_; repeat' apply add_nonneg
  all_goals exact mul_nonneg (by norm_num) (k _ _)

/-- The inequality of Cusa and Huygens for `q = 0`. -/
theorem cusa {q z : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 8) (hz : 0 < z) : sin z ≤ (z + q * z ^ 3 / 6) * (1 - (1 + q) / 3 * (1 - cos z)) := by
  have c0 : 0 ≤ 1 - cos z := by linarith [cos_le_one z]
  have c2 : 1 - cos z ≤ 2 := by linarith [neg_one_le_cos z]
  rcases le_total z 4 with h | h
  · set s := z ^ 2 with hs
    have s0 : 0 ≤ s := sq_nonneg z
    have s1 : s ≤ 16 := by nlinarith
    have hC : 1 - cos z ≤ s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800 := by
      have h := RC_nonneg 5 z
      simp only [RC, Every.Erasure.Wide.Cp, sum_range_succ, range_zero, sum_empty] at h
      norm_num [Nat.factorial] at h
      rw [hs]; linarith [show (z ^ 2) ^ 2 = z ^ 4 by ring, show (z ^ 2) ^ 3 = z ^ 6 by ring, show (z ^ 2) ^ 4 = z ^ 8 by ring, show (z ^ 2) ^ 5 = z ^ 10 by ring]
    have hS : sin z ≤ z * (1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880) := by
      have h := mul_le_mul_of_nonneg_left (Every.Band.Dual.sinc_up8 z) hz.le
      rwa [sinc_of_ne_zero hz.ne', mul_div_cancel₀ _ hz.ne'] at h
    have k0 := cus0 s0 s1
    have k1 := cus1 s0 s1
    generalize s / 2 - s ^ 2 / 24 + s ^ 3 / 720 - s ^ 4 / 40320 + s ^ 5 / 3628800 = C at *
    generalize 1 - s / 6 + s ^ 2 / 120 - s ^ 3 / 5040 + s ^ 4 / 362880 = S at *
    have C0 := c0.trans hC
    have k2 : 0 ≤ 18 - 6 * C - 18 * S + q * (3 * s - C * (s + 6) - q * s * C) := by
      have a := mul_nonneg (show 0 ≤ 1 - 8 * q by linarith) k0
      have b := mul_nonneg (show 0 ≤ 8 * q by linarith) k1
      have d : 0 ≤ q * (1 / 8 - q) * (s * C) := mul_nonneg (mul_nonneg h0 (by linarith)) (mul_nonneg s0 C0)
      nlinarith only [a, b, d]
    have k3 : (6 + q * (s + 6) + q ^ 2 * s) * (1 - cos z) ≤ (6 + q * (s + 6) + q ^ 2 * s) * C := mul_le_mul_of_nonneg_left hC (by positivity)
    have k4 := mul_nonneg hz.le (show 0 ≤ 18 - 6 * (1 - cos z) - 18 * S + q * (3 * s - (1 - cos z) * (s + 6) - q * s * (1 - cos z)) by nlinarith only [k2, k3])
    have e : 18 * ((z + q * z ^ 3 / 6) * (1 - (1 + q) / 3 * (1 - cos z))) = z * (18 - 6 * (1 - cos z) - 18 * S + q * (3 * s - (1 - cos z) * (s + 6) - q * s * (1 - cos z))) + 18 * (z * S) := by
      rw [hs]; ring
    linarith
  · have a : 1 / 4 ≤ 1 - (1 + q) / 3 * (1 - cos z) := by nlinarith
    have b : 4 ≤ z + q * z ^ 3 / 6 := by
      have : 0 ≤ q * z ^ 3 / 6 := by positivity
      linarith
    nlinarith [sin_le_one z, mul_le_mul b a (by norm_num) (by linarith)]

theorem den {p z : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 3 / 8) : 0 < 1 - p * (1 - cos z) := by
  nlinarith [neg_one_le_cos z, cos_le_one z]

/-- The characteristic function of one coordinate. -/
theorem cos_one {p : ℝ} (h0 : 1 / 4 ≤ p) (h1 : p ≤ 3 / 8) (z : ℝ) :
    exp (-(p * (z ^ 2 / 2 + max 0 (3 * p - 1) * z ^ 4 / 24))) ≤ 1 - p * (1 - cos z) := by
  wlog hz : 0 ≤ z generalizing z
  · have := this (-z) (by linarith); rwa [neg_sq, cos_neg, show (-z) ^ 4 = z ^ 4 by ring] at this
  have p0 : 0 < p := by linarith
  set q := max 0 (3 * p - 1) with hq
  have q0 : 0 ≤ q := le_max_left _ _
  have q1 : q ≤ 1 / 8 := max_le (by norm_num) (by linarith)
  have q2 : p ≤ (1 + q) / 3 := by linarith [le_max_right 0 (3 * p - 1)]
  let F : ℝ → ℝ := fun t => p * (t ^ 2 / 2 + q * t ^ 4 / 24) + log (1 - p * (1 - cos t))
  have hd : ∀ t, HasDerivAt F (p * (t + q * t ^ 3 / 6) + -(p * sin t) / (1 - p * (1 - cos t))) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => t ^ 2 / 2 + q * t ^ 4 / 24) (t + q * t ^ 3 / 6) t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).add (((hasDerivAt_pow 4 t).const_mul q).div_const 24)).congr_deriv ?_
      norm_num; ring
    have b : HasDerivAt (fun t : ℝ => 1 - p * (1 - cos t)) (-(p * sin t)) t := by
      refine ((((hasDerivAt_cos t).const_sub 1).const_mul p).const_sub 1).congr_deriv ?_
      ring
    exact (a.const_mul p).add (b.log (den p0.le h1).ne')
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Ici] at ht
      have t0 : 0 < t := ht
      have dn := den (z := t) p0.le h1
      rw [(hd t).deriv, neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ dn]
      have k := cusa q0 q1 t0
      have k2 : 1 - (1 + q) / 3 * (1 - cos t) ≤ 1 - p * (1 - cos t) := sub_le_sub_left (mul_le_mul_of_nonneg_right q2 (by linarith [cos_le_one t])) _
      have k3 := k.trans (mul_le_mul_of_nonneg_left k2 (by positivity))
      calc _ ≤ p * ((t + q * t ^ 3 / 6) * (1 - p * (1 - cos t))) := mul_le_mul_of_nonneg_left k3 p0.le
        _ = _ := by ring
  have h := hm (Set.self_mem_Ici) (Set.mem_Ici.2 hz) hz
  simp only [F] at h; norm_num at h
  calc _ ≤ exp (log (1 - p * (1 - cos z))) := exp_le_exp.2 (by linarith)
    _ = _ := exp_log (den p0.le h1)

/-! ## The exponential moment -/

theorem fac_two (k : ℕ) (hk : 4 ≤ k) {p : ℝ} (h0 : 1 / 4 ≤ p) : p * 2 ^ k * k.factorial ≤ p ^ k * (2 * k).factorial := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : (1 / 4 : ℝ) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by norm_num) h0 3
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith)
    norm_num [Nat.factorial]; nlinarith
  | succ k hk ih =>
    have e : ((2 * (k + 1)).factorial : ℝ) = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have k4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 1 ≤ p * (2 * k + 1) := by nlinarith
    rw [e, Nat.factorial_succ]; push_cast
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2 * ((k : ℝ) + 1) by positivity)
    have p0 : 0 ≤ p := by linarith
    have h3 : 0 ≤ p ^ k * (2 * k).factorial * (2 * ((k : ℝ) + 1)) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    calc _ = 2 * ((k : ℝ) + 1) * (p * 2 ^ k * k.factorial) := by ring
      _ ≤ 2 * ((k : ℝ) + 1) * (p ^ k * (2 * k).factorial) := h2
      _ = p ^ k * (2 * k).factorial * (2 * ((k : ℝ) + 1)) * 1 := by ring
      _ ≤ _ := h4
      _ = _ := by ring

theorem cosh_one {p : ℝ} (h0 : 1 / 4 ≤ p) (z : ℝ) : 1 + p * (cosh z - 1) ≤ exp (p * z ^ 2 / 2 + z ^ 4 / 384) := by
  have p0 : 0 < p := by linarith
  set y := z ^ 2 / 2 with hy
  have y0 : 0 ≤ y := by positivity
  have s1 : HasSum (fun k : ℕ => z ^ (2 * k) / (2 * k).factorial) (cosh z) := Real.hasSum_cosh z
  have s2 : HasSum (fun k : ℕ => (p * y) ^ k / k.factorial) (exp (p * y)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (p * y)
  have t1 := (hasSum_nat_add_iff' 4).2 s1
  have t2 := (hasSum_nat_add_iff' 4).2 s2
  have h := hasSum_le (fun k => ?_) (t1.mul_left p) t2
  · simp only [sum_range_succ, range_zero, sum_empty] at h
    norm_num [Nat.factorial] at h
    have e2 : z ^ 2 = 2 * y := by rw [hy]; ring
    have e4 : z ^ 4 = 4 * y ^ 2 := by rw [hy]; ring
    have e6 : z ^ 6 = 8 * y ^ 3 := by rw [hy]; ring
    rw [e2, e4, e6] at h
    have k1 := add_one_le_exp (p * y)
    have k2 := add_one_le_exp (y ^ 2 / 96)
    have k3 : exp (p * y) * (1 + y ^ 2 / 96) ≤ exp (p * y) * exp (y ^ 2 / 96) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have k4 := mul_le_mul_of_nonneg_right k1 (show 0 ≤ y ^ 2 / 96 by positivity)
    rw [show p * z ^ 2 / 2 + z ^ 4 / 384 = p * y + y ^ 2 / 96 by rw [e4, hy]; ring, exp_add]
    have a2 : 0 ≤ y ^ 2 * ((p - 1 / 4) * (p - 1 / 12)) := mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    have a3 : 0 ≤ p * y ^ 3 * (p ^ 2 / 6 + 1 / 96 - 1 / 90) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith only [h, k3, k4, a2, a3]
  · have f := fac_two (k + 4) (by omega) h0
    have e : z ^ (2 * (k + 4)) = 2 ^ (k + 4) * y ^ (k + 4) := by rw [← mul_pow, hy, pow_mul]; congr 1; ring
    rw [e, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left f (pow_nonneg y0 (k + 4))
    linarith

/-! ## The change of sign -/

theorem pow_exp (t : ℝ) (ht : 0 ≤ t) : t ≤ 0.3679 * exp t ∧ t ^ 2 ≤ 4 * 0.1353354 * exp t ∧ t ^ 3 ≤ 27 * 0.0497873 * exp t := by
  have h1 := exp_one_gt_d9
  have a : ∀ k : ℕ, 0 < k → t ^ k ≤ (k : ℝ) ^ k * (exp (-1) ^ k * exp t) := fun k hk => by
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h := add_one_le_exp (t / k - 1)
    have h2 := pow_le_pow_left₀ (show 0 ≤ t / k by positivity) (show t / k ≤ exp (t / k - 1) by linarith) k
    rw [div_pow, div_le_iff₀ (by positivity), ← exp_natCast_mul] at h2
    rw [← exp_natCast_mul, ← exp_add]
    refine h2.trans_eq ?_
    rw [mul_comm]; congr 2; field_simp; ring
  have e1 : exp (-1) ≤ 0.36787945 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; refine le_trans ?_ h1.le; norm_num
  have e0 := (exp_pos (-1)).le
  have et := (exp_pos t).le
  have a1 := a 1 one_pos; have a2 := a 2 two_pos; have a3 := a 3 three_pos
  have q2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e0 e1 2) et
  have q3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e0 e1 3) et
  have q1 := mul_le_mul_of_nonneg_right e1 et
  norm_num at a1 a2 a3 q1 q2 q3 ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

theorem change' {r : ℝ} (r0 : 0 < r) (u : ℝ) : 2 * max 0 (r ^ 2 * |u| ^ 3 - |u|) ≤
    4 * r * (0.7358 + 1.6241 * r ^ 2 + 1.3443 * (r ^ 2) ^ 2) * exp (-(1 / r ^ 2)) * cosh (u / r) := by
  have rhs : 0 ≤ 4 * r * (0.7358 + 1.6241 * r ^ 2 + 1.3443 * (r ^ 2) ^ 2) * exp (-(1 / r ^ 2)) * cosh (u / r) := by have := cosh_pos (u / r); positivity
  have eu : cosh (u / r) = cosh (|u| / r) := by rw [← cosh_abs, abs_div, abs_of_pos r0]
  rcases le_total (r ^ 2 * |u| ^ 3 - |u|) 0 with h | h
  · rw [max_eq_left h, mul_zero]; exact rhs
  rw [max_eq_right h]
  rw [eu] at rhs ⊢
  have w0 : 0 ≤ |u| := abs_nonneg u
  generalize |u| = w at *
  rcases w0.eq_or_lt with h0 | h0
  · rw [← h0] at rhs ⊢; simpa using rhs
  have h1 : 1 ≤ r * w := by
    have h2 : 0 ≤ (r ^ 2 * w ^ 2 - 1) * w := by linarith
    have h3 := nonneg_of_mul_nonneg_left h2 h0
    by_contra hh; push Not at hh
    nlinarith [mul_pos r0 h0]
  obtain ⟨t, rfl⟩ : ∃ t, w = 1 / r + r * t := ⟨(w - 1 / r) / r, by field_simp; ring⟩
  have t0 : 0 ≤ t := by
    have e : r * (1 / r + r * t) = 1 + r ^ 2 * t := by field_simp
    rw [e] at h1
    exact nonneg_of_mul_nonneg_right (show 0 ≤ r ^ 2 * t by linarith) (by positivity)
  have e1 : r ^ 2 * (1 / r + r * t) ^ 3 - (1 / r + r * t) = r * (2 * t + 3 * r ^ 2 * t ^ 2 + (r ^ 2) ^ 2 * t ^ 3) := by field_simp; ring
  obtain ⟨p1, p2, p3⟩ := pow_exp t t0
  have e2 : exp t ≤ exp (-(1 / r ^ 2)) * (2 * cosh ((1 / r + r * t) / r)) := by
    have e : (1 / r + r * t) / r = 1 / r ^ 2 + t := by field_simp
    have k : exp t = exp (-(1 / r ^ 2)) * exp (1 / r ^ 2 + t) := by rw [← exp_add]; congr 1; ring
    rw [k, e, cosh_eq]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    linarith [exp_pos (-(1 / r ^ 2 + t))]
  have e3 : 2 * t + 3 * r ^ 2 * t ^ 2 + (r ^ 2) ^ 2 * t ^ 3 ≤ (0.7358 + 1.6241 * r ^ 2 + 1.3443 * (r ^ 2) ^ 2) * exp t := by
    have a := mul_le_mul_of_nonneg_left p2 (sq_nonneg r)
    have b := mul_le_mul_of_nonneg_left p3 (sq_nonneg (r ^ 2))
    have k1 : 0 ≤ r ^ 2 * exp t := by have := exp_pos t; positivity
    have k2 : 0 ≤ (r ^ 2) ^ 2 * exp t := by have := exp_pos t; positivity
    have := exp_pos t
    linarith
  rw [e1]
  have e4 := e3.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
  have e5 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 2 * r by positivity)
  linarith

/-- The price of the change of sign of `u - c u³`. -/
theorem change {c : ℝ} (hc : 0 < c) (u : ℝ) : 2 * max 0 (c * |u| ^ 3 - |u|) ≤ 4 * √c * (0.7358 + 1.6241 * c + 1.3443 * c ^ 2) * exp (-(1 / c)) * cosh (u / √c) := by
  have h := change' (sqrt_pos.2 hc) u
  rwa [sq_sqrt hc.le] at h
end
end Every.Tilt
