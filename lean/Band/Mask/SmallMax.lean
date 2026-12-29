import Band.Mask.Section

/-! # The start: a failure has no first coefficient of size `.628 x` -/
namespace Every.Band
open Real Finset Noise Every.Erasure OP Wide
noncomputable section
variable {n : ℕ} {p r : ℝ} {a : Fin n → ℝ} {i : Fin n}

theorem arcsin_low {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) : q + q ^ 3 / 6 ≤ arcsin q := by
  let F : ℝ → ℝ := fun t => arcsin t - (t + t ^ 3 / 6)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt F (1 / √(1 - t ^ 2) - (1 + t ^ 2 / 2)) t := fun t ht => by
    have e := (hasDerivAt_arcsin (by linarith [ht.1] : t ≠ -1) (by linarith [ht.2] : t ≠ 1)).sub ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 6))
    refine e.congr_deriv ?_
    norm_num; ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
      have ht := interior_subset ht
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by linarith)
      rw [(hd t ht).deriv, sub_nonneg, le_div_iff₀ hs]
      refine le_of_sq_le_sq ?_ (by norm_num) |> fun h => h
      rw [mul_pow, sq_sqrt (by linarith)]
      nlinarith [sq_nonneg t, pow_nonneg (sq_nonneg t) 2, pow_nonneg (sq_nonneg t) 3]
  have h := hm (Set.left_mem_Icc.2 (by norm_num)) ⟨h0, h1⟩ h0
  simp only [F, arcsin_zero] at h; norm_num at h; linarith

theorem Q1_norm (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (b : Fin n → ℝ) : ∑ j, Q1 p b j ^ 2 ≤ 2 / π := by
  set w := ∑ j, Q1 p b j ^ 2 with hw
  have w0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  rcases w0.eq_or_lt with h | h
  · rw [← h]; positivity
  have hs := sqrt_pos.2 h
  have hv : ∑ j, (Q1 p b j / √w) ^ 2 = 1 := by simp only [div_pow]; rw [← sum_div, sq_sqrt w0, ← hw, div_self h.ne']
  have h1 := yy_le (a := b) (v := fun j => Q1 p b j / √w) (by linarith : 0 ≤ p) (by linarith)
  have h2 := del_nonneg hp hp1 hv
  have h3 : yy p b (fun j => Q1 p b j / √w) = √w := by
    rw [yy_eq]
    have : ∀ j, Q1 p b j / √w * Q1 p b j = Q1 p b j ^ 2 / √w := fun j => by ring
    simp only [this]; rw [← sum_div, ← hw, div_sqrt]
  rw [h3] at h1
  have := pow_le_pow_left₀ hs.le (show √w ≤ k0 by linarith) 2
  rwa [sq_sqrt w0, k0_sq] at this

/-- One coefficient of the odd part. -/
theorem young_h {f Q t l q : ℝ} (hq : 0 < q) (hl : 0 < l) (hqt : 2 * q ^ 2 = t) (htr : t ≤ r) (hr1 : r ≤ 1) (k : ℕ) (hf : Even k → f = 0) :
    f * (q ^ k * Q) ≤ q * (l * f ^ 2 + q / r * (r ^ k * f ^ 2) + 1 / (4 * (l + q)) * (if k = 1 then Q ^ 2 else 0) +
      t ^ 2 / (4 * (l + q * r ^ 2)) * (2 * ((1 / 2) ^ k * Q ^ 2) - if k = 1 then Q ^ 2 else 0)) := by
  have ht : 0 < t := by rw [← hqt]; positivity
  have hr : 0 < r := ht.trans_le htr
  by_cases h1 : k = 1
  · subst h1
    have e : q * (l * f ^ 2 + q / r * (r ^ 1 * f ^ 2) + 1 / (4 * (l + q)) * Q ^ 2 + t ^ 2 / (4 * (l + q * r ^ 2)) * (2 * ((1 / 2) ^ 1 * Q ^ 2) - Q ^ 2)) - f * (q ^ 1 * Q) =
        q / (l + q) * ((l + q) * f - Q / 2) ^ 2 := by field_simp; ring
    simp only [ite_true]
    have : 0 ≤ q / (l + q) * ((l + q) * f - Q / 2) ^ 2 := by positivity
    linarith
  rcases Nat.even_or_odd k with h | h
  · rw [hf h]
    simp only [h1, ite_false, zero_mul, zero_pow (two_ne_zero), mul_zero, zero_add, sub_zero]
    positivity
  · obtain ⟨m, rfl⟩ := h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
    rw [ite_eq_right h1, mul_zero, add_zero, sub_zero]
    set u := l + q * r ^ (2 * (1 + j)) with hu
    have u0 : 0 < u := by positivity
    have e1 : l * f ^ 2 + q / r * (r ^ (2 * (1 + j) + 1) * f ^ 2) = u * f ^ 2 := by rw [hu, pow_succ]; field_simp; ring
    have e2 : (q ^ (2 * (1 + j))) ^ 2 = t ^ (2 * (1 + j)) * (2 * (1 / 2) ^ (2 * (1 + j) + 1)) := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, show q ^ 2 = t * (1 / 2) by rw [← hqt]; ring, mul_pow]; ring
    have h3 : t ^ (2 * (1 + j)) / (4 * u) ≤ t ^ 2 / (4 * (l + q * r ^ 2)) := by
      have k1 : t ^ (2 * j) ≤ 1 := pow_le_one₀ ht.le (htr.trans hr1)
      have k2 : t ^ (2 * j) ≤ r ^ (2 * j) := pow_le_pow_left₀ ht.le htr _
      rw [div_le_div_iff₀ (by positivity) (by positivity), hu]
      have k3 : t ^ (2 * (1 + j)) = t ^ 2 * t ^ (2 * j) := by rw [← pow_add]; congr 1; ring
      have k4 : r ^ (2 * (1 + j)) = r ^ 2 * r ^ (2 * j) := by rw [← pow_add]; congr 1; ring
      rw [k3, k4]
      have k5 : t ^ (2 * j) * (l + q * r ^ 2) ≤ l + q * (r ^ 2 * r ^ (2 * j)) := by
        nlinarith [mul_le_mul_of_nonneg_left k1 hl.le, mul_le_mul_of_nonneg_left k2 (show 0 ≤ q * r ^ 2 by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left k5 (show 0 ≤ 4 * t ^ 2 by positivity)]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * ((1 / 2) ^ (2 * (1 + j) + 1) * Q ^ 2) by positivity)
    have h5 : f * (q ^ (2 * (1 + j)) * Q) ≤ u * f ^ 2 + t ^ (2 * (1 + j)) / (4 * u) * (2 * ((1 / 2) ^ (2 * (1 + j) + 1) * Q ^ 2)) := by
      have e : u * f ^ 2 + t ^ (2 * (1 + j)) / (4 * u) * (2 * ((1 / 2) ^ (2 * (1 + j) + 1) * Q ^ 2)) - f * (q ^ (2 * (1 + j)) * Q) =
          1 / u * (u * f - q ^ (2 * (1 + j)) * Q / 2) ^ 2 := by
        have : t ^ (2 * (1 + j)) / (4 * u) * (2 * ((1 / 2) ^ (2 * (1 + j) + 1) * Q ^ 2)) = (q ^ (2 * (1 + j))) ^ 2 * Q ^ 2 / (4 * u) := by rw [e2]; ring
        rw [this]; field_simp; ring
      have : 0 ≤ 1 / u * (u * f - q ^ (2 * (1 + j)) * Q / 2) ^ 2 := by positivity
      linarith
    have h6 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add le_rfl h4)) hq.le
    rw [e1]; refine le_trans (le_of_eq ?_) h6
    rw [pow_succ]; ring

theorem budget {z w : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 16) (hw : w ≤ 0.63662) : 1 / (4 * 0.565) * w + z / 0.19 * (2 / 3 - w) ≤ 0.2825 + z / 6 := by
  have h := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hw)
  have e : z / 0.19 * (2 / 3 - w) = 100 / 19 * (z * (2 / 3)) - 100 / 19 * (z * w) := by ring
  have e2 : (1 / 16 - z) * (0.63662 - w) = 0.63662 / 16 - w / 16 - 0.63662 * z + z * w := by ring
  rw [e2] at h; rw [e]; norm_num at h ⊢; linarith

/-- The last comparison. -/
theorem half_scalar {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) : (1 - 2 * q ^ 2) * (0.565 - q / 2 + q ^ 4 / 6) < 0.6366 * (1 + q ^ 2 / 6) - q := by
  have k : ∀ i j : ℕ, 0 ≤ q ^ i * (1 / 2 - q) ^ j := fun i j => mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (by linarith) _)
  have e : 0.6366 * (1 + q ^ 2 / 6) - q - (1 - 2 * q ^ 2) * (0.565 - q / 2 + q ^ 4 / 6) = 64 * (1 / 2400) * q ^ 6 + (64 * (179 / 2500) * (q ^ 0 * (1 / 2 - q) ^ 6) +
      64 * 6 * (449 / 15000) * (q ^ 1 * (1 / 2 - q) ^ 5) + 64 * 15 * (5321 / 600000) * (q ^ 2 * (1 / 2 - q) ^ 4) + 64 * 20 * (431 / 200000) * (q ^ 3 * (1 / 2 - q) ^ 3) +
      64 * 15 * (641 / 225000) * (q ^ 4 * (1 / 2 - q) ^ 2) + 64 * 6 * (149 / 45000) * (q ^ 5 * (1 / 2 - q) ^ 1)) := by ring
  have h2 : 0 < q ^ 6 := by positivity
  linarith [k 0 6, k 1 5, k 2 4, k 3 3, k 4 2, k 5 1]

theorem no_half (hr : 1 / 2 < r) (hr1 : r ≤ 9 / 10) (hf : Failure r a) (i : Fin n) : |coeff (sgn a) {i}| < 1 / 2 := by
  by_contra! hbig
  obtain ⟨ha, hf⟩ := hf
  set p := (1 - r) / 2 with hp
  have er : r = 1 - 2 * p := by rw [hp]; ring
  have p0 : 1 / 20 ≤ p := by rw [hp]; linarith
  have p1 : p < 1 / 4 := by rw [hp]; linarith
  have pp : 0 < p := by linarith
  set q := √p with hq
  have q0 : 0 < q := sqrt_pos.2 pp
  have q2 : q ^ 2 = p := sq_sqrt pp.le
  have q1 : q ≤ 1 / 2 := by nlinarith
  have q1' : r = 1 - 2 * q ^ 2 := by rw [q2]; exact er
  set Q : Finset (Fin n) → ℝ := fun A => EQ p fun I x => vis (bb a i) I x * YS p A I x with hQ
  set w := ∑ j, Q1 p (bb a i) j ^ 2 with hw
  set Sh := ∑ A : Finset (Fin n), r ^ A.card * hc a i A ^ 2 with hSh
  set Λ := EQ p fun I x => sec a i x * vis (bb a i) I x with hΛ
  have hE := h_energy ha i hbig
  have hP := peres_sec p ha i
  rw [← er, ← hΛ] at hP
  have h1 : Λ = ∑ A, hc a i A * (q ^ A.card * Q A) := by
    have h : Λ = ∑ A, coeff (sec a i) A * (q ^ A.card * Q A) := by
      simp only [hΛ, EQ, parseval, EI_sum, EI_mul_left]
      refine sum_congr rfl fun A _ => ?_
      rw [hQ]; simp only []; rw [EQ_YS (vis_dep _) A, qc, ← hq]; field_simp
    rw [h]; refine sum_congr rfl fun A _ => ?_
    by_cases hA : Even A.card
    · have : Q A = 0 := by
        rw [hQ]; simp only []; rw [EQ_YS (vis_dep _) A, qc, EI_congr (V := fun _ => 0) fun I => coeff_odd (fun x => by rw [vis, lin_opp, Real.sign_neg, vis]) hA, EI_const, zero_div]
      rw [this]; ring
    · rw [coeff_sec, ec_odd a i hA, add_zero]
  have hl : 0 < 0.565 - q := by linarith
  have h2 := sum_le_sum fun A (_ : A ∈ univ) => young_h (r := r) (f := hc a i A) (Q := Q A) (t := 2 * p) (l := 0.565 - q) q0 hl (by rw [q2]) (by linarith) (by linarith) A.card fun h => hc_even a i h
  rw [← h1, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_one (fun A => Q A ^ 2)] at h2
  have Qs : ∀ j, Q {j} = Q1 p (bb a i) j := fun j => by simp only [hQ, YS, prod_singleton, Q1]
  simp only [Qs] at h2
  rw [← hw, ← hSh] at h2
  have hG : ∑ A : Finset (Fin n), (1 / 2) ^ A.card * Q A ^ 2 + _ ≤ 1 / 3 := gram_mask pp (by linarith) (bb a i)
  have hN : 0 ≤ (1 - 2 * p) / (4 * p * (1 - p) ^ 2) * ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, Nm p (bb a i) q.1.1 q.1.2 ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hw1 : w ≤ 0.63662 := (Q1_norm p0 p1.le _).trans (by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6])
  have w0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0.19 ≤ 0.565 - q + q * r ^ 2 := by
    rw [q1']; nlinarith [mul_nonneg q0.le (sub_nonneg.2 q1), mul_nonneg (mul_nonneg q0.le (sub_nonneg.2 q1)) q0.le, pow_nonneg q0.le 5, pow_nonneg q0.le 3, mul_nonneg (pow_nonneg q0.le 3) (sub_nonneg.2 q1)]
  set τ := (2 * p) ^ 2 / (4 * (0.565 - q + q * r ^ 2)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ q ^ 4 / 0.19 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num), ← q2]; nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * q ^ 4 by positivity)]
  have hq4 : q ^ 4 ≤ 1 / 16 := by have := pow_le_pow_left₀ q0.le q1 4; norm_num at this; linarith
  have h3 : Λ ≤ q * (0.565 - q / 2 + q ^ 4 / 6 + q / r * Sh) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ q0.le)
    have a1 := mul_le_mul_of_nonneg_left hE hl.le
    have a2 := mul_le_mul_of_nonneg_left (show 2 * ∑ A : Finset (Fin n), (1 / 2) ^ A.card * Q A ^ 2 - w ≤ 2 / 3 - w by linarith) hτ0
    have a3 := mul_le_mul_of_nonneg_right hτ1 (show 0 ≤ 2 / 3 - w by linarith)
    have a4 : 1 / (4 * 0.565) * w + q ^ 4 / 0.19 * (2 / 3 - w) ≤ 0.2825 + q ^ 4 / 6 := budget (by positivity) hq4 hw1
    have a5 : 1 / (4 * (0.565 - q + q)) * w = 1 / (4 * 0.565) * w := by rw [sub_add_cancel]
    linarith
  have h4 := stab_sec r a i
  rw [← hSh] at h4
  have h5 : G r = 1 - 2 * G q := by rw [er, G_double pp.le (by linarith)]
  have h6 : 0.6366 * (q + q ^ 3 / 6) ≤ G q := by
    have hK : 0.6366 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d6]
    exact mul_le_mul hK (arcsin_low q0.le q1) (by positivity) (by positivity)
  have h7 := mul_lt_mul_of_pos_left (half_scalar q0 q1) q0
  have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ r by linarith)
  have h9 : r * (q * (0.565 - q / 2 + q ^ 4 / 6 + q / r * Sh)) = q * ((1 - 2 * q ^ 2) * (0.565 - q / 2 + q ^ 4 / 6)) + q ^ 2 * Sh := by
    rw [← q1']; have : r ≠ 0 := by linarith
    field_simp
  have h10 : stab r (sec a i) = 1 - 2 * Λ := by linarith
  rw [h10] at h4
  have h11 : (1 - r) * Sh = 2 * (q ^ 2 * Sh) := by rw [q1']; ring
  have h12 : r * 1 = 1 - 2 * q ^ 2 := by rw [mul_one]; exact q1'
  linarith

/-- **The start**, from the level-one theorem. -/
theorem smallMax (h1 : LevelOne) : SmallMax := fun n a r hr hr1 hf i => by
  have hx := h1 n a hf.1
  have h := no_half hr hr1 hf i
  have hk : 0.7978 ≤ k0 := by
    refine le_of_sq_le_sq ?_ k0_pos.le
    rw [k0_sq, le_div_iff₀ pi_pos]; linarith [pi_lt_d6]
  have x0 : 0 < nx a := by linarith
  rw [dir, abs_div, abs_of_pos x0, div_le_iff₀ x0]; linarith
end
end Every.Band
