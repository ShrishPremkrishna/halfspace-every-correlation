import Band.Seven.Check

/-! # Soundness of the rational check -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

/-- `φ` increases. -/
theorem phS_mono {p q : ℝ} (hp : 0 < p) (h : p ≤ q) (h1 : q < 1) : phS p ≤ phS q := by
  obtain ⟨i1, e1⟩ := phS_int hp (h.trans_lt h1)
  obtain ⟨i2, e2⟩ := phS_int (hp.trans_le h) h1
  rw [← e1, ← e2]
  refine intervalIntegral.integral_mono_on zero_le_one i1 i2 fun s hs => ?_
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg s)
  have h4 := mul_le_mul_of_nonneg_left hs2 (hp.trans_le h).le
  exact one_div_le_one_div_of_le (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt (by linarith))

namespace Q
theorem c_f7 (b e c : ℚ) : ((f7 b e c : ℚ) : ℝ) = Band.f7 b e c := by unfold f7 Band.f7; push_cast; ring
theorem c_L3 (b e c : ℚ) : ((L3 b e c : ℚ) : ℝ) = Band.L3 b e c := by unfold L3 Band.L3; push_cast; ring
theorem c_L5 (e c : ℚ) : ((L5 e c : ℚ) : ℝ) = Band.L5 e c := by unfold L5 Band.L5; push_cast; ring
theorem c_L7 (c : ℚ) : ((L7 c : ℚ) : ℝ) = Band.L7 c := by unfold L7 Band.L7; push_cast; ring
theorem c_A2 (b e c M : ℚ) : ((A2 b e c M : ℚ) : ℝ) = Band.A2 b e c M := by unfold A2 Band.A2; push_cast; ring
theorem c_Jup (m : ℚ) : ((Jup m : ℚ) : ℝ) = Band.Jup m := by unfold Jup Band.Jup expS Band.expS; push_cast; norm_num
theorem c_Xup (b e c M J W : ℚ) : ((Xup b e c M J W : ℚ) : ℝ) = Band.Xup b e c M J W := by
  unfold Xup Band.Xup; push_cast [c_L3, c_L5, c_L7, c_A2]; ring
theorem c_feeZ (b e c M C : ℚ) : ((feeZ b e c M C : ℚ) : ℝ) = Band.feeZ b e c M C := by
  unfold feeZ Band.feeZ; push_cast [c_L3, c_L5, c_L7, c_A2]; ring
theorem c_feeH (b e c M : ℚ) : ((feeH b e c M : ℚ) : ℝ) = Band.feeH b e c M := by unfold feeH Band.feeH; push_cast [c_A2]; ring
theorem c_fee7 (M C X H Z : ℚ) : ((fee7 M C X H Z : ℚ) : ℝ) = Band.fee7 M C X H Z := by unfold fee7 Band.fee7; push_cast; ring
theorem c_Fup (u M : ℚ) : ((Fup u M : ℚ) : ℝ) = Band.Fup u M := by unfold Fup Band.Fup; push_cast; ring
theorem c_Ulo (l : ℚ) : ((Ulo l : ℚ) : ℝ) = Band.Ulo l := by unfold Ulo Band.Ulo; push_cast; ring
theorem c_ulo (l u M : ℚ) : ((ulo l u M : ℚ) : ℝ) = Band.ulo l u M := by unfold ulo Band.ulo; push_cast; norm_num
theorem c_Plo (a β s w U v : ℚ) : ((Plo a β s w U v : ℚ) : ℝ) = Band.Plo a β s w U v := by unfold Plo Band.Plo; push_cast; ring
theorem c_gg (r η : ℚ) : ((gg r η : ℚ) : ℝ) = Band.gg r η := by unfold gg Band.gg; push_cast; ring
theorem c_sinc (N : ℕ) (z : ℚ) : ((sinc N z : ℚ) : ℝ) = sincp N z := by unfold sinc sincp; push_cast; rfl
theorem K_ge : (Kl : ℝ) ≤ 2 / π := by unfold Kl; push_cast; exact_mod_cast K_lo
theorem K_le : 2 / π ≤ (Ku : ℝ) := by unfold Ku; push_cast; exact_mod_cast K_hi
theorem k_ge : (kl : ℝ) ≤ k0 := by unfold kl; push_cast; exact_mod_cast k_lo
theorem kl_pos : (0 : ℝ) < kl := by unfold kl; norm_num
theorem Kl_pos : (0 : ℝ) < Kl := by unfold Kl; norm_num
theorem Ku_lt : (Ku : ℝ) < 2 / 3 := by unfold Ku; norm_num

/-- `S` on the cell, and the lower bound of `E - K`. -/
theorem S_le {z : Zell} (h : ZOK z) (h2 : 1 / 2 < r) (hl : (z.l : ℝ) ≤ r) (hu : r ≤ z.u) :
    SS r ≤ (Shi z : ℝ) ∧ (Kl : ℝ) * (z.q3 - 1) ≤ EE r - 2 / π := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, d1, d2, d3⟩ := h
  have hK : 0 < 2 / π := by positivity
  have u1 : (z.u : ℝ) ≤ 9 / 10 := by have := (Rat.cast_le (K := ℝ)).2 a3; push_cast at this; exact this
  have l1 : (1 / 2 : ℝ) ≤ z.l := by have := (Rat.cast_le (K := ℝ)).2 a1; push_cast at this; exact this
  have p1 : (-1 : ℝ) < z.p := by exact_mod_cast a4
  have p2 : (z.p : ℝ) ≤ z.l := by exact_mod_cast a5
  have p3 : (z.p : ℝ) ≠ 1 / 2 := by
    intro h; apply a6; have : ((z.p : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [h]; norm_num
    exact_mod_cast this
  have e1 : phS ((z.u : ℝ) ^ 2) ≤ z.q1 := by
    refine phS_le (by nlinarith) (by exact_mod_cast b1) ?_ 3 ?_
    · have := (Rat.cast_le (K := ℝ)).2 b2; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).2 b3; push_cast [c_sinc] at this; simpa using this
  have e3 : (z.q3 : ℝ) ≤ phS ((z.l : ℝ) ^ 2) := by
    refine le_phS (by nlinarith) (by have := (Rat.cast_le (K := ℝ)).2 d1; push_cast at this; linarith) ?_ 3 ?_
    · have := (Rat.cast_le (K := ℝ)).2 d2; push_cast at this; linarith
    · have := (Rat.cast_le (K := ℝ)).2 d3; push_cast [c_sinc] at this; simpa using this
  have q3 : (1 : ℝ) ≤ z.q3 := by exact_mod_cast d1
  have t1 := secE h2 hu (by linarith)
  have t2 := secG h2 (by linarith) (p2.trans hl) p1 p3
  have q1 : (0 : ℝ) ≤ z.q1 := by exact_mod_cast b1
  have q2 : (0 : ℝ) ≤ z.q2 := by exact_mod_cast c1
  constructor
  · have s1 : (EE z.u - 2 / 3) / (2 * z.u - 1) ≤ (Ku * z.q1 - 2 / 3) / (2 * z.u - 1) := by
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by linarith)
      rw [EE_eq (by linarith)]
      exact (mul_le_mul_of_nonneg_left e1 hK.le).trans (mul_le_mul_of_nonneg_right K_le q1)
    have s2 : (2 / 3 - Gam z.p) / (2 * z.p - 1) ≤ (if 1 / 2 < z.p then (2 / 3 - Kl * z.q2) / (2 * z.p - 1) else (Ku * z.q2 - 2 / 3) / (1 - 2 * z.p) : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).2 c2
      push_cast at hc
      split_ifs at c3 ⊢ with hp
      · have hp' : (1 / 2 : ℝ) < z.p := by have := (Rat.cast_lt (K := ℝ)).2 hp; push_cast at this; exact this
        have := le_phS (p := (1 - (z.p : ℝ)) / 2) (by linarith) q2 (by linarith) 3 (by have := (Rat.cast_le (K := ℝ)).2 c3; push_cast [c_sinc] at this; simpa using this)
        refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (by linarith)
        rw [Gam_ph]
        exact (mul_le_mul_of_nonneg_right K_ge q2).trans (mul_le_mul_of_nonneg_left this hK.le)
      · have hp' : (z.p : ℝ) < 1 / 2 := lt_of_le_of_ne (by have := (Rat.cast_le (K := ℝ)).2 (not_lt.1 hp); push_cast at this; exact this) p3
        have := phS_le (p := (1 - (z.p : ℝ)) / 2) (by linarith) q2 (by linarith) 3 (by have := (Rat.cast_le (K := ℝ)).2 c3; push_cast [c_sinc] at this; simpa using this)
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
        refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by linarith)
        rw [Gam_ph]
        exact (mul_le_mul_of_nonneg_left this hK.le).trans (mul_le_mul_of_nonneg_right K_le q2)
    have e : SS r = (EE r - 2 / 3) / (2 * r - 1) / 2 + (2 / 3 - Gam r) / (2 * r - 1) := by
      unfold SS; rw [div_div, mul_comm (2 * r - 1) 2]
    rw [e]; unfold Shi
    push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
    linarith [t1.trans s1, t2.trans s2]
  · have m1 : phS ((z.l : ℝ) ^ 2) ≤ phS (r ^ 2) := phS_mono (by nlinarith) (by nlinarith) (by nlinarith)
    rw [EE_eq (by linarith)]
    have := mul_le_mul_of_nonneg_left (e3.trans m1) hK.le
    nlinarith [mul_le_mul_of_nonneg_right K_ge (show (0 : ℝ) ≤ z.q3 - 1 by linarith)]
end Q

end
end Every.Band
