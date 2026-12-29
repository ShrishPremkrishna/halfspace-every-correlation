import Band.Basic

/-! # The mask inequality and the degree-seven test at one `r`

The weights `b, e, c` are any positive numbers below the stability budget (`tail_budget`), so they may be constant on a cell of `r`; `f = (b + 3e/4 + 5c/8)/2`, `A = 1/2 - (2r-1) f`. -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

def f7 (b e c : ℝ) : ℝ := (b + 3 * e / 4 + 5 * c / 8) / 2

/-- The three conditions on the weights, without division by `2r-1`. -/
structure Weights (r η b e c : ℝ) : Prop where
  h3 : b + f7 b e c * r ^ 2 ≤ (1 + r) / 4 - η * (1 - r) / 2
  h5 : e + f7 b e c * r ^ 4 ≤ r ^ 2 * ((1 + r) / 4) + (1 - r) / 4 - η * (1 - r) ^ 3 / 2
  h7 : c + f7 b e c * r ^ 6 ≤ r ^ 2 * (r ^ 2 * ((1 + r) / 4) + (1 - r) / 4) + (1 - r) ^ 3 / 4 - η * (1 - r) ^ 5 / 2

theorem lev_eq (f : Cube n → ℝ) (j : ℕ) : lev f j = ∑ A : Finset (Fin n), if A.card = j then coeff f A ^ 2 else 0 := by rw [lev, sum_filter]
theorem tail_eq (t : ℝ) (f : Cube n → ℝ) : tail t f = ∑ A : Finset (Fin n), if 3 ≤ A.card then t ^ (A.card - 2) * coeff f A ^ 2 else 0 := by rw [tail, sum_filter]

theorem tail_budget {η b e c : ℝ} (h2 : 1 / 2 < r) (h1 : r < 1) (hF : Failure r a) (hη : 0 ≤ η) (hb : 0 ≤ b) (hA : 0 ≤ 1 / 2 - (2 * r - 1) * f7 b e c)
    (hw : Weights r η b e c) :
    gg r η * tail (1 - r) (sgn a) + (2 * r - 1) * (b * lev (sgn a) 3 + e * lev (sgn a) 5 + c * lev (sgn a) 7) ≤
      (1 / 2 - (2 * r - 1) * f7 b e c) * (EE r - nx a ^ 2) := by
  have r0 : 0 < r := by linarith
  have D0 : 0 < 2 * r - 1 := by linarith
  have g0 : 0 < gg r η := by unfold gg; nlinarith
  have hs := hF.2
  rw [stab_split] at hs
  have hE : r * tail r (sgn a) ≤ EE r - nx a ^ 2 := by
    rw [EE, le_sub_iff_add_le, le_div_iff₀ r0]; nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE hA)
  rw [tail_eq, tail_eq, lev_eq, lev_eq, lev_eq]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have q0 := sq_nonneg (coeff (sgn a) S)
  generalize coeff (sgn a) S ^ 2 = q at q0 ⊢
  set A := 1 / 2 - (2 * r - 1) * f7 b e c with hAd
  have e3 : gg r η * (1 - r) + (2 * r - 1) * b ≤ A * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hw.h3 D0.le
    simp only [hAd, gg]; nlinarith
  have e5 : gg r η * (1 - r) ^ 3 + (2 * r - 1) * e ≤ A * r ^ 4 := by
    have := mul_le_mul_of_nonneg_left hw.h5 D0.le
    simp only [hAd, gg]; nlinarith
  have e7 : gg r η * (1 - r) ^ 5 + (2 * r - 1) * c ≤ A * r ^ 6 := by
    have := mul_le_mul_of_nonneg_left hw.h7 D0.le
    simp only [hAd, gg]; nlinarith
  have big : ∀ k : ℕ, gg r η * (1 - r) ^ (k + 1) ≤ A * r ^ (k + 2) := fun k => by
    have h0 : (1 - r) ^ k ≤ r ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    calc gg r η * (1 - r) ^ (k + 1) = gg r η * (1 - r) * (1 - r) ^ k := by ring
      _ ≤ A * r ^ 2 * (1 - r) ^ k := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg D0.le hb]) (pow_nonneg (by linarith) _)
      _ ≤ A * r ^ 2 * r ^ k := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = _ := by ring
  by_cases c3 : S.card = 3
  · simp only [c3]; norm_num; nlinarith
  by_cases c5 : S.card = 5
  · simp only [c5]; norm_num; nlinarith
  by_cases c7 : S.card = 7
  · simp only [c7]; norm_num; nlinarith
  by_cases h : 3 ≤ S.card
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 3 := ⟨S.card - 3, by omega⟩
    have := mul_le_mul_of_nonneg_right (big k) q0
    simp only [c3, c5, c7, h, ite_true, ite_false]
    rw [show S.card - 2 = k + 1 by omega]
    have e : A * (r * (r ^ (k + 1) * q)) = A * r ^ (k + 2) * q := by ring
    rw [e]; linarith
  · simp [c3, c5, c7, h]

theorem square_le {D A b B C d : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hB : B ≤ C) :
    D * 2 * b * B * d / 3 - A * d ^ 2 ≤ D * (D * b ^ 2 * C / (9 * A)) * B := by
  have h1 : D * 2 * b * B * d / 3 - A * d ^ 2 ≤ D ^ 2 * b ^ 2 * B * B / (9 * A) := by
    rw [le_div_iff₀ (by positivity)]
    have e : D ^ 2 * b ^ 2 * B * B - (D * 2 * b * B * d / 3 - A * d ^ 2) * (9 * A) = (3 * A * d - D * b * B) ^ 2 := by ring
    linarith [sq_nonneg (3 * A * d - D * b * B)]
  refine h1.trans ?_
  rw [show D * (D * b ^ 2 * C / (9 * A)) * B = D ^ 2 * b ^ 2 * B * C / (9 * A) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)

set_option maxHeartbeats 800000 in
/-- The inequality of the test, for one failing sign. -/
theorem twelve (hMask : Mask) (hSeven : Seven) (hLev : LevelOne) {η b e c M C X H Z P : ℝ} (h2 : 1 / 2 < r) (h9 : r ≤ 9 / 10) (hF : Failure r a)
    (hη : 0 ≤ η) (hb : 0 < b) (he : 0 < e) (hc : 0 < c) (hd : L5 e c ^ 2 ≤ 4 * L3 b e c * L7 c) (hA : 0 < 1 / 2 - (2 * r - 1) * f7 b e c)
    (hw : Weights r η b e c) (hB : BB a ≤ C) (hM : ∀ i, dir a i ^ 2 ≤ M) (hM1 : M ≤ 0.628 ^ 2) (hF0 : 0 < Fst r M)
    (hX : feeX b e c M ≤ X) (hH : feeH b e c M ≤ H) (hZ : feeZ b e c M C ≤ Z) (hP : Price r C M η P) :
    (P - 2 / π * (fee7 M C X H Z + (2 * r - 1) * b ^ 2 * C / (9 * (1 / 2 - (2 * r - 1) * f7 b e c)))) * BB a ≤
      SS r - (1 / 4 + η / 2) * (2 / 3 - 2 / π) / (2 * gg r η) - f7 b e c * (EE r - 2 / π) - 2 / π * (b / 6 + 3 * e / 40 + 5 * c / 112) := by
  have D0 : 0 < 2 * r - 1 := by linarith
  have g0 : 0 < gg r η := by unfold gg; nlinarith
  have k0p : 0 < k0 := by unfold k0; positivity
  have hx := hLev n a hF.1
  have hB0 : 0 < BB a := BB_pos (k0p.trans_le hx)
  obtain ⟨y, L, L0, hu, hl, hg⟩ := hMask n a r C M h2.le h9 hF hB hM
  have hm := hg _ g0
  have hT := tail_budget h2 (by linarith) hF hη hb.le hA.le hw
  have h7 := hSeven n a b e c M C X H Z hF.1 hb he hc hd hB hM hM1 hX hH hZ
  have hK : 0 < 2 / π := by positivity
  rw [le_div_iff₀ hK] at h7
  have hp := hP ((k0 - y) / BB a) (by rw [le_div_iff₀ hB0]; exact hu)
  have hu0 : 0 ≤ k0 - y := le_trans (mul_nonneg (le_max_left _ _) hB0.le) hu
  have hs2 : SS r * (2 * r - 1) = (EE r - 2 / 3) / 2 + (2 / 3 - Gam r) := by unfold SS; field_simp
  obtain ⟨d, hdd⟩ : ∃ d, nx a = k0 * (1 + d) := ⟨nx a / k0 - 1, by field_simp; ring⟩
  have d0 : 0 ≤ d := by
    have : k0 * 1 ≤ k0 * (1 + d) := by rw [mul_one, ← hdd]; exact hx
    linarith [le_of_mul_le_mul_left this k0p]
  have hdd' : nx a / k0 - 1 = d := by rw [hdd]; field_simp; ring
  rw [hdd'] at h7
  have hKs : 2 / π = k0 ^ 2 := k0_sq.symm
  generalize max 0 (U0 r - (C + (1 - r) / r) * ((k0 - y) / BB a)) = s at hl hp
  generalize fee7 M C X H Z = fee at h7 ⊢
  generalize lev (sgn a) 3 = W3 at *
  generalize lev (sgn a) 5 = W5 at *
  generalize lev (sgn a) 7 = W7 at *
  generalize tail (1 - r) (sgn a) = T at *
  generalize EE r = E at *
  generalize Gam r = Γ at *
  generalize SS r = S at *
  rw [hKs] at h7 ⊢
  generalize BB a = B at *
  generalize hgd : gg r η = g at *
  generalize hFd : Fst r M = F at *
  generalize hfd : f7 b e c = f at *
  generalize hAd : 1 / 2 - (2 * r - 1) * f = A at *
  have hf2 : b + 3 * e / 4 + 5 * c / 8 = 2 * f := by rw [← hfd, f7]; ring
  obtain ⟨k, hk⟩ : ∃ k, k = (1 / 4 + η / 2) / g := ⟨_, rfl⟩
  have hq : (1 - r) / (4 * g) = 1 / 2 - (2 * r - 1) * k / 2 := by
    have hg4 : 4 * g = 1 + 2 * η * (2 * r - 1) := by rw [← hgd, gg]; ring
    rw [hk]
    field_simp; linear_combination (-2 : ℝ) * hg4
  rw [hq] at hm
  set q := 1 / 2 - (2 * r - 1) * k / 2 with hqd
  have q0 : 0 ≤ q := by rw [← hq]; exact div_nonneg (by linarith) (by linarith)
  -- the price
  have p1 : (2 * r - 1) * (P * B) ≤ (2 * r - 1) * (k * k0 * (k0 - y)) + q * L := by
    have e1 : (1 / 4 + η / 2) * k0 / g * ((k0 - y) / B) + r / (4 * g * (2 * r - 1) * F) * s ^ 2 =
        (k * k0 * (k0 - y) + r * B * s ^ 2 / (4 * g * (2 * r - 1) * F)) / B := by rw [hk]; field_simp
    rw [e1, le_div_iff₀ hB0] at hp
    have e2 : (2 * r - 1) * (r * B * s ^ 2 / (4 * g * (2 * r - 1) * F)) ≤ q * L := by
      rw [← hq, show (2 * r - 1) * (r * B * s ^ 2 / (4 * g * (2 * r - 1) * F)) = (r * B * s ^ 2) / (4 * g * F) by field_simp,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * g by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hp D0.le]
  have p2 : nx a * y ≤ k0 ^ 2 * (1 + d) - k0 * (k0 - y) := by rw [hdd]; nlinarith [mul_nonneg (mul_nonneg k0p.le d0) hu0]
  have p3 : q * (2 / 3 - y ^ 2 - L) ≤ q * (2 / 3 - k0 ^ 2) + 2 * q * k0 * (k0 - y) - q * L := by nlinarith [mul_nonneg q0 (sq_nonneg (k0 - y))]
  have p4 := square_le (D := 2 * r - 1) hA hB0.le hB (b := b) (d := d)
  have e3 : (1 / 4 + η / 2) * (2 / 3 - k0 ^ 2) / (2 * g) = k * (2 / 3 - k0 ^ 2) / 2 := by rw [hk]; field_simp
  rw [e3]
  refine le_of_mul_le_mul_left ?_ D0
  have e4 : 2 * q * k0 * (k0 - y) = k0 * (k0 - y) - (2 * r - 1) * (k * k0 * (k0 - y)) := by rw [hqd]; ring
  rw [hdd] at hT
  have p5 := mul_le_mul_of_nonneg_left h7 D0.le
  have p6 := mul_le_mul_of_nonneg_left p4 (sq_nonneg k0)
  have e5 : b * (1 - 2 * B / 3) + 3 * e / 4 + 5 * c / 8 = 2 * f - 2 * b * B / 3 := by linear_combination hf2
  rw [e5] at p5
  have e6 : q * (2 / 3 - k0 ^ 2) = (2 / 3 - k0 ^ 2) / 2 - (2 * r - 1) * (k * (2 / 3 - k0 ^ 2) / 2) := by rw [hqd]; ring
  have e7 : A * (E - (k0 * (1 + d)) ^ 2) = E / 2 - (2 * r - 1) * f * E - A * k0 ^ 2 * d ^ 2 - k0 ^ 2 * (1 + 2 * d) * (1 / 2 - (2 * r - 1) * f) := by rw [← hAd]; ring
  linarith only [hm, hT, p1, p2, p3, p5, p6, e4, e6, e7, hs2]

end
end Every.Band
