import Band.Seven.Proj

/-! # `Seven`, from the level-one theorem

The test polynomial against the sign (`pair7`), the absolute moments, the projection and the norms. The level-one theorem is used once: `x/κ - 1` is multiplied by `E[U P(U)] ≤ b B / 3`. -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Band.Sets
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem pair7 {f u b e c : ℝ} (hf : |f| ≤ 1) (hc : 0 < c) (hd : L5 e c ^ 2 ≤ 4 * L3 b e c * L7 c) :
    (b + 3 * e / 4 + 5 * c / 8) * (f * u) - L3 b e c * |u| ^ 3 + L5 e c * |u| ^ 5 - L7 c * |u| ^ 7 ≤ 2 * (f * PU b e c u) := by
  have h7 : 0 < L7 c := by unfold L7; positivity
  have q0 : 0 ≤ L3 b e c - L5 e c * u ^ 2 + L7 c * u ^ 4 := by
    have : 0 ≤ 4 * L7 c * (L3 b e c - L5 e c * u ^ 2 + L7 c * u ^ 4) := by nlinarith [sq_nonneg (2 * L7 c * u ^ 2 - L5 e c)]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have e1 : 2 * (f * PU b e c u) = (b + 3 * e / 4 + 5 * c / 8) * (f * u) - f * u ^ 3 * (L3 b e c - L5 e c * u ^ 2 + L7 c * u ^ 4) := by unfold PU L3 L5 L7; ring
  have e2 : f * u ^ 3 ≤ |u| ^ 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]; exact mul_le_of_le_one_left (by positivity) hf
  have e3 : L3 b e c * |u| ^ 3 - L5 e c * |u| ^ 5 + L7 c * |u| ^ 7 = |u| ^ 3 * (L3 b e c - L5 e c * u ^ 2 + L7 c * u ^ 4) := by
    rw [← sq_abs u, show u ^ 4 = |u| ^ 4 from (Even.pow_abs (by decide) u).symm]; ring
  have := mul_le_mul_of_nonneg_right e2 q0
  linarith

theorem mean_UP (hv : ∑ i, v i ^ 2 = 1) (b e c : ℝ) : (Ex fun x => lin v x * PU b e c (lin v x)) =
    b * (∑ i, v i ^ 4) / 3 + e * (-(∑ i, v i ^ 4) / 4 + 2 * (∑ i, v i ^ 6) / 5) - c * ((∑ i, v i ^ 6) / 3 + 5 * (∑ i, v i ^ 4) ^ 2 / 12 - 17 * (∑ i, v i ^ 8) / 21) := by
  have e1 : ∀ x : Cube n, lin v x * PU b e c (lin v x) = -c / 336 * lin v x ^ 8 + (e / 40 + 21 * c / 336) * lin v x ^ 6 + (-b / 6 - 10 * e / 40 - 105 * c / 336) * lin v x ^ 4
      + (3 * b / 6 + 15 * e / 40 + 105 * c / 336) * lin v x ^ 2 := fun x => by unfold PU; ring
  rw [Ex_congr e1, Ex_add, Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_eight, Ex_six, Ex_four, Ex_sq, dot_unit hv]; ring

/-- The fee pays for `X D + H F + Z B^2`. -/
theorem fee_pays {M C X H Z B D F : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : B ≤ C) (h1 : D ≤ M * B) (h2 : F ≤ M * D) (h3 : 2 * M * D - M ^ 2 * B ≤ F) :
    X * D + H * F + Z * B ^ 2 ≤ fee7 M C X H Z * B := by
  have z : Z * B ^ 2 ≤ C * max 0 Z * B := by
    have a := mul_le_mul_of_nonneg_right (le_max_right 0 Z) (sq_nonneg B)
    have b := mul_le_mul_of_nonneg_right hC (mul_nonneg (le_max_left 0 Z) hB)
    linarith
  have y : ∀ Y, Y * D ≤ M * max 0 Y * B := fun Y => by
    have a := mul_le_mul_of_nonneg_right (le_max_right 0 Y) hD
    have b := mul_le_mul_of_nonneg_left h1 (le_max_left 0 Y)
    linarith
  unfold fee7
  rcases le_total 0 H with h | h
  · rw [min_eq_left h]; have := y (X + M * (H + 0)); have := mul_le_mul_of_nonneg_left h2 h; linarith
  · rw [min_eq_right h]; have := y (X + M * (H + H)); have := mul_le_mul_of_nonpos_left h3 h; linarith

/-- The arithmetic of the degree-seven test. -/
theorem scalar7 {b e c M C X H Z B D F J W d Q T3 T5 T7 m3 m5 m7 : ℝ} (hb : 0 < b) (he : 0 < e) (hc : 0 < c) (d0 : 0 ≤ d) (hM1 : M ≤ 0.3944)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F) (hC : B ≤ C) (h1 : D ≤ M * B) (h2 : F ≤ M * D) (h3 : 2 * M * D - M ^ 2 * B ≤ F)
    (hJ : J = Jm M) (hW : W = Wm7 M) (hX : feeX b e c M ≤ X) (hH : feeH b e c M ≤ H) (hZ : feeZ b e c M C ≤ Z)
    (hQ : Q = b * B / 3 + e * (-B / 4 + 2 * D / 5) - c * (D / 3 + 5 * B ^ 2 / 12 - 17 * F / 21))
    (t3 : T3 ≤ b * ((1 - 3 * B + 2 * D) / 6) + e * (B - B ^ 2 - 2 * D + 2 * F)
      + 2 * c * (D - (7 * (1 - M) + 5 * (2 - M)) / 6 * F + (5 / 6 + 5 / 8) * B ^ 2 - 5 * B / 24)
      + ((e + 11 * M * c / 3) ^ 2 / b * (D / 2 + B ^ 2 - (2 - M) * F) - 5 * e * c * max 0 (1 - C - 2 * M) / (4 * b) * B ^ 2 + 25 * c ^ 2 / (96 * b) * B ^ 2))
    (t5 : T5 ≤ 9 * e * ((1 - 10 * B + 20 * D + 15 * B ^ 2 - 20 * F) / 120) + 30 * c * ((B - 4 * D + 6 * F) / 24)
      + 25 * c ^ 2 / e * ((D - (4 - 6 * M) * F) / 24 + (B ^ 2 - F) / 6))
    (t7 : 5040 * T7 ≤ 1 - 21 * B + 70 * D + 105 * B ^ 2 - 140 * F)
    (h3m : m3 ≤ 2 - B / 2 - (2 / 15 - 6 * J) * D + 3 * (3 / 144 + 30 * M / 540 + 105 * M ^ 2 / 2025) * B ^ 2)
    (h5m : 8 - 10 * B + (8 / 3 - 120 * J * W) * D - 60 * (1 / 144 + 6 * M / 540 + 15 * M ^ 2 / 2025) * B ^ 2 ≤ m5)
    (h7m : m7 ≤ 48 - 140 * B + (112 + 5040 * J * W ^ 2) * D + 2520 * (1 / 144 + 2 * M / 540 + 3 * M ^ 2 / 2025) * B ^ 2) :
    b / 6 + 3 * e / 40 + 5 * c / 112 + (b * (1 - 2 * B / 3) + 3 * e / 4 + 5 * c / 8) * d - fee7 M C X H Z * B ≤
      (b + 3 * e / 4 + 5 * c / 8) * (1 + d) - L3 b e c * m3 + L5 e c * m5 - L7 c * m7 - 2 * (1 + d) * Q - (T3 + T5 + 225 * c * T7) := by
  have l3 : 0 ≤ L3 b e c := by unfold L3; positivity
  have l5 : 0 ≤ L5 e c := by unfold L5; positivity
  have l7 : 0 ≤ L7 c := by unfold L7; positivity
  have k3 := mul_le_mul_of_nonneg_left h3m l3
  have k5 := mul_le_mul_of_nonneg_left h5m l5
  have k7 := mul_le_mul_of_nonneg_left h7m l7
  have kT := mul_le_mul_of_nonneg_left t7 (show 0 ≤ 225 * c / 5040 by positivity)
  have hfee := fee_pays (X := X) (H := H) (Z := Z) hB hD hC h1 h2 h3
  have x1 := mul_le_mul_of_nonneg_right hX hD
  have x2 := mul_le_mul_of_nonneg_right hH hF
  have x3 := mul_le_mul_of_nonneg_right hZ (sq_nonneg B)
  have q1 : Q ≤ b * B / 3 := by
    have r1 : 2 * D / 5 ≤ B / 4 := by nlinarith [mul_le_mul_of_nonneg_right hM1 hB]
    have r2 : 17 * F / 21 ≤ D / 3 := by nlinarith [mul_le_mul_of_nonneg_right hM1 hD]
    have r3 := mul_nonneg he.le (sub_nonneg.2 r1)
    have r4 := mul_nonneg hc.le (sub_nonneg.2 r2)
    have r5 := mul_nonneg hc.le (sq_nonneg B)
    rw [hQ]; linarith
  have q2 := mul_le_mul_of_nonneg_left q1 d0
  have key : feeX b e c M * D + feeH b e c M * F + feeZ b e c M C * B ^ 2 =
      b / 6 + 3 * e / 40 + 5 * c / 112 - ((b + 3 * e / 4 + 5 * c / 8)
        - L3 b e c * (2 - B / 2 - (2 / 15 - 6 * J) * D + 3 * (3 / 144 + 30 * M / 540 + 105 * M ^ 2 / 2025) * B ^ 2)
        + L5 e c * (8 - 10 * B + (8 / 3 - 120 * J * W) * D - 60 * (1 / 144 + 6 * M / 540 + 15 * M ^ 2 / 2025) * B ^ 2)
        - L7 c * (48 - 140 * B + (112 + 5040 * J * W ^ 2) * D + 2520 * (1 / 144 + 2 * M / 540 + 3 * M ^ 2 / 2025) * B ^ 2) - 2 * Q
        - ((b * ((1 - 3 * B + 2 * D) / 6) + e * (B - B ^ 2 - 2 * D + 2 * F)
          + 2 * c * (D - (7 * (1 - M) + 5 * (2 - M)) / 6 * F + (5 / 6 + 5 / 8) * B ^ 2 - 5 * B / 24)
          + ((e + 11 * M * c / 3) ^ 2 / b * (D / 2 + B ^ 2 - (2 - M) * F) - 5 * e * c * max 0 (1 - C - 2 * M) / (4 * b) * B ^ 2 + 25 * c ^ 2 / (96 * b) * B ^ 2))
        + (9 * e * ((1 - 10 * B + 20 * D + 15 * B ^ 2 - 20 * F) / 120) + 30 * c * ((B - 4 * D + 6 * F) / 24)
          + 25 * c ^ 2 / e * ((D - (4 - 6 * M) * F) / 24 + (B ^ 2 - F) / 6))
        + 225 * c / 5040 * (1 - 21 * B + 70 * D + 105 * B ^ 2 - 140 * F))) := by
    rw [hQ, hJ, hW]
    unfold feeX feeH feeZ A2 L3 L5 L7
    generalize max 0 (1 - C - 2 * M) = m
    generalize Jm M = j
    generalize Wm7 M = w
    ring
  linarith

theorem close7 {k y E W Q T3 T5 T7 c S l3 l5 l7 E3 E5 E7 : ℝ} (hk : 0 < k) (hE : 2 * k * E ≤ 2 * k * (y * Q) + W + k ^ 2 * (T3 + T5 + 225 * c * T7))
    (pr : S * y - l3 * E3 + l5 * E5 - l7 * E7 ≤ 2 * E) :
    (S * (1 + (y / k - 1)) - l3 * (E3 / k) + l5 * (E5 / k) - l7 * (E7 / k) - 2 * (1 + (y / k - 1)) * Q - (T3 + T5 + 225 * c * T7)) * k ^ 2 ≤ W := by
  have h := mul_le_mul_of_nonneg_left pr hk.le
  have e : (S * (1 + (y / k - 1)) - l3 * (E3 / k) + l5 * (E5 / k) - l7 * (E7 / k) - 2 * (1 + (y / k - 1)) * Q - (T3 + T5 + 225 * c * T7)) * k ^ 2 =
      k * (S * y - l3 * E3 + l5 * E5 - l7 * E7) - 2 * k * (y * Q) - k ^ 2 * (T3 + T5 + 225 * c * T7) := by field_simp; ring
  rw [e]; linarith

set_option maxHeartbeats 800000 in
/-- The degree-seven test. -/
theorem seven_of (hLev : LevelOne) : Seven := by
  intro n a b e c M C X H Z hs hb he hc hd hC hM hM1 hX hH hZ
  have k0p : 0 < k0 := by unfold k0; positivity
  have hx := hLev n a hs
  have x0 : 0 < nx a := k0p.trans_le hx
  have hv := dir_unit x0
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h] at hv; simp at hv
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |dir a i|) hne
  have hm : ∀ i, |dir a i| ≤ |dir a j| := fun i => hj i (mem_univ i)
  have m0 : 0 < |dir a j| := by
    by_contra h
    have h0 : ∀ i, dir a i = 0 := fun i => abs_eq_zero.1 (le_antisymm ((hm i).trans (not_lt.1 h)) (abs_nonneg _))
    simp [h0] at hv
  have hmM : |dir a j| ^ 2 ≤ M := by rw [sq_abs]; exact hM j
  have M0 : 0 ≤ M := (sq_nonneg _).trans hmM
  have M1 : M ≤ 0.3944 := hM1.trans (by norm_num)
  have A3 := abs3 hv m0 hm ⟨j, rfl⟩ hmM (by linarith)
  have A5 := abs5 hv m0 hm ⟨j, rfl⟩ hmM (by linarith)
  have A7 := abs7 hv m0 hm ⟨j, rfl⟩ hmM (by linarith)
  have hE := projE x0 hb he hc
  rw [mean_UP hv] at hE
  have dat : Dat (fun i => dir a i ^ 2) univ M := ⟨fun i => sq_nonneg _, hv, hM, M0, M1⟩
  have eB : BB a = ∑ i, (dir a i ^ 2) ^ 2 := by unfold BB B4; exact sum_congr rfl fun i _ => by ring
  have eD : ∑ i, dir a i ^ 6 = ∑ i, (dir a i ^ 2) ^ 3 := sum_congr rfl fun i _ => by ring
  have eF : ∑ i, dir a i ^ 8 = ∑ i, (dir a i ^ 2) ^ 4 := sum_congr rfl fun i _ => by ring
  have T3 := norm3 dat eB eD eF hC hb he.le hc.le
  have T5 := norm5 dat eB eD eF he hc.le
  have T7 := one7 dat
  rw [← eB, ← eD, ← eF] at T7
  -- the test
  have pr : (b + 3 * e / 4 + 5 * c / 8) * nx a - L3 b e c * (Ex fun x => |lin (dir a) x| ^ 3) + L5 e c * (Ex fun x => |lin (dir a) x| ^ 5) - L7 c * (Ex fun x => |lin (dir a) x| ^ 7)
      ≤ 2 * Ex fun x => sgn a x * PU b e c (lin (dir a) x) := by
    have h := Ex_mono fun x => pair7 (f := sgn a x) (u := lin (dir a) x) (abs_sgn a x) hc hd
    rwa [Ex_sub, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_mul_left, mean_dir x0] at h
  have B4e : ∑ i, dir a i ^ 4 = BB a := rfl
  rw [B4e] at A3 A5 A7 hE
  have B0 : 0 ≤ BB a := by rw [← B4e]; exact sum_nonneg fun i _ => by positivity
  have D0 : 0 ≤ ∑ i, dir a i ^ 6 := sum_nonneg fun i _ => by positivity
  have F0 : 0 ≤ ∑ i, dir a i ^ 8 := sum_nonneg fun i _ => by positivity
  have p1 : ∑ i, dir a i ^ 6 ≤ M * BB a := by rw [← B4e, mul_sum]; exact sum_le_sum fun i _ => by have h := mul_le_mul_of_nonneg_right (hM i) (show 0 ≤ dir a i ^ 4 by positivity); rwa [← pow_add] at h
  have p2 : ∑ i, dir a i ^ 8 ≤ M * ∑ i, dir a i ^ 6 := by rw [mul_sum]; exact sum_le_sum fun i _ => by have h := mul_le_mul_of_nonneg_right (hM i) (show 0 ≤ dir a i ^ 6 by positivity); rwa [← pow_add] at h
  have p3 : 2 * M * (∑ i, dir a i ^ 6) - M ^ 2 * BB a ≤ ∑ i, dir a i ^ 8 := by
    rw [← B4e, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := mul_nonneg (show 0 ≤ dir a i ^ 4 by positivity) (sq_nonneg (dir a i ^ 2 - M))
    rw [show dir a i ^ 4 * (dir a i ^ 2 - M) ^ 2 = dir a i ^ 8 - (2 * M * dir a i ^ 6 - M ^ 2 * dir a i ^ 4) by ring] at h
    exact sub_nonneg.1 h
  have d0 : 0 ≤ nx a / k0 - 1 := by rw [sub_nonneg, one_le_div k0p]; exact hx
  have S := scalar7 hb he hc d0 M1 B0 D0 F0 hC p1 p2 p3 rfl rfl hX hH hZ rfl T3 T5 T7 A3 A5 A7
  refine S.trans ?_
  rw [← k0_sq, le_div_iff₀ (by positivity)]
  exact close7 k0p hE pr

end
end Every.Band
