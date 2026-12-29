import Band.Dual.Close

/-! # The comparison for 1/2 ≤ r ≤ 9/10, by the two-square step -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {r : ℝ} {a : Fin n → ℝ}

/-! ## The rows -/

theorem cover (h1 : 1 / 2 ≤ r) (h2 : r ≤ 9 / 10) : ∃ w ∈ drows, (w.l : ℝ) ≤ r ∧ r ≤ w.u := by
  simp only [drows, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  push_cast
  by_contra! h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  have b1 := a1 (by linarith)
  have b2 := a2 (by linarith)
  have b3 := a3 (by linarith)
  have b4 := a4 (by linarith)
  have b5 := a5 (by linarith)
  have b6 := a6 (by linarith)
  have b7 := a7 (by linarith)
  have b8 := a8 (by linarith)
  have b9 := a9 (by linarith)
  have b10 := a10 (by linarith)
  have b11 := a11 (by linarith)
  linarith

/-- Each row lies in a row of `rows` with the same cap, and on one side of .635. -/
theorem inside : ∀ w ∈ drows, (∃ x ∈ rows, x.l ≤ w.l ∧ w.u ≤ x.u ∧ x.C2 = w.C) ∧ (w.up = false → w.u ≤ 0.635) ∧ (w.up = true → 0.635 ≤ w.l) := by
  decide +kernel

/-- The size conditions; `s` is above `√C`. -/
def fits (w : DRow) (s : ℚ) : Prop := 1 / 2 ≤ w.l ∧ w.u ≤ 9 / 10 ∧ 0 < w.C ∧ w.C ≤ 0.005 ∧ 0 ≤ s ∧ w.C ≤ s ^ 2 ∧ 2 / (1 - w.u) * s * (15 / 4) ^ 2 ≤ 9.8 ∧ 2 / (1 - w.u) * w.C ≤ 0.033 ∧
  w.C * (2 / (1 - w.u) / 24 + (1 + (2 / (1 - w.u) - 1) * ((1 + w.l) / w.l)) / 8) * ((15 / 4) ^ 2) ^ 2 ≤ 2.46
instance (w : DRow) (s : ℚ) : Decidable (fits w s) := by unfold fits; infer_instance
theorem all_fit : ∀ w ∈ drows, ∃ s ∈ [(0.0708 : ℚ), 0.0633, 0.0548, 0.0495, 0.0453, 0.0407, 0.0361, 0.0332], fits w s := by decide +kernel

theorem dom_row {w : DRow} (hw : w ∈ drows) (h0 : 1 / 2 < r) (hl : (w.l : ℝ) ≤ r) (hu : r ≤ w.u) : Dom r w.C := by
  obtain ⟨s, -, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := all_fit w hw
  have g1 : (1 / 2 : ℝ) ≤ w.l := by have := (Rat.cast_le (K := ℝ)).2 f1; push_cast at this; exact this
  have g2 : (w.u : ℝ) ≤ 9 / 10 := by have := (Rat.cast_le (K := ℝ)).2 f2; push_cast at this; exact this
  have g3 : (0 : ℝ) < w.C := by exact_mod_cast f3
  have g4 : (w.C : ℝ) ≤ 0.005 := by have := (Rat.cast_le (K := ℝ)).2 f4; push_cast at this; exact this
  have g5 : (0 : ℝ) ≤ s := by exact_mod_cast f5
  have g6 : (w.C : ℝ) ≤ s ^ 2 := by exact_mod_cast f6
  have g7 : 2 / (1 - (w.u : ℝ)) * s * (15 / 4) ^ 2 ≤ 9.8 := by have := (Rat.cast_le (K := ℝ)).2 f7; push_cast at this; exact this
  have g8 : 2 / (1 - (w.u : ℝ)) * w.C ≤ 0.033 := by have := (Rat.cast_le (K := ℝ)).2 f8; push_cast at this; exact this
  have g9 : (w.C : ℝ) * (2 / (1 - (w.u : ℝ)) / 24 + (1 + (2 / (1 - (w.u : ℝ)) - 1) * ((1 + w.l) / w.l)) / 8) * ((15 / 4) ^ 2) ^ 2 ≤ 2.46 := by
    have := (Rat.cast_le (K := ℝ)).2 f9; push_cast at this; exact this
  have m1 : mm r ≤ 2 / (1 - (w.u : ℝ)) := by
    rw [mm, pp, one_div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have m0 : 4 ≤ mm r := by
    rw [mm, pp, one_div_div, le_div_iff₀ (by linarith)]; linarith
  have hs : √(w.C : ℝ) ≤ s := by rw [← sqrt_sq g5]; exact sqrt_le_sqrt g6
  have l0 : (0 : ℝ) < w.l := by linarith
  have e1 : (mm r - 1) / et r ≤ (2 / (1 - (w.u : ℝ)) - 1) * ((1 + w.l) / w.l) := by
    have e : (mm r - 1) / et r = (mm r - 1) * ((1 + r) / r) := by
      have : 0 < 1 + r := by linarith
      have h : 1 - pp r = (1 + r) / 2 := by unfold pp; ring
      rw [et, h]; field_simp
    rw [e]
    refine mul_le_mul (by linarith) ?_ (div_nonneg (by linarith) (by linarith)) (by linarith)
    rw [div_le_div_iff₀ (by linarith) l0]; nlinarith
  have M0 : 0 ≤ 2 / (1 - (w.u : ℝ)) := by linarith
  generalize 2 / (1 - (w.u : ℝ)) = M at *
  refine ⟨h0, hu.trans g2, g3, g4, ?_, ?_, ?_⟩
  · refine le_trans ?_ g7; unfold Yo; gcongr
  · exact le_trans (by gcongr) g8
  · refine le_trans ?_ g9; unfold Yo; gcongr

/-! ## The theorem -/

/-- The estimates and the certificate. -/
structure Owed : Prop where
  pure : Pure
  mixed : Mixed
  large : Large
  draws : Draws
  signed : Signed
  scalar : Scalar
  arith : Arithmetic

theorem strict_bound (h1 : LevelOne) (hm : Mask) (hC : Cap2) (hS : SlopeD) (O : Owed) (hr : 1 / 2 ≤ r) (hr' : r ≤ 9 / 10) (ha : Strict a) : G r < stab r (sgn a) := by
  rcases hr.eq_or_lt with rfl | hr1
  · exact at_half h1 hm ha
  by_contra! hc
  have hk := h1 n a ha
  have x0 : 0 < nx a := k0_pos.trans_le hk
  have hB := BB_pos x0
  obtain ⟨w, hw, hl, hu⟩ := cover hr hr'
  obtain ⟨⟨x, hx, i1, i2, i3⟩, i4, i5⟩ := inside w hw
  have hB2 : BB a ≤ w.C := by
    have := hC x hx n a r hr1 (le_trans (by exact_mod_cast i1) hl) (hu.trans (by exact_mod_cast i2)) ⟨ha, hc⟩
    rw [i3] at this; exact this
  obtain ⟨W, hW, hW'⟩ := hS w hw r hl hu
  have h2 := square n a r W (by linarith) (by linarith) x0 fun n v hv h => hW n v hv (h.trans hB2)
  have hs : 0 < 2 * k0 * sig r := by have := k0_pos; have := sig_pos (r := r) (by linarith) (by linarith); positivity
  have hcB : nx a - k0 ≤ w.c * BB a := by
    have h7 := mul_lt_mul_of_pos_right hW' hB
    refine le_of_mul_le_mul_left ?_ hs; linarith
  have hD := dom_row hw hr1 hl hu
  have hA := O.arith w hw r hr1 hl hu
  obtain ⟨p1, p2, p3⟩ := O.pure
  obtain ⟨s1, s2, s3⟩ := O.signed
  obtain ⟨c1, c2, c3⟩ := O.scalar
  cases hup : w.up
  · have h635 : r ≤ 0.635 := hu.trans (by have := (Rat.cast_le (K := ℝ)).2 (i4 hup); push_cast at this; exact this)
    rw [hup] at hA
    have := low_contra hD h635 ha hc hk hB2 hcB p1 p3 O.mixed O.draws.1 s1 s3 c1 c3
    simp only [Bool.false_eq_true, ite_false] at hA; linarith
  · have h635 : 0.635 ≤ r := le_trans (by have := (Rat.cast_le (K := ℝ)).2 (i5 hup); push_cast at this; exact this) hl
    rw [hup] at hA
    have := high_contra hD h635 ha hc hk hB2 hcB hW hW'.le p2 p3 O.mixed O.large O.draws.2 s2 s3 c2 c3
    simp only [ite_true] at hA; linarith

/-- The theorem from its parts. -/
theorem band_of (h1 : LevelOne) (hm : Mask) (hC : Cap2) (hS : SlopeD) (O : Owed) : BandBound := by
  intro r hr0 hr1 n a s b hb
  obtain ⟨s', hs, he⟩ := threshold_shift a s b hb
  set c : Fin (n + 1) → ℝ := Fin.cons (-s') a with hc
  have hne : Strict c := fun x => by
    rw [hc, lin_lift]; split_ifs
    · exact sub_ne_zero.2 (hs _)
    · exact neg_ne_zero.2 (sub_ne_zero.2 (hs _))
  have h2 := strict_bound h1 hm hC hS O hr0 hr1 hne
  have h3 : sgn c = lift fun x => Real.sign (lin a x - s') := by
    funext x; rw [sgn, hc, lin_lift, lift]; split_ifs
    · rfl
    · rw [Real.sign_neg]
  rw [h3] at h2
  have h4 := h2.trans_le (stab_lift_le (by linarith) (by linarith) _)
  rw [← he] at h4
  exact h4
end
end Every.Band.Dual
