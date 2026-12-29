import Band.Chi.Sum
import Band.Chi.Tab

/-! # `ChiTab` -/
namespace Every.Band
open Real Finset Every.Band.Chi Every.Erasure.Wide MeasureTheory
noncomputable section
variable {r : ℝ}

/-- A comparison of rationals, read in the reals. -/

theorem Ts_le (n : ℕ) {x : ℚ} (hx : 0 ≤ x) : ((Ts n x : ℚ) : ℝ) ≤ exp x := by
  have h : ((Ts n x : ℚ) : ℝ) = ∑ k ∈ range n, (x : ℝ) ^ k / k.factorial := by
    induction n with
    | zero => simp [Ts]
    | succ n ih => rw [sum_range_succ, ← ih, Ts]; push_cast; rfl
  rw [h]; exact sum_le_exp_of_nonneg (by exact_mod_cast hx) n

theorem exp_row {n : ℕ} {x e : ℚ} {y : ℝ} (hx : 0 ≤ x) (hy : (x : ℝ) ≤ y) (h : 1 ≤ e * Ts n x) : exp (-y) ≤ e := by
  have h1 : (1 : ℝ) ≤ e * (Ts n x : ℚ) := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ (Ts n x : ℚ) := by
    have : 0 ≤ Ts n x := by
      clear h h1
      induction n with
      | zero => simp [Ts]
      | succ n ih => rw [Ts]; positivity
    exact_mod_cast this
  have e0 : (0 : ℝ) ≤ e := by by_contra hh; push Not at hh; nlinarith
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h1.trans (mul_le_mul_of_nonneg_left ((Ts_le n hx).trans (exp_le_exp.2 hy)) e0)

theorem Pq_cast (n : ℕ) (s : ℚ) : ((Pq n s : ℚ) : ℝ) = Pm n s := by
  induction n with
  | zero => simp [Pq, Pm]
  | succ n ih => rw [Pq, Pm, ← ih]; push_cast; rfl

theorem mid_row {p : MidRow} (h : p.ok) (h0 : 0 < r) (hr : r ≤ (p.u : ℝ) / 1000) :
    0 < (p.a : ℝ) ∧ r < 1 ∧ 1.5 * sig r ≤ p.a ∧ ∫ t in Set.Ioi 0, mid p.a t ≤ p.i := by
  obtain ⟨a0, u1, h2, h3⟩ := h
  have a0' : (0 : ℝ) < p.a := by exact_mod_cast a0
  have u1' : (p.u : ℝ) / 1000 < 1 := by rw [div_lt_one (by norm_num)]; exact_mod_cast u1
  have h2' : (2.25 : ℝ) * (p.u / 1000) ^ 2 ≤ p.a ^ 2 * (1 - (p.u / 1000 : ℝ) ^ 2) := (by have hh := (Rat.cast_le (K := ℝ)).2 h2; norm_num at hh ⊢; linarith)
  have h3' : (p.a : ℝ) ^ 5 * Pm 23 ((p.a : ℝ) ^ 2) ≤ p.i := by
    have := Pq_cast 23 (p.a ^ 2)
    push_cast at this
    rw [← this]; exact_mod_cast h3
  have r1 := hr.trans_lt u1'
  refine ⟨a0', r1, ?_, (mid_int a0' 11).2.trans h3'⟩
  have d : 0 < 1 - r ^ 2 := by nlinarith
  refine le_of_sq_le_sq ?_ a0'.le
  rw [sig, mul_pow, div_pow, sq_sqrt d.le, ← mul_div_assoc, div_le_iff₀ d]
  have k : r ^ 2 ≤ (p.u / 1000 : ℝ) ^ 2 := by gcongr
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left k 1) (sq_nonneg (p.a : ℝ))
  norm_num at h2' this k ⊢; linarith

theorem root_half : √(π / 2) ≤ 1.25332 := by
  rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]

theorem Kq_le : 2 / π ≤ 0.63662 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]

theorem row_bound {p : MidRow} {c X : ℕ} (hp : p.ok) (h : fits p c X) (h0 : 0 < r) (hr : r ≤ (p.u : ℝ) / 1000) :
    ChiBound r ((c : ℝ) / 10 ^ 5) ((X : ℝ) / 10 ^ 7) := by
  obtain ⟨k, hk, rfl, haR, hX⟩ := h
  obtain ⟨⟨C0, q0, R0, T0, V0⟩, ⟨hq, hR, hT, hV⟩, ⟨x1, y1, z1⟩, ⟨x2, y2, z2⟩, x3, y3, z3⟩ := caps_ok k hk
  obtain ⟨a0, r1, hs, hi⟩ := mid_row hp h0 hr
  have eC : ((k.c : ℝ)) / 10 ^ 5 = (k.C : ℝ) := by rw [CapRow.C]; push_cast; rfl
  rw [eC]
  have H : Cut (k.C : ℝ) k.q k.R k.T k.V := ⟨by exact_mod_cast C0, by exact_mod_cast q0, by exact_mod_cast R0, by exact_mod_cast T0, by exact_mod_cast V0,
    by exact_mod_cast hq, (by have hh := (Rat.cast_le (K := ℝ)).2 hR; norm_num at hh ⊢; linarith), (by have hh := (Rat.cast_le (K := ℝ)).2 hT; norm_num at hh ⊢; linarith), (by have hh := (Rat.cast_le (K := ℝ)).2 hV; norm_num at hh ⊢; linarith)⟩
  have E1 := exp_row (y := 0.33 * (k.R : ℝ) ^ 2) x1 (by have hh := (Rat.cast_le (K := ℝ)).2 y1; norm_num at hh ⊢; linarith) z1
  have E2 := exp_row (y := 0.156 * (k.T : ℝ) ^ 2) x2 (by have hh := (Rat.cast_le (K := ℝ)).2 y2; norm_num at hh ⊢; linarith) z2
  have E3 := exp_row (y := 1 / 2 * (k.V : ℝ) ^ 2) x3 (by have hh := (Rat.cast_le (K := ℝ)).2 y3; norm_num at hh ⊢; linarith) z3
  refine chi_of h0 r1 H hs (by exact_mod_cast haR) hi E1 E2 E3 ?_
  have hX' : ((Xv k.C k.q k.R k.T k.V p.a p.i k.e1 k.e2 k.e3 : ℚ) : ℝ) ≤ (X : ℝ) / 10 ^ 7 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hX
    push_cast at hh ⊢; exact hh
  refine le_trans ?_ hX'
  have i0 : (0 : ℝ) ≤ p.i := by
    refine le_trans (setIntegral_nonneg measurableSet_Ioi fun t _ => ?_) hi
    unfold mid; positivity
  have e1 := (exp_pos _).le.trans E1
  have e2 := (exp_pos _).le.trans E2
  have e3 := (exp_pos _).le.trans E3
  have C0' := H.C0
  have q0' := H.q0
  have R0' := H.R0
  have T0' := H.T0
  have V0' := H.V0
  have K4 : (2 / π) ^ 4 ≤ 0.16426 := (pow_le_pow_left₀ (by positivity) Kq_le 4).trans (by norm_num)
  have hr := root_half
  have s0 : 0 ≤ √(π / 2) := sqrt_nonneg _
  rw [Xv, Xr]; push_cast
  refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
  · exact Kq_le.trans (by norm_num)
  · generalize √(π / 2) = s at *
    generalize (2 / π) ^ 4 = k4 at *
    gcongr

/-- The mean of `χ` on every cell. -/
theorem chiTab : ChiTab := by
  intro z hz r hr
  obtain ⟨p, hp, hu, f0, f1, f2⟩ := cells_ok z hz
  have l0 : 0 < z.l := (by decide +kernel : ∀ z ∈ cells, 0 < z.l) z hz
  have h0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have hr' : r ≤ (p.u : ℝ) / 1000 := by rw [hu]; exact hr.2
  exact ⟨row_bound (mids_ok p hp) f0 h0 hr', row_bound (mids_ok p hp) f1 h0 hr', row_bound (mids_ok p hp) f2 h0 hr'⟩

end
end Every.Band
