import Band.Main
import Below.Tilt.One
import Wide.StarMajor

/-! # Statements in the form of the paper: the characteristic function above the Gaussian, Theorem 8.1 and Proposition 9.1 in the rows of Table 2 -/
namespace Every.Band.Paper
open Real Finset Noise Every.Erasure OP Wide MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {p r : ℝ}

/-! ## Section 2.2 -/

/-- `3 sin u < u (2 + cos u)` for `u > 0`. -/
theorem cusa_lt {u : ℝ} (hu : 0 < u) : 3 * sin u < u * (2 + cos u) := by
  rcases le_or_gt u 3 with h | h
  · have h1 := Dual.Lrg.sin_up hu.le
    have h2 := mul_le_mul_of_nonneg_left (cos_lower6 u) hu.le
    have h3 : 0 < u ^ 5 * (12 - u ^ 2) := mul_pos (pow_pos hu 5) (by nlinarith)
    nlinarith
  · nlinarith [sin_le_one u, neg_one_le_cos u]

/-- One coordinate, `p ≤ 1/3`. -/
theorem gauss_lt (h0 : 0 < p) (h1 : p ≤ 1 / 3) {z : ℝ} (hz : z ≠ 0) : exp (-(p * z ^ 2 / 2)) < 1 - p * (1 - cos z) := by
  wlog hp : 0 < z generalizing z
  · have := this (neg_ne_zero.2 hz) (by rcases lt_or_gt_of_ne hz with h | h <;> [linarith; exact absurd h hp])
    rwa [neg_sq, cos_neg] at this
  have hd : ∀ x, HasDerivAt (fun x => exp (p * x ^ 2 / 2) * (1 - p * (1 - cos x))) (p * exp (p * x ^ 2 / 2) * (x * (1 - p * (1 - cos x)) - sin x)) x := fun x => by
    have a := (((hasDerivAt_pow 2 x).const_mul p).div_const 2).exp
    have b := (((hasDerivAt_cos x).const_sub 1).const_mul p).const_sub 1
    refine (a.mul b).congr_deriv ?_
    push_cast; ring
  have hm : StrictMonoOn (fun x => exp (p * x ^ 2 / 2) * (1 - p * (1 - cos x))) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => by
      rw [interior_Ici] at hx
      have hx : 0 < x := hx
      rw [(hd x).deriv]
      refine mul_pos (by positivity) ?_
      have c := cusa_lt hx
      have w : 0 ≤ x * (1 - cos x) := mul_nonneg hx.le (by linarith [cos_le_one x])
      nlinarith
  have k := hm Set.self_mem_Ici (Set.mem_Ici.2 hp.le) hp
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, cos_zero, sub_self, sub_zero, one_mul] at k
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  linarith

/-- `Ψ > N`. -/
theorem phi_gt (h0 : 0 < p) (h1 : p ≤ 1 / 3) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 < t) : exp (-t ^ 2 / 2) < OP.phi p v t := by
  rcases gauss_split (p := p) hv t with h | h
  · obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, v i ≠ 0 := by
      by_contra! hc
      rw [sum_eq_zero fun i hi => by rw [hc i hi]; norm_num] at hv; norm_num at hv
    have e : ∀ u, exp (-(p * u ^ 2 / 2)) ≤ 1 - p * (1 - cos u) := fun u => by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (gauss_lt h0 h1 hu).le
    rw [h]; refine prod_lt_prod₀ (fun _ _ => exp_pos _) (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
    · rw [sub_self, add_zero]; exact e _
    · rw [sub_self, add_zero]; exact gauss_lt h0 h1 (div_ne_zero (mul_ne_zero ht.ne' hi) (sqrt_pos.2 h0).ne')
  · linarith

/-- `E |V| < κ`, so `x' < κ`, for `0 < p ≤ 1/3`. -/
theorem mean_lt (h0 : 0 < p) (h1 : p ≤ 1 / 3) (hv : ∑ i, v i ^ 2 = 1) (a : Fin n → ℝ) : yy p a v < k0 := by
  have k := yy_le (a := a) (v := v) h0.le (by linarith : p ≤ 1)
  obtain ⟨i, e⟩ := del_int p v
  have : 0 < del p v := by
    rw [e]; refine mul_pos (by positivity) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => div_nonneg (sub_nonneg.2 (phi_gt h0 h1 hv (Set.mem_Ioi.1 ht)).le) (sq_nonneg t))) i]
    have s : Set.Ioi (0 : ℝ) ⊆ (Function.support fun t : ℝ => (OP.phi p v t - exp (-t ^ 2 / 2)) / t ^ 2) ∩ Set.Ioi 0 := fun t (ht : 0 < t) =>
      ⟨(div_pos (sub_pos.2 (phi_gt h0 h1 hv ht)) (pow_pos ht 2)).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono s)
  linarith

/-! ## Section 5.1: the multiplier and the function in Vaaler's Theorem 6 -/

theorem kk_vaaler {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : kk (π * t) = (π * t * (1 - t) * (cos (π * t) / sin (π * t)) + t) / sinc (π * t) := by
  have hs : sin (π * t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  have hp : π * t ≠ 0 := by positivity
  rw [kk, sinc_of_ne_zero hp]; have := pi_ne_zero; field_simp; ring

/-! ## Table 2, Theorem 8.1 and Proposition 9.1 -/

/-- A row of Table 2: ends (1/1000), `C_j` (1/10^5), `R_j` and `c` (1/10^6). -/
structure TRow where
  l : ℕ
  u : ℕ
  C0 : ℕ
  C1 : ℕ
  C2 : ℕ
  R0 : ℕ
  R1 : ℕ
  R2 : ℕ
  c : ℕ
def table : List TRow := [⟨500, 600, 500, 500, 500, 8170, 8170, 8170, 7475⟩, ⟨600, 650, 1000, 480, 400, 16944, 10576, 9490, 7671⟩,
  ⟨650, 707, 1100, 480, 400, 24807, 14482, 12998, 9220⟩, ⟨707, 750, 1500, 480, 400, 42538, 19560, 17561, 11121⟩,
  ⟨750, 800, 2100, 480, 300, 81978, 27006, 20526, 11370⟩, ⟨800, 830, 2400, 450, 245, 136918, 34677, 24449, 12258⟩,
  ⟨830, 850, 2500, 390, 205, 183424, 36985, 25660, 12057⟩, ⟨850, 875, 2600, 330, 165, 293144, 41646, 28197, 12086⟩,
  ⟨875, 890, 2600, 280, 130, 399634, 44141, 28794, 11546⟩, ⟨890, 900, 2600, 250, 110, 511643, 46437, 29481, 11242⟩]
def TRow.cs (w : TRow) : List Cell := cells.filter fun z => decide (w.l ≤ z.l) && decide (z.u ≤ w.u)
theorem table_ok : table.all (fun w => cov w.l w.u w.cs && decide (w.l < w.u) && w.cs.all fun z =>
    decide (z.c0 = w.C0) && decide (z.c1 = w.C1) && decide (z.c2 = w.C2) && decide (z.R0 ≤ 10 * w.R0) && decide (z.R1 ≤ 10 * w.R1) && decide (z.R2 ≤ 10 * w.R2)) = true := by
  decide +kernel

theorem polar_up {C R R' : ℝ} (h : Polar r C R) (hR : R ≤ R') : Polar r C R' := fun n v hv hB =>
  (h n v hv hB).trans (by have := mul_le_mul_of_nonneg_right hR (B4_nonneg v); linarith)

/-- **Theorem 8.1.** `JJ r` is `r n_r / 6` (`JJ_nz`). -/
theorem inverse {w : TRow} (hw : w ∈ table) (hl : (w.l : ℝ) / 1000 ≤ r) (hu : r ≤ (w.u : ℝ) / 1000) :
    Polar r (w.C0 / 10 ^ 5) (w.R0 / 10 ^ 6) ∧ Polar r (w.C1 / 10 ^ 5) (w.R1 / 10 ^ 6) ∧ Polar r (w.C2 / 10 ^ 5) (w.R2 / 10 ^ 6) := by
  have t := List.all_eq_true.1 table_ok w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨t1, t2⟩, t3⟩ := t
  obtain ⟨z, hz, hr⟩ := cov_find _ _ t1 t2 r hl hu
  have t4 := List.all_eq_true.1 t3 z hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t4
  obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, b0⟩, b1⟩, b2⟩ := t4
  obtain ⟨q0, q1, q2⟩ := polarTab z (List.mem_of_mem_filter hz) r hr
  rw [e0] at q0; rw [e1] at q1; rw [e2] at q2
  have up : ∀ {a b : ℕ}, a ≤ 10 * b → (a : ℝ) / 10 ^ 7 ≤ b / 10 ^ 6 := fun {a b} h => by
    have : (a : ℝ) ≤ 10 * b := by exact_mod_cast h
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  exact ⟨polar_up q0 (up b0), polar_up q1 (up b1), polar_up q2 (up b2)⟩

theorem JJ_nz (r : ℝ) : JJ r = r * Dual.nz r / 6 := by
  rw [JJ, sig, Dual.nz, Dual.uz, Dual.Ko]; ring

/-- The rows of the slopes that lie in a row of the table. -/
theorem slopes_ok : table.all (fun w => Dual.drows.any fun d => decide (d.l = (w.l : ℚ) / 1000) && decide (d.C = (w.C2 : ℚ) / 10 ^ 5) && decide (d.c = (w.c : ℚ) / 10 ^ 6) &&
    (decide (d.u = (w.u : ℚ) / 1000) || Dual.drows.any fun e => decide (e.l = d.u) && decide (e.u = (w.u : ℚ) / 1000) && decide (e.C = d.C) && decide (e.c = d.c))) = true := by
  decide +kernel
theorem caps_ok : table.all (fun w => rows.any fun d => decide (d.l = (w.l : ℚ) / 1000) && decide (d.u = (w.u : ℚ) / 1000) && decide (d.C2 = (w.C2 : ℚ) / 10 ^ 5)) = true := by
  decide +kernel

theorem joint_row {w : TRow} (hw : w ∈ table) (hl : (w.l : ℝ) / 1000 ≤ r) (hu : r ≤ (w.u : ℝ) / 1000) :
    ∃ W, Joint r ((w.C2 : ℝ) / 10 ^ 5) W ∧ W < 2 * k0 * sig r * ((w.c : ℝ) / 10 ^ 6) := by
  obtain ⟨d, hd, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 slopes_ok w hw)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
  have c1 : (d.C : ℝ) = (w.C2 : ℝ) / 10 ^ 5 := by rw [t2]; push_cast; ring
  have c2 : (d.c : ℝ) = (w.c : ℝ) / 10 ^ 6 := by rw [t3]; push_cast; ring
  have c3 : (d.l : ℝ) ≤ r := by rw [t1]; push_cast; exact hl
  rw [← c1, ← c2]
  rcases t4 with t4 | t4
  · exact slope_all d hd r c3 (by rw [t4]; push_cast; exact hu)
  · obtain ⟨e, he, t5⟩ := List.any_eq_true.1 t4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t5
    obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := t5
    rcases le_total r d.u with h | h
    · exact slope_all d hd r c3 h
    · rw [← s3, ← s4]; exact slope_all e he r (by rw [s1]; exact h) (by rw [s2]; push_cast; exact hu)

/-- **Proposition 9.1.** `D_r = r ‖h_r(U)‖²` with the weights `r^(1-j)`, and `2 κ σ_r / r = 2 κ u_r`. -/
theorem fourth (h1 : LevelOne) {w : TRow} (hw : w ∈ table) (hr : 1 / 2 < r) (hl : (w.l : ℝ) / 1000 ≤ r) (hu : r ≤ (w.u : ℝ) / 1000) {a : Fin n → ℝ} (ha : Failure r a) :
    BB a ≤ (w.C2 : ℝ) / 10 ^ 5 ∧ nx a < k0 + (w.c : ℝ) / 10 ^ 6 * BB a ∧
      DD r (dir a) / r - Dual.Jz r + 2 * Dual.xo r (dir a) ≤ 2 * k0 * Dual.uz r * ((w.c : ℝ) / 10 ^ 6) * BB a := by
  obtain ⟨d, hd, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 caps_ok w hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨t1, t2⟩, t3⟩ := t
  have hB : BB a ≤ (w.C2 : ℝ) / 10 ^ 5 := by
    have := cap2_of h1 d hd n a r hr (by rw [t1]; push_cast; exact hl) (by rw [t2]; push_cast; exact hu) ha
    rw [t3] at this; push_cast at this; exact this
  have u9 : (w.u : ℝ) ≤ 900 := by
    have : ∀ w ∈ table, w.u ≤ 900 := by decide
    exact_mod_cast this w hw
  have r1 : r < 1 := by linarith
  have r0 : 0 < r := by linarith
  have x0 : 0 < nx a := k0_pos.trans_le (h1 n a ha.1)
  have B0 := BB_pos x0
  obtain ⟨W, hW, hc⟩ := joint_row hw hl hu
  have hc' := mul_lt_mul_of_pos_right hc B0
  have s0 : 0 < 2 * k0 * sig r := mul_pos (mul_pos two_pos k0_pos) (sig_pos r0 r1)
  refine ⟨hB, ?_, ?_⟩
  · have q := square n a r W r0 r1 x0 fun n v hv h => hW n v hv (h.trans hB)
    have f := ha.2
    by_contra! hx
    have : 2 * k0 * sig r * ((w.c : ℝ) / 10 ^ 6 * BB a) ≤ 2 * k0 * sig r * (nx a - k0) := mul_le_mul_of_nonneg_left (by linarith) s0.le
    linarith
  · have q := hW n (dir a) (dir_unit x0) hB
    have e : DD r (dir a) / r - Dual.Jz r + 2 * Dual.xo r (dir a) = (DD r (dir a) - Erasure.G r + 2 * ((Ex fun x => chi r (lin (dir a) x)) - chiN r)) / r := by
      rw [Dual.Jz, Dual.xo]; ring
    have e2 : 2 * k0 * Dual.uz r * ((w.c : ℝ) / 10 ^ 6) * BB a = 2 * k0 * sig r * ((w.c : ℝ) / 10 ^ 6) * BB a / r := by
      rw [Dual.sig_uz]; field_simp
    rw [e, e2]; exact div_le_div_of_nonneg_right (q.trans hc'.le) r0.le

end
end Every.Band.Paper
