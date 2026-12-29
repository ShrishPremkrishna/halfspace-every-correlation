import Band.Dual.Frame

/-! # (10.1) with (10.3), and (10.2) with (10.4), for a failure -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure OP
noncomputable section
variable {n : ℕ} {r : ℝ} {a v : Fin n → ℝ}

/-! ## `ρ` -/

structure Rho (r : ℝ) : Prop where
  h0 : 0 < hh r
  h1 : hh r ≤ 1
  hr : hh r * r = 2 * pp r
  sq : hh r ^ 2 = 4 * dd r * be r * rh r
  r0 : 0 ≤ rh r
  gap : 1 - rh r = Dl r * hden r
  den : 0 < hden r

theorem rho (P : Prm r) (h0 : 1 / 2 < r) : Rho r := by
  have r0 : 0 < r := by linarith
  have p0 : 0 < pp r := by linarith [P.p0]
  have hb := P.b0
  have hd := P.d0
  have q0 : 0 < 1 - pp r := by linarith [P.p1]
  have h2 : 0 < hh r := by unfold hh; positivity
  have rh0 : 0 ≤ rh r := by unfold rh; positivity
  have b2 : be r ^ 2 = 3 / 16 * ud r ^ 2 := by
    rw [be, div_pow, mul_pow, sq_sqrt (by norm_num)]; ring
  have k1 : rh r ^ 2 * (3 * (1 + Dl r) ^ 4) = (1 - Dl r) ^ 3 * (3 + Dl r) := by
    have u2 : ud r ^ 2 = 1 / (1 - pp r) := by rw [eq_div_iff q0.ne', P.ud2]
    have e : rh r ^ 2 = hh r ^ 4 * (1 - pp r) / (3 * pp r) := by
      rw [rh, div_pow, mul_pow, mul_pow, P.dsq, b2, u2]; field_simp; ring
    have e2 : pp r = (1 - r) / 2 := rfl
    rw [e, hh, Dl]; rw [e2] at p0 q0 ⊢
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring
  have D0 : 0 < Dl r := by unfold Dl; linarith
  have hden0 : 0 < hden r := by unfold hden; positivity
  refine ⟨h2, ?_, by unfold hh; field_simp, by unfold rh; field_simp, rh0, ?_, hden0⟩
  · unfold hh pp; rw [div_le_one r0]; linarith
  · have h4 : 1 + rh r ≠ 0 := by positivity
    have h5 : 1 + Dl r ≠ 0 := by positivity
    rw [hden, mul_div_assoc', eq_div_iff (by positivity)]
    linear_combination -(1 / 3) * k1

/-! ## The first degree -/

theorem Hr_one (v : Fin n → ℝ) (i : Fin n) : Hr v {i} = k0 * v i := by
  rw [Hr, ite_eq_left (by simp)]; simp

theorem Hr_ev (v : Fin n → ℝ) {S : Finset (Fin n)} (h : Even S.card) : Hr v S = 0 := ite_eq_right (Nat.not_odd_iff_even.2 h)

/-- `F = f - H`, `Q = g - H`. -/
def FF (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := coeff (sgn a) S - Hr (dir a) S
def Qf (r : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := gc r a S - Hr (dir a) S

theorem FQ_even (r : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) (h : Even S.card) : FF a S = 0 ∧ Qf r a S = 0 := by
  rw [FF, Qf, Hr_ev _ h, sgn_even a h, gc, cq_even (vis_opp a) ∅ h]; simp

theorem FF_one (hx : 0 < nx a) (i : Fin n) : FF a {i} = (nx a - k0) * dir a i := by
  rw [FF, Hr_one, dir]; field_simp

theorem first (P : Prm r) (hx : 0 < nx a) (hk : k0 ≤ nx a) : ∑ i, FF a {i} * Qf r a {i} ≤ 0 := by
  have hv := dir_unit hx
  have p0 : 0 < pp r := by linarith [P.p0]
  have h1 : yy (pp r) a (dir a) ≤ k0 := by linarith [yy_le (a := a) (v := dir a) p0.le (by linarith [P.p1]), del_nonneg P.p0 P.p1 hv]
  have e : ∑ i, FF a {i} * Qf r a {i} = (nx a - k0) * (yy (pp r) a (dir a) - k0) := by
    have k : ∀ i, FF a {i} * Qf r a {i} = (nx a - k0) * (dir a i * Q1 (pp r) a i) - (nx a - k0) * k0 * dir a i ^ 2 := fun i => by
      rw [FF_one hx, Qf, Hr_one, gc_one]; ring
    simp only [k]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← yy_eq, hv]; ring
  rw [e]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem ex_pure (r : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) :
    ex r v S ∅ = eb r v S + dd r ^ (S.card - 1) * Hr v S - 2 * be r * ((1 / 2) ^ (S.card - 1) * Hr v S) := by
  rw [ex, cq_sub, eb, es, es]; ring

/-! ## The lower part -/

theorem low_two (P : Prm r) (h0 : 1 / 2 < r) (h1 : r < 1) (ha : Strict a) (hf : stab r (sgn a) ≤ G r) (hk : k0 ≤ nx a) {n1 n3 ny nb X : ℝ}
    (n10 : 0 ≤ n1) (ny0 : 0 ≤ ny) (nb0 : 0 ≤ nb) (A1 : ∑ i, ea r (dir a) {i} ^ 2 ≤ n1 ^ 2)
    (A3 : ∑ S : Finset (Fin n) with 3 ≤ S.card, (1 / r) ^ (S.card - 1) * ea r (dir a) S ^ 2 ≤ n3 ^ 2)
    (Ay : ∑ S : Finset (Fin n) with 3 ≤ S.card, 2 ^ (S.card - 1) * (dd r ^ (S.card - 1) * ea r (dir a) S / r ^ (S.card - 1)) ^ 2 ≤ ny ^ 2)
    (Bb : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * eb r (dir a) S ^ 2 ≤ nb ^ 2)
    (hX : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r (dir a) S T ^ 2 ≤ X) :
    0 ≤ (Lz (dd r) (dir a) - dd r * Lz r (dir a) - be r * Lz (1 / 2) (dir a)) + (-xo (dd r) (dir a) + 2 * dd r * xo r (dir a)) +
      (-xs (pp r) (dd r) (dir a) + 2 * be r * xs (pp r) (1 / 2) (dir a)) + (-∑ S, Hr (dir a) S * ea r (dir a) S) + (-∑ S, Hr (dir a) S * eb r (dir a) S) +
      ((nx a - k0) * n1 + n3 ^ 2 / (4 * dd r) + (nb + ny / (2 * dd r)) ^ 2 / (4 * be r * (1 - rh r))) + X / (4 * be r) := by
  have r0 : 0 < r := by linarith
  have hx := k0_pos.trans_le hk
  have R := rho P h0
  set v := dir a with hv
  have p1 := one_peres P ha hf
  have p2 := mul_le_mul_of_nonneg_left (one_stab r0 hf) P.d0.le
  have p3 := part_M P r0 h1 a v hX
  have p4 := tan_A r a v
  have m1 := mean_A P.d0 P.dr h1 (by rw [P.al, P.uzd]) v
  have m2 := mean_M (pp r) P.d0 P.d1 (by norm_num) (by rw [P.bt, P.uzd]) v
  have hgap : rh r < 1 := by have := R.gap; have := mul_pos (show 0 < Dl r by unfold Dl; linarith) R.den; linarith
  have alg := low_sq (F := FF a) (Q := Qf r a) (a := ea r v) (b := eb r v) (v := v) (X := nx a - k0) (d := dd r) r0 P.d0 P.b0 R.r0 hgap R.h0.le R.h1
    (by rw [P.dsq, R.hr]; ring) R.sq (FQ_even r a) (FF_one hx) (by linarith) (dir_unit hx) (first P hx hk) n10 ny0 nb0 A1 A3 Ay Bb
  have e : ∑ S : Finset (Fin n), (dd r ^ (S.card - 1) * FF a S * Qf r a S - dd r * r ^ (S.card - 1) * FF a S ^ 2 - be r * (1 / 2) ^ (S.card - 1) * Qf r a S ^ 2 -
      ea r v S * FF a S - eb r v S * Qf r a S) =
      ∑ S : Finset (Fin n), dd r ^ (S.card - 1) * coeff (sgn a) S * gc r a S - dd r * ∑ S : Finset (Fin n), r ^ (S.card - 1) * coeff (sgn a) S ^ 2 -
      ∑ S : Finset (Fin n), (be r * (1 / 2) ^ (S.card - 1) * gc r a S ^ 2 + ex r v S ∅ * gc r a S) -
      ∑ S : Finset (Fin n), (coeff (ho (dd r) v) S - 2 * dd r * coeff (ho r v) S) * coeff (sgn a) S +
      ∑ S, Hr v S * ea r v S + ∑ S, Hr v S * eb r v S + ∑ S : Finset (Fin n), dd r ^ (S.card - 1) * Hr v S ^ 2 -
      dd r * ∑ S : Finset (Fin n), r ^ (S.card - 1) * Hr v S ^ 2 - be r * ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * Hr v S ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [ex_pure, FF, Qf, ← hv]; unfold ea eo; ring
  rw [e] at alg
  unfold Lz
  linarith

/-! ## The upper part -/

/-- The bound of `E f h_d(U)`. -/
theorem upper_U (P : Prm r) (h0 : 0 < r) (h1 : r < 1) (hf : stab r (sgn a) ≤ G r) (v : Fin n → ℝ) {W : ℝ}
    (hW : DD r v - G r + 2 * ((Ex fun x => chi r (lin v x)) - chiN r) ≤ W) :
    ∑ S : Finset (Fin n), coeff (ho (dd r) v) S * coeff (sgn a) S ≤ Jz (dd r) - xo (dd r) v + dd r * (W / r) -
      dd r * ∑ S : Finset (Fin n), r ^ (S.card - 1) * (coeff (sgn a) S - coeff (ho r v) S / r ^ (S.card - 1)) ^ 2 := by
  have p4 := tan_A r a v
  have m1 := mean_A P.d0 P.dr h1 (by rw [P.al, P.uzd]) v
  have p2 := one_stab h0 hf
  have e1 : DD r v = r * ∑ S : Finset (Fin n), coeff (ho r v) S ^ 2 / r ^ (S.card - 1) := by
    rw [DD, mul_sum]; refine sum_congr rfl fun S _ => ?_
    have c1 : coeff (ho r v) S = coeff (fun x => psi (ell r) (lin v x)) S / r := by
      simp only [coeff, ho, hz]; rw [← Ex_div]; exact Ex_congr fun x => by ring
    have hr : r ≠ 0 := h0.ne'
    rcases Nat.even_or_odd S.card with h | h
    · rw [c1, coeff_odd (fun x => by rw [lin_opp, psi_neg]) h]; simp
    · rw [c1, pow_card _ h.pos, one_div, inv_pow]; field_simp
  have e2 : 2 * ∑ S : Finset (Fin n), coeff (ho r v) S * coeff (sgn a) S = ∑ S : Finset (Fin n), r ^ (S.card - 1) * coeff (sgn a) S ^ 2 +
      ∑ S : Finset (Fin n), coeff (ho r v) S ^ 2 / r ^ (S.card - 1) - ∑ S : Finset (Fin n), r ^ (S.card - 1) * (coeff (sgn a) S - coeff (ho r v) S / r ^ (S.card - 1)) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun S _ => ?_
    have : r ^ (S.card - 1) ≠ 0 := (pow_pos h0 _).ne'
    field_simp; ring
  have e3 : ∑ S : Finset (Fin n), (coeff (ho (dd r) v) S - 2 * dd r * coeff (ho r v) S) * coeff (sgn a) S =
      ∑ S : Finset (Fin n), coeff (ho (dd r) v) S * coeff (sgn a) S - dd r * (2 * ∑ S : Finset (Fin n), coeff (ho r v) S * coeff (sgn a) S) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
  rw [e3, e2] at p4
  rw [e1] at hW
  set A := ∑ S : Finset (Fin n), coeff (ho r v) S ^ 2 / r ^ (S.card - 1)
  have h3 : A ≤ Jz r - 2 * xo r v + W / r := by
    have h4 : r * A ≤ G r - 2 * ((Ex fun x => chi r (lin v x)) - chiN r) + W := by linarith
    have h5 : A ≤ (G r - 2 * ((Ex fun x => chi r (lin v x)) - chiN r) + W) / r := by rw [le_div_iff₀ h0]; linarith
    refine h5.trans (le_of_eq ?_); rw [Jz, xo]; ring
  have h6 := mul_le_mul_of_nonneg_left (add_le_add p2 h3) P.d0.le
  linarith

theorem high_two (P : Prm r) (h0 : 1 / 2 < r) (h1 : r < 1) (ha : Strict a) (hf : stab r (sgn a) ≤ G r) (hk : k0 ≤ nx a) {n1 e w q X W : ℝ}
    (hW : DD r (dir a) - G r + 2 * ((Ex fun x => chi r (lin (dir a) x)) - chiN r) ≤ W) (n10 : 0 ≤ n1) (e0 : 0 ≤ e) (w0 : 0 ≤ w) (q0 : 0 ≤ q)
    (A1 : ∑ i, eo (dd r) (dir a) {i} ^ 2 ≤ n1 ^ 2)
    (Ae : ∑ S : Finset (Fin n) with 3 ≤ S.card, (1 / (2 * pp r)) ^ (S.card - 1) * eo (dd r) (dir a) S ^ 2 ≤ e ^ 2)
    (Zw : ∑ S : Finset (Fin n) with 3 ≤ S.card, (2 * pp r) ^ (S.card - 1) * (eo r (dir a) S / r ^ (S.card - 1)) ^ 2 ≤ w ^ 2)
    (Bb : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * eb r (dir a) S ^ 2 ≤ q ^ 2)
    (hX : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r (dir a) S T ^ 2 ≤ X) :
    0 ≤ (Lz (dd r) (dir a) - be r * Lz (1 / 2) (dir a)) + (-xo (dd r) (dir a) + dd r * (W / r)) +
      (-xs (pp r) (dd r) (dir a) + 2 * be r * xs (pp r) (1 / 2) (dir a)) + (-∑ S, Hr (dir a) S * eo (dd r) (dir a) S) + (-∑ S, Hr (dir a) S * eb r (dir a) S) +
      ((nx a - k0) * n1 + e * w + (w + q) ^ 2 / (4 * be r) + hh r ^ 2 * (e + (w + q) / (2 * be r)) ^ 2 / (4 * dd r - hh r ^ 2 / be r)) + X / (4 * be r) := by
  have r0 : 0 < r := by linarith
  have hx := k0_pos.trans_le hk
  have R := rho P h0
  have hb := P.b0
  set v := dir a with hv
  have p1 := one_peres P ha hf
  have p3 := part_M P r0 h1 a v hX
  have p4 := upper_U P r0 h1 hf v hW
  have m2 := mean_M (pp r) P.d0 P.d1 (by norm_num) (by rw [P.bt, P.uzd]) v
  have hl : 0 < 4 * dd r - hh r ^ 2 / be r := by
    have h2 := mul_pos (show 0 < Dl r by unfold Dl; linarith) R.den
    rw [← R.gap] at h2
    have e2 : hh r ^ 2 / be r = 4 * dd r * rh r := by rw [R.sq]; field_simp
    rw [e2]; have := mul_pos P.d0 h2; linarith
  rw [← R.hr] at Ae Zw
  have alg := high_sq (F := FF a) (Q := Qf r a) (W := fun S => coeff (sgn a) S - coeff (ho r v) S / r ^ (S.card - 1)) (Z := fun S => eo r v S / r ^ (S.card - 1))
    (a := eo (dd r) v) (b := eb r v) (v := v) (X := nx a - k0) (d := dd r) r0 P.d0 hb R.h0 R.h1 (by rw [P.dsq, R.hr]; ring) hl (FQ_even r a) (FF_one hx) (by linarith)
    (dir_unit hx) (first P hx hk) (fun S => by
      have : r ^ (S.card - 1) ≠ 0 := (pow_pos r0 _).ne'
      simp only [FF, eo]; rw [← hv]; field_simp; ring) n10 e0 w0 q0 A1 Ae Zw Bb
  have e : ∑ S : Finset (Fin n), (dd r ^ (S.card - 1) * FF a S * Qf r a S - be r * (1 / 2) ^ (S.card - 1) * Qf r a S ^ 2 -
      eo (dd r) v S * FF a S - eb r v S * Qf r a S) =
      ∑ S : Finset (Fin n), dd r ^ (S.card - 1) * coeff (sgn a) S * gc r a S -
      ∑ S : Finset (Fin n), (be r * (1 / 2) ^ (S.card - 1) * gc r a S ^ 2 + ex r v S ∅ * gc r a S) -
      ∑ S : Finset (Fin n), coeff (ho (dd r) v) S * coeff (sgn a) S +
      ∑ S, Hr v S * eo (dd r) v S + ∑ S, Hr v S * eb r v S + ∑ S : Finset (Fin n), dd r ^ (S.card - 1) * Hr v S ^ 2 -
      be r * ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * Hr v S ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [ex_pure, FF, Qf, ← hv]; unfold eo; ring
  rw [e] at alg
  unfold Lz
  linarith
end
end Every.Band.Dual
