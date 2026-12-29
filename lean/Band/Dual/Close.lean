import Band.Dual.Two

/-! # The contradiction: `gapL` and `gapH` are what is left per `B Δ` -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure OP
noncomputable section
variable {n : ℕ} {r C c : ℝ} {a v : Fin n → ℝ}

/-! ## Signs of the norms -/

theorem tlP_nonneg {z p L h D q s : ℝ} (hz : 0 < z) (hp : 0 < p) (hL : 0 ≤ L) (hh : 0 ≤ h) (hD : 0 < D) (hs : 0 ≤ s) (hq : q < 1 / z ^ 2) : 0 ≤ tlP z p L h D q s := by
  have hA : 0 < 1 / z ^ 2 - q := by linarith
  have hY : 0 < Yo := by unfold Yo; positivity
  have hK : 0 < Ko := by unfold Ko; positivity
  unfold tlP; simp only []
  refine div_nonneg (mul_nonneg (by positivity) (le_min ?_ ?_)) (by positivity) <;> positivity

theorem tl1_nonneg {z q s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) (hq : q < 1 / z ^ 2) : 0 ≤ (oneM z).tl q s := by
  have hA : 0 < 1 / z ^ 2 - q := by linarith
  have hY : 0 < Yo := by unfold Yo; positivity
  have hK : 0 < Ko := by unfold Ko; positivity
  change 0 ≤ 2 * Ko * (1 / z * exp (-(1 / z ^ 2 - q) * Yo / 2) / (1 / z ^ 2 - q)) / (Yo * s); positivity

theorem tlA (P : Prm r) (h0 : 1 / 2 < r) {q s : ℝ} (hs : 0 ≤ s) (hq : q < 1 / r ^ 2) : 0 ≤ (pA r).tl q s :=
  tlP_nonneg (by linarith) (by linarith [P.p0]) (by linarith [P.d0]) (by linarith) (by unfold Dl; linarith) hs hq
theorem tlT (P : Prm r) (h0 : 1 / 2 < r) {q s : ℝ} (hs : 0 ≤ s) (hq : q < 4) : 0 ≤ (pT r).tl q s :=
  tlP_nonneg (by norm_num) (by linarith [P.p0]) (by linarith [P.b0]) (by norm_num) (by unfold Dl; linarith) hs (by norm_num; exact hq)

/-! ## The signed terms cancel: Proposition 10.4 -/

theorem cancel (P : Prm r) : mm r * (cz (dd r) - 2 * be r * cz (1 / 2)) - (cz (dd r) - 2 * be r * cz (1 / 2)) = -(Ko * ud r * mm r / 6 * Dl r) := by
  have p0 : 0 < pp r := by linarith [P.p0]
  have q0 : 0 < 1 - pp r := by linarith [P.p1]
  have hh : uz (1 / 2) ^ 2 = 4 / 3 := by have := uz_sq (z := 1 / 2) (by norm_num) (by norm_num); linarith
  have u2 : ud r ^ 2 = 1 / (1 - pp r) := by rw [eq_div_iff q0.ne', P.ud2]
  have e1 : cz (dd r) = Ko * pp r * ud r * (1 / (1 - pp r)) / 2 := by rw [cz, P.dsq, P.uzd, ← u2]; ring
  have e2 : 2 * be r * cz (1 / 2) = Ko * ud r / 6 := by
    rw [cz, ← P.bt]; linear_combination (Ko * be r * uz (1 / 2) / 4) * hh
  have e3 : Dl r = 1 - 4 * pp r := by unfold Dl pp; ring
  rw [e1, e2, mm, e3]; field_simp; ring

/-- `D ≤ √C B`. -/
theorem D6_cap (hB : B4 v ≤ C) : D6 v ≤ √C * B4 v := by
  rw [D6, B4, mul_sum]; refine sum_le_sum fun i _ => ?_
  have h1 : v i ^ 4 ≤ C := (single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)).trans hB
  have h2 : v i ^ 2 ≤ √C := le_sqrt_of_sq_le (by rw [← pow_mul]; exact h1)
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ v i ^ 4 by positivity)]

/-- A bound per `√B`, squared. -/
theorem sq_root {B : ℝ} (hB : 0 ≤ B) (N : ℝ) : N ^ 2 * B = (N * √B) ^ 2 := by rw [mul_pow, sq_sqrt hB]

/-- What both parts use of the sparse cube. -/
theorem tSum (hD : Dom r C) (hv : Small C v) (hM : Mixed) (hT : SignedT) (hS : ScalarT) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r v S T ^ 2 ≤
      (Dl r * nX r C) ^ 2 * B4 v) ∧
    (-xs (pp r) (dd r) v + 2 * be r * xs (pp r) (1 / 2) v) + (-∑ S, Hr v S * eb r v S) ≤
      (mm r - 3) / 4 * (cz (dd r) - 2 * be r * cz (1 / 2)) * B4 v + Dl r * (sT r C + gT r C) * B4 v :=
  ⟨hM n v r C hD hv, by linarith [hT n v r C hD hv, hS n v r C hD hv]⟩

/-! ## The lower part -/

theorem low_contra (hD : Dom r C) (hr : r ≤ 0.635) (ha : Strict a) (hf : stab r (sgn a) ≤ G r) (hk : k0 ≤ nx a) (hC : BB a ≤ C) (hc : nx a - k0 ≤ c * BB a)
    (h1 : PureA) (h2 : PureT) (h3 : Mixed) (h4 : DrawsA) (h5 : SignedA) (h6 : SignedT) (h7 : ScalarA) (h8 : ScalarT) : gapL r C c ≤ 0 := by
  have h0 := hD.lo
  have r0 : 0 < r := by linarith
  have P := prm h0.le hD.hi
  have R := rho P h0
  have hx := k0_pos.trans_le hk
  have hB : 0 < BB a := BB_pos hx
  have hv : Small C (dir a) := ⟨dir_unit hx, hC⟩
  have D0 : 0 < Dl r := by unfold Dl; linarith
  have hb := P.b0
  have hd := P.d0
  have p0 : 0 < pp r := by linarith [P.p0]
  set B := BB a with hBd
  have eB : B4 (dir a) = B := rfl
  have s0 : 0 < √B := sqrt_pos.2 hB
  have sC : √B ≤ √C := sqrt_le_sqrt hC
  have ssq : √B ^ 2 = B := sq_sqrt hB.le
  have hr1 : 1 ≤ 1 / r := by rw [le_div_iff₀ r0]; linarith
  have hr2 : 1 / r < 1 / r ^ 2 := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  set t := 2 * pp r / r ^ 2 with ht
  have t0 : 0 < t := by positivity
  have hq : max 1 t ≤ 1 / r := max_le hr1 (by rw [ht, div_le_div_iff₀ (by positivity) r0]; unfold pp; nlinarith)
  obtain ⟨a3, a1⟩ := h1 n (dir a) r C (1 / r) hD hr hv hr1 le_rfl
  obtain ⟨a2, -⟩ := h1 n (dir a) r C (max 1 t) hD hr hv (le_max_left _ _) hq
  obtain ⟨m1, m2⟩ := tSum hD hv h3 h6 h8
  have b1 := h2 n (dir a) r C hD hv
  rw [eB] at a1 a2 a3 b1 m1 m2
  have N1 : 0 ≤ nO1 (pA r) C (1 / r) := add_nonneg (sqrt_nonneg _) (tlA P h0 (sqrt_nonneg _) hr2)
  have NY0 : 0 ≤ nO (pA r) C (max 1 t) := add_nonneg (sqrt_nonneg _) (tlA P h0 (sqrt_nonneg _) (hq.trans_lt hr2))
  have NS : 0 ≤ nS (pT r) (mm r) C 2 := add_nonneg (sqrt_nonneg _) (tlT P h0 (sqrt_nonneg _) (by norm_num))
  have mu0 : 0 ≤ min 1 t := le_min zero_le_one t0.le
  have hNY : nY r C = nO (pA r) C (max 1 t) * min 1 t := rfl
  have Ay : ∑ S : Finset (Fin n) with 3 ≤ S.card, 2 ^ (S.card - 1) * (dd r ^ (S.card - 1) * ea r (dir a) S / r ^ (S.card - 1)) ^ 2 ≤ (Dl r * nY r C * √B) ^ 2 := by
    have e1 : (Dl r * nY r C * √B) ^ 2 = min 1 t ^ 2 * ((Dl r * nO (pA r) C (max 1 t)) ^ 2 * B) := by rw [hNY, mul_pow, ssq]; ring
    rw [e1]; refine le_trans ?_ (mul_le_mul_of_nonneg_left a2 (sq_nonneg _))
    rw [mul_sum]; refine sum_le_sum fun S hS => ?_
    have hS' : 3 ≤ S.card := (mem_filter.1 hS).2
    have e2 : 2 ^ (S.card - 1) * (dd r ^ (S.card - 1) * ea r (dir a) S / r ^ (S.card - 1)) ^ 2 = t ^ (S.card - 1) * ea r (dir a) S ^ 2 := by
      have k1 : (dd r ^ (S.card - 1)) ^ 2 = pp r ^ (S.card - 1) := by rw [← P.dsq]; ring
      have k2 : t ^ (S.card - 1) = 2 ^ (S.card - 1) * pp r ^ (S.card - 1) / (r ^ (S.card - 1)) ^ 2 := by rw [ht, div_pow, mul_pow]; congr 1; ring
      rw [div_pow, mul_pow, k1, k2]; ring
    rw [e2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have k3 : t ^ (S.card - 1) = min 1 t ^ (S.card - 1) * max 1 t ^ (S.card - 1) := by rw [← mul_pow, min_mul_max, one_mul]
    rw [k3]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one mu0 (min_le_left _ _) (by omega)) (by positivity)
  rw [sq_root hB.le] at a1 a3 b1
  have key := low_two P h0 (by linarith) ha hf hk (n1 := Dl r * nO1 (pA r) C (1 / r) * √B) (n3 := Dl r * nO (pA r) C (1 / r) * √B) (ny := Dl r * nY r C * √B)
    (nb := Dl r * nS (pT r) (mm r) C 2 * √B) (by positivity) (by rw [hNY]; positivity) (by positivity) a1 a3 Ay b1 m1
  have d1 := h4 n (dir a) r C hD hr hv
  have d2 := h5 n (dir a) r C hD hr hv
  have d3 := h7 n (dir a) r C hD hr hv
  rw [eB] at d1 d2 d3
  have T1 : (nx a - k0) * (Dl r * nO1 (pA r) C (1 / r) * √B) ≤ B * Dl r * (c * nO1 (pA r) C (1 / r) * √C) := by
    have hc0 : 0 ≤ c * B := (sub_nonneg.2 hk).trans hc
    calc _ ≤ c * B * (Dl r * nO1 (pA r) C (1 / r) * √C) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left sC (by positivity)) (by positivity) hc0
      _ = _ := by ring
  have T2 : (Dl r * nO (pA r) C (1 / r) * √B) ^ 2 / (4 * dd r) = B * Dl r * (nO (pA r) C (1 / r) ^ 2 * Dl r / (4 * dd r)) := by rw [mul_pow, ssq]; ring
  have T3 : (Dl r * nS (pT r) (mm r) C 2 * √B + Dl r * nY r C * √B / (2 * dd r)) ^ 2 / (4 * be r * (1 - rh r)) =
      B * Dl r * ((nS (pT r) (mm r) C 2 + nY r C / (2 * dd r)) ^ 2 / (4 * be r * hden r)) := by
    have hd' := R.den
    have e : (Dl r * nS (pT r) (mm r) C 2 * √B + Dl r * nY r C * √B / (2 * dd r)) ^ 2 = Dl r ^ 2 * B * (nS (pT r) (mm r) C 2 + nY r C / (2 * dd r)) ^ 2 := by
      linear_combination Dl r ^ 2 * (nS (pT r) (mm r) C 2 + nY r C / (2 * dd r)) ^ 2 * ssq
    rw [e, R.gap]; generalize (nS (pT r) (mm r) C 2 + nY r C / (2 * dd r)) ^ 2 = Z; field_simp
  have T5 : (l3 r - sA' r C) * D6 (dir a) ≤ B * (√C * max 0 (l3 r - sA' r C)) := by
    have hD6 := D6_cap (v := dir a) hC
    rw [eB] at hD6
    have h9 : 0 ≤ D6 (dir a) := sum_nonneg fun _ _ => by positivity
    calc _ ≤ max 0 (l3 r - sA' r C) * D6 (dir a) := mul_le_mul_of_nonneg_right (le_max_right _ _) h9
      _ ≤ max 0 (l3 r - sA' r C) * (√C * B) := mul_le_mul_of_nonneg_left hD6 (le_max_left _ _)
      _ = _ := by ring
  have T6 := mul_le_mul_of_nonneg_left T5 D0.le
  have T7 := congrArg (· * (B / 4)) (cancel P)
  beta_reduce at T7
  rw [T2, T3] at key
  have fin : 0 ≤ -(B * Dl r * gapL r C c) := by
    unfold gapL base prL
    linear_combination key + d1 + d2 + d3 + m2 + T1 + T6 + T7
  have hBD : 0 < B * Dl r := by positivity
  by_contra! hg
  linarith [mul_pos hBD hg]

/-! ## The upper part -/

theorem high_contra (hD : Dom r C) (hr : 0.635 ≤ r) (ha : Strict a) (hf : stab r (sgn a) ≤ G r) (hk : k0 ≤ nx a) (hC : BB a ≤ C) (hc : nx a - k0 ≤ c * BB a) {W : ℝ}
    (hW : Joint r C W) (hWc : W ≤ 2 * k0 * sig r * c)
    (h1 : PureD) (h2 : PureT) (h3 : Mixed) (h3' : Large) (h4 : DrawsD) (h5 : SignedD) (h6 : SignedT) (h7 : ScalarD) (h8 : ScalarT) : gapH r C c ≤ 0 := by
  have h0 := hD.lo
  have r0 : 0 < r := by linarith
  have P := prm h0.le hD.hi
  have R := rho P h0
  have hx := k0_pos.trans_le hk
  have hB : 0 < BB a := BB_pos hx
  have hv : Small C (dir a) := ⟨dir_unit hx, hC⟩
  have D0 : 0 < Dl r := by unfold Dl; linarith
  have hb := P.b0
  have hd := P.d0
  have p0 : 0 < pp r := by linarith [P.p0]
  set B := BB a with hBd
  have eB : B4 (dir a) = B := rfl
  have s0 : 0 < √B := sqrt_pos.2 hB
  have sC : √B ≤ √C := sqrt_le_sqrt hC
  have ssq : √B ^ 2 = B := sq_sqrt hB.le
  set t := 2 * pp r / r ^ 2 with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; unfold pp; nlinarith
  obtain ⟨a3, a1⟩ := h1 n (dir a) r C hD hr hv
  obtain ⟨m1, m2⟩ := tSum hD hv h3 h6 h8
  have b1 := h2 n (dir a) r C hD hv
  have l1 := h3' n (dir a) r C hD hr hv
  rw [eB] at a1 a3 b1 m1 m2 l1
  have hq : 1 / (2 * pp r) < 1 / dd r ^ 2 := by rw [P.dsq]; exact one_div_lt_one_div_of_lt p0 (by linarith)
  have N1 : 0 ≤ nO1 (oneM (dd r)) C (1 / (2 * pp r)) := add_nonneg (sqrt_nonneg _) (tl1_nonneg hd (sqrt_nonneg _) hq)
  have NE : 0 ≤ eH r C := add_nonneg (sqrt_nonneg _) (tl1_nonneg hd (sqrt_nonneg _) hq)
  have NS : 0 ≤ nS (pT r) (mm r) C 2 := add_nonneg (sqrt_nonneg _) (tlT P h0 (sqrt_nonneg _) (by norm_num))
  have NQ : 0 ≤ qH r C := mul_nonneg NS D0.le
  have hu := uz_pos r0 (show r < 1 by linarith [hD.hi])
  have NL : 0 ≤ nL r C := by unfold nL; have := k0_pos; positivity
  have NW : 0 ≤ wH r C := mul_nonneg t0.le NL
  have Zw : ∑ S : Finset (Fin n) with 3 ≤ S.card, (2 * pp r) ^ (S.card - 1) * (eo r (dir a) S / r ^ (S.card - 1)) ^ 2 ≤ (wH r C * √B) ^ 2 := by
    have e1 : (wH r C * √B) ^ 2 = t ^ 2 * (nL r C ^ 2 * B) := by rw [mul_pow, ssq, wH, mul_pow]; ring
    rw [e1]; refine le_trans ?_ (mul_le_mul_of_nonneg_left l1 (sq_nonneg _))
    rw [mul_sum]; refine sum_le_sum fun S hS => ?_
    have hS' : 3 ≤ S.card := (mem_filter.1 hS).2
    have e2 : (2 * pp r) ^ (S.card - 1) * (eo r (dir a) S / r ^ (S.card - 1)) ^ 2 = t ^ (S.card - 1) * eo r (dir a) S ^ 2 := by
      have k2 : t ^ (S.card - 1) = (2 * pp r) ^ (S.card - 1) / (r ^ (S.card - 1)) ^ 2 := by rw [ht, div_pow]; congr 1; ring
      rw [div_pow, k2]; ring
    rw [e2]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le t1 (by omega)) (sq_nonneg _)
  have b2 : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * eb r (dir a) S ^ 2 ≤ (qH r C * √B) ^ 2 := by
    refine b1.trans (le_of_eq ?_); rw [qH]; linear_combination -(Dl r * nS (pT r) (mm r) C 2) ^ 2 * ssq
  have a3' : ∑ S : Finset (Fin n) with 3 ≤ S.card, (1 / (2 * pp r)) ^ (S.card - 1) * eo (dd r) (dir a) S ^ 2 ≤ (eH r C * √B) ^ 2 := by
    rw [← sq_root hB.le]; exact a3
  rw [sq_root hB.le] at a1
  have hW2 := hW n (dir a) hv.1 hC
  rw [eB] at hW2
  have key := high_two P h0 (by linarith [hD.hi]) ha hf hk (W := W * B) (n1 := nO1 (oneM (dd r)) C (1 / (2 * pp r)) * √B) (e := eH r C * √B) (w := wH r C * √B)
    (q := qH r C * √B) hW2 (by positivity) (by positivity) (by positivity) (by positivity) a1 a3' Zw b2 m1
  have d1 := h4 n (dir a) r C hD hr hv
  have d2 := h5 n (dir a) r C hD hr hv
  have d3 := h7 n (dir a) r C hD hr hv
  rw [eB] at d1 d2 d3
  have T1 : (nx a - k0) * (nO1 (oneM (dd r)) C (1 / (2 * pp r)) * √B) ≤ B * (c * nO1 (oneM (dd r)) C (1 / (2 * pp r)) * √C) := by
    have hc0 : 0 ≤ c * B := (sub_nonneg.2 hk).trans hc
    calc _ ≤ c * B * (nO1 (oneM (dd r)) C (1 / (2 * pp r)) * √C) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left sC N1) (by positivity) hc0
      _ = _ := by ring
  have T2 : dd r * (W * B / r) ≤ B * (k0 * ud r * c) := by
    have e : dd r * (2 * k0 * sig r * c * B / r) = B * (k0 * ud r * c) := by rw [sig_uz, ← P.al]; field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWc hB.le) r0.le) hd.le
  have T3 : eH r C * √B * (wH r C * √B) + (wH r C * √B + qH r C * √B) ^ 2 / (4 * be r) +
      hh r ^ 2 * (eH r C * √B + (wH r C * √B + qH r C * √B) / (2 * be r)) ^ 2 / (4 * dd r - hh r ^ 2 / be r) =
      B * (eH r C * wH r C + (wH r C + qH r C) ^ 2 / (4 * be r) + hh r ^ 2 * (eH r C + (wH r C + qH r C) / (2 * be r)) ^ 2 / (4 * dd r - hh r ^ 2 / be r)) := by
    linear_combination (eH r C * wH r C + (wH r C + qH r C) ^ 2 / (4 * be r) + hh r ^ 2 * (eH r C + (wH r C + qH r C) / (2 * be r)) ^ 2 / (4 * dd r - hh r ^ 2 / be r)) * ssq
  have T7 := congrArg (· * (B / 4)) (cancel P)
  beta_reduce at T7
  have T8 : Dl r * gapH r C c = Dl r * base r C - (prH r C c + sD r C + fD r C + lH r C) := by unfold gapH; field_simp
  have fin : 0 ≤ -(B * (Dl r * gapH r C c)) := by
    rw [T8]; unfold base prH
    linear_combination key + d1 + d2 + d3 + m2 + T1 + T2 + T3 + T7
  by_contra! hg
  linarith [mul_pos hB (mul_pos D0 hg)]
end
end Every.Band.Dual
