import Below.One.Interfaces
import Below.Copy.SecantSign

/-! # The join for `0 < r ≤ 1/2` -/
namespace Every.One
open Real Finset Noise Every.Erasure Band Band.Copy
open Band.Dual hiding aj
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

theorem ss_pos (h : k0 ≤ nx a) : 0 < ss a := sqrt_pos.2 (BB_pos (k0_pos.trans_le h))
theorem ss_sq (a : Fin n → ℝ) : ss a ^ 2 = BB a := sq_sqrt (B4_nonneg _)

theorem Lst_pos {s : ℝ} (h : 0 < s) : 0 < Lst s := by
  unfold Lst; split_ifs with h1 h2
  · positivity
  · have : max 0 (s - 0.13) ≤ 0.15 := max_le (by norm_num) (by linarith)
    exact mul_pos (by linarith) (by positivity)
  · norm_num

theorem G_half : G (1 / 2) / (1 / 2) = 2 / 3 := by
  have h : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [G, h]; field_simp; norm_num

/-- `f` has all its squared coefficients in one. -/
theorem stab_one (ha : Strict a) : stab 1 (sgn a) = 1 := by
  have h : ∀ x, sgn a x * sgn a x = 1 := fun x => by
    unfold sgn; rcases Real.sign_apply_eq_of_ne_zero _ (ha x) with h | h <;> rw [h] <;> norm_num
  have h1 := Erasure.parseval (sgn a) (sgn a)
  rw [Ex_congr h, Ex_const] at h1
  exact (sum_congr rfl fun A _ => by rw [one_pow, one_mul, sq]).trans h1.symm

theorem G_one : G 1 = 1 := by rw [G, arcsin_one]; field_simp

theorem bet_nonneg {q : ℝ} (h : 1 / 2 ≤ q) (N j : ℕ) : 0 ≤ bet q N j := by
  have q0 : 0 < q := by linarith
  exact sub_nonneg.2 (pow_le_one₀ (by positivity) (by rw [div_le_one q0]; exact h))
theorem bet_pos {q : ℝ} (h : 1 / 2 < q) {N j : ℕ} (hj : j ≤ 2 * N) : 0 < bet q N j := by
  have q0 : 0 < q := by linarith
  exact sub_pos.2 (pow_lt_one₀ (by positivity) (by rw [div_lt_one q0]; exact h) (by omega))

theorem JJ_sum (N : ℕ) (F : ℕ → ℝ) : ∑ j ∈ JJ N, F j = ∑ i ∈ Ico 3 N, F (2 * i + 1) := by
  symm; refine sum_bij (fun i _ => 2 * i + 1) (fun i h => ?_) (fun i _ j _ h => by omega) (fun j h => ?_) fun _ _ => rfl
  · rw [mem_Ico] at h; rw [JJ, mem_filter, mem_range]; exact ⟨by omega, ⟨i, rfl⟩, by omega⟩
  · rw [JJ, mem_filter, mem_range] at h; obtain ⟨h1, ⟨i, rfl⟩, h3⟩ := h
    exact ⟨i, mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩

/-- The largest multipliers give the positive parts. -/
theorem secant_max (F : Fails r a) {q E : ℝ} (hq : 1 / 2 < q) (hq1 : q ≤ 1) {N : ℕ} (hN : 4 ≤ N) (E0 : 0 ≤ E) (hE : stab q (sgn a) / q - G q / q ≤ E) :
    ∃ θ, Allowed q N θ ∧ del a ≤ Rn q N E + bet q N 7 * Pn (sgn a) N θ := by
  have b7 := bet_pos (N := N) (j := 7) hq (by omega)
  have b0 : ∀ j, 0 ≤ bst q N j := fun j => by
    unfold bst; split_ifs
    · exact div_nonneg (bet_nonneg hq.le N j) b7.le
    · exact le_rfl
  refine ⟨fun j => if 0 ≤ lev (sgn a) j - aj j then bst q N j else 0, fun j _ => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact ⟨b0 j, le_rfl⟩
    · exact ⟨le_rfl, b0 j⟩
  have h := secant_sign F.one F.three F.pos F.lt hq hq1 F.fail (N := N) (by omega) E0 hE
  rw [G_half] at h
  refine h.trans (le_of_eq ?_)
  rw [Rn, Pn, JJ_sum, mul_sum]
  congr 1; refine sum_congr rfl fun i hi => ?_
  have hm : 2 * i + 1 ∈ JJ N := by rw [mem_Ico] at hi; rw [JJ, mem_filter, mem_range]; exact ⟨by omega, ⟨i, rfl⟩, by omega⟩
  have e : bst q N (2 * i + 1) = (1 - (1 / 2 / q) ^ (2 * (N - i))) / bet q N 7 := by
    rw [bst, ite_eq_left hm, bet, show 2 * N + 1 - (2 * i + 1) = 2 * (N - i) by omega]
  rw [show 2 * i + 1 - 1 = 2 * i by omega]
  split_ifs with h0
  · rw [max_eq_left h0, e]; field_simp
  · rw [max_eq_right (le_of_not_ge h0)]; ring

/-- The interpolation at `N = 3`: no level is left. -/
theorem secant_six (F : Fails r a) {q E : ℝ} (hq : 1 / 2 < q) (hq1 : q ≤ 1) (E0 : 0 ≤ E) (hE : stab q (sgn a) / q - G q / q ≤ E) : del a ≤ Rn q 3 E := by
  have h := secant_sign F.one F.three F.pos F.lt hq hq1 F.fail (N := 3) le_rfl E0 hE
  rw [G_half, Ico_self, sum_empty, add_zero] at h
  exact h

/-- A doubling of `s` lands in `[.01, .02]`. -/
theorem dyadic {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 0.02) : ∃ h : ℕ, 0.01 ≤ 2 ^ h * s ∧ 2 ^ h * s ≤ 0.02 := by
  have ex : ∃ h : ℕ, 0.01 ≤ 2 ^ h * s := by
    obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (0.01 / s) (one_lt_two (α := ℝ))
    exact ⟨h, ((div_lt_iff₀ h0).1 hh).le⟩
  classical
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | k
  · simpa using h1
  · have := Nat.find_min ex (m := k) (by omega)
    push Not at this; rw [pow_succ]; linarith

/-- The end of the proof from the parts. -/
theorem no_failure (hT : TiltBound) (h6 : SixSmall) (h9 : UpperNine) (hs : NineShape) (hl : NineLarge) (hS : SmallTop) (hG : GridTop) (F : Fails r a) : False := by
  have s0 := ss_pos F.one
  have hd := hT n a F.strict F.one
  have e2 := ss_sq a
  have E1 : stab 1 (sgn a) / 1 - G 1 / 1 ≤ 0 := by rw [stab_one F.strict, G_one]; norm_num
  rcases le_or_gt (ss a) 0.02 with c1 | c1
  · obtain ⟨h, u1, u2⟩ := dyadic s0 c1
    obtain ⟨g1, g2⟩ := hS n a h F.strict F.one u1 u2
    obtain ⟨θ, ht, hθ⟩ := secant_max F (q := 1) (N := 10 + h) (by norm_num) le_rfl (by omega) le_rfl E1
    have g3 := g2 θ ht
    have b0 := bet_nonneg (q := 1) (by norm_num) (10 + h) 7
    have b1 : bet 1 (10 + h) 7 ≤ 1 := by unfold bet; linarith [show (0 : ℝ) ≤ (1 / 2 / 1) ^ (2 * (10 + h) + 1 - 7) by positivity]
    have B0 : 0 < BB a := e2 ▸ pow_pos s0 2
    have key : del a < (if ss a ≤ 0.002 then 0.056 else 0.073) * BB a := by
      rcases le_or_gt 0 (Pn (sgn a) (10 + h) θ) with p | p
      · nlinarith [mul_le_of_le_one_left p b1]
      · have := mul_nonpos_of_nonneg_of_nonpos b0 p.le
        have : 0.0013 * BB a ≤ (if ss a ≤ 0.002 then 0.056 else 0.073) * BB a := mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) B0.le
        linarith
    have : (if ss a ≤ 0.002 then 0.056 else 0.073) * BB a ≤ Lst (ss a) := by
      unfold Lst; rw [e2]
      split_ifs with i1 i2 i3 i4 i5
      · exact mul_le_mul_of_nonneg_right (by norm_num) B0.le
      · rw [max_eq_left (by linarith)]; exact mul_le_mul_of_nonneg_right (by norm_num) B0.le
      · linarith
      · linarith
      · rw [max_eq_left (by linarith)]; exact mul_le_mul_of_nonneg_right (by norm_num) B0.le
      · linarith
    linarith
  rcases le_or_gt (ss a) 0.28 with c2 | c2
  · have hE := h9 n a r F c2
    have E0 := hs.1 (ss a) s0.le c2
    have eL : Lst (ss a) = (0.074 - 0.14 * max 0 (ss a - 0.13)) * BB a := by rw [Lst, ite_eq_right (by linarith), ite_eq_left c2, e2]
    rcases le_or_gt (ss a) 0.13 with c3 | c3
    · obtain ⟨N, hN, hP⟩ := hG n a r F c1.le c3
      obtain ⟨θ, ht, hθ⟩ := secant_max F (q := 0.9) (by norm_num) (by norm_num) hN E0.le hE
      have := hP θ ht
      rw [max_eq_left (by linarith)] at eL; linarith
    · have h := secant_six F (q := 0.9) (by norm_num) (by norm_num) E0.le hE
      have := hl (ss a) c3.le c2
      rw [max_eq_right (by linarith), ← e2] at eL; linarith
  · have h := secant_six F (q := 1) (by norm_num) le_rfl le_rfl E1
    rw [Lst, ite_eq_right (by linarith), ite_eq_right (by linarith)] at hd
    unfold SixSmall at h6; linarith

/-- The second bound of (1.1) for a strict homogeneous sign. -/
theorem level_three (hC : LevelThree) (ha : Strict a) : 7 / (3 * π) ≤ nx a ^ 2 + lev (sgn a) 3 := by
  have h := hC n a 0 1 (Or.inl rfl)
  have e : threshold a 0 1 = sgn a := by funext x; rw [threshold, ite_eq_right (ha x), sub_zero, sgn]
  rw [e] at h
  have e1 : (univ.filter fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
    ext A; simp [card_eq_one, eq_comm]
  have e2 : ∑ A : Finset (Fin n) with A.card = 1, coeff (sgn a) A ^ 2 = nx a ^ 2 := by
    rw [e1, sum_image (by intro i _ j _ h; simpa using h), nx_sq]
  rw [← e2, Band.lev]
  refine h.le.trans (le_of_eq ?_)
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rcases Nat.even_or_odd A.card with h | h
  · rw [coeff_odd (sgn_opp a) h]; simp
  · by_cases h1 : A.card = 1
    · simp [h1]
    · by_cases h3 : A.card = 3
      · simp [h3]
      · rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right (by obtain ⟨k, hk⟩ := h; omega), add_zero]

theorem strict_half (hT : TiltBound) (h6 : SixSmall) (h9 : UpperNine) (hs : NineShape) (hl : NineLarge) (hS : SmallTop) (hG : GridTop)
    (hL : LevelOne) (hC : LevelThree) (ha : Strict a) (h0 : 0 < r) (h1 : r ≤ 1 / 2) : G r < stab r (sgn a) := by
  by_contra! hc
  rcases h1.eq_or_lt with rfl | h1
  · have h := (Lst_pos (ss_pos (hL n a ha))).trans (hT n a ha (hL n a ha))
    have := (div_le_div_iff_of_pos_right (show (0 : ℝ) < 1 / 2 by norm_num)).2 hc
    rw [G_half] at this; rw [del] at h; linarith
  · exact no_failure hT h6 h9 hs hl hS hG ⟨⟨ha, hL n a ha, level_three hC ha⟩, h0, h1, hc⟩

/-- **The join**: the theorem for `0 < r ≤ 1/2` from its parts. -/
theorem half_of (hT : TiltBound) (h6 : SixSmall) (h9 : UpperNine) (hs : NineShape) (hl : NineLarge) (hS : SmallTop) (hG : GridTop) : LevelOne → LevelThree → HalfBound := by
  intro hL hC r h0 h1 n a s b hb
  obtain ⟨s', hs', he⟩ := threshold_shift a s b hb
  set c : Fin (n + 1) → ℝ := Fin.cons (-s') a with hc
  have hne : Strict c := fun x => by
    rw [hc, lin_lift]; split_ifs
    · exact sub_ne_zero.2 (hs' _)
    · exact neg_ne_zero.2 (sub_ne_zero.2 (hs' _))
  have h2 := strict_half hT h6 h9 hs hl hS hG hL hC hne h0 h1
  have h3 : sgn c = lift fun x => Real.sign (lin a x - s') := by
    funext x; rw [sgn, hc, lin_lift, lift]; split_ifs
    · rfl
    · rw [Real.sign_neg]
  rw [h3] at h2
  have h4 := h2.trans_le (stab_lift_le h0.le (by linarith) _)
  rw [← he] at h4
  exact h4
end
end Every.One
