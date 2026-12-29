import Band.Dual.Tern
import Band.Dual.Tangent
import Band.Dual.Alg

/-! # The three relations (1.3) and the two tangents, on coefficients. `k = S.card - 1` -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure OP Tri
noncomputable section
variable {n : ℕ} {p r : ℝ} {a v : Fin n → ℝ}

/-! ## Coefficients of the sparse cube -/

theorem YS_opp (p : ℝ) (S I : Finset (Fin n)) (x : Cube n) : YS p S I (opp x) = (-1) ^ S.card * YS p S I x := by
  rw [YS, YS, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Yv, opp, sg_not]; split_ifs <;> ring

theorem cq_even {F : Finset (Fin n) → Cube n → ℝ} (hF : ∀ I x, F I (opp x) = -F I x) {S : Finset (Fin n)} (T : Finset (Fin n)) (h : Even S.card) : cq p F S T = 0 := by
  have h1 : cq p F S T = -cq p F S T := by
    have e : ∀ I, (Ex fun x => F I x * (YS p S I x * ZS p T I)) = -Ex fun x => F I x * (YS p S I x * ZS p T I) := fun I => by
      conv_lhs => rw [← Ex_equiv oppE]
      rw [← Ex_neg]; refine Ex_congr fun x => ?_
      change F I (opp x) * (YS p S I (opp x) * _) = _
      rw [hF, YS_opp, h.neg_one_pow]; ring
    simp only [cq, EQ, EI]; rw [← sum_neg_distrib]
    exact sum_congr rfl fun I _ => by nth_rewrite 1 [e I]; ring
  linarith

theorem cq_sub (p c : ℝ) (F K : Finset (Fin n) → Cube n → ℝ) (S T : Finset (Fin n)) :
    cq p (fun I x => F I x - c * K I x) S T = cq p F S T - c * cq p K S T := by
  have e : cq p F S T - c * cq p K S T = cq p F S T + -c * cq p K S T := by ring
  rw [e, cq, cq, cq, ← EQ_mul_left, ← EQ_add]; exact EQ_congr fun I x => by ring

theorem vis_opp (a : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : vis a I (opp x) = -vis a I x := by
  unfold vis; rw [lin_opp, Real.sign_neg]

theorem sum_split (S : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ T : Finset (Fin n) with Disjoint S T, F T = F ∅ + ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, F T := by
  rw [← add_sum_erase _ _ (show ∅ ∈ univ.filter fun T : Finset (Fin n) => Disjoint S T by simp)]
  congr 1; refine sum_congr ?_ fun _ _ => rfl
  ext T; rw [mem_erase, mem_filter, mem_filter, ne_empty_iff_nonempty]; tauto

/-- The visible sign's pure coefficient. -/
def gc (r : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := cq (pp r) (vis a) S ∅

theorem gc_eq (r : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) : gc r a S = EQ (pp r) fun I x => vis a I x * YS (pp r) S I x := by
  rw [gc, cq]; exact EQ_congr fun I x => by rw [ZS, prod_empty, mul_one]

theorem gc_one (r : ℝ) (a : Fin n → ℝ) (i : Fin n) : gc r a {i} = Q1 (pp r) a i := by rw [gc_eq, Q1]; simp only [YS, prod_singleton]

theorem pow_card (z : ℝ) {k : ℕ} (h : 1 ≤ k) : z ^ k = z * z ^ (k - 1) := by rw [← pow_succ']; congr 1; omega

theorem sgn_even (a : Fin n → ℝ) {S : Finset (Fin n)} (h : Even S.card) : coeff (sgn a) S = 0 := coeff_odd (sgn_opp a) h

/-! ## The three relations (1.3) -/

theorem one_peres (P : Prm r) (ha : Strict a) (hf : stab r (sgn a) ≤ G r) :
    Jz (dd r) ≤ ∑ S : Finset (Fin n), dd r ^ (S.card - 1) * coeff (sgn a) S * gc r a S := by
  have hp : 0 < pp r := by linarith [P.p0]
  have er : 1 - 2 * pp r = r := by unfold pp; ring
  have h1 : G √(pp r) ≤ EQ (pp r) fun I x => sgn a x * vis a I x := by
    have h := peres (pp r) ha
    rw [← er, G_double hp.le (by linarith [P.p1])] at hf
    change 1 - stab (1 - 2 * pp r) (sgn a) = 2 * EQ (pp r) fun I x => sgn a x * vis a I x at h
    linarith
  have h2 : (EQ (pp r) fun I x => sgn a x * vis a I x) = ∑ A, coeff (sgn a) A * (√(pp r) ^ A.card * gc r a A) := by
    simp only [EQ, parseval, EI_sum, EI_mul_left]
    refine sum_congr rfl fun A _ => ?_
    rw [gc_eq, EQ_YS (vis_dep a) A, qc]; have := sqrt_pos.2 hp; field_simp
  rw [Jz, div_le_iff₀ P.d0, sum_mul]
  refine h1.trans (h2.trans_le (le_of_eq (sum_congr rfl fun S _ => ?_)))
  rcases Nat.even_or_odd S.card with h | h
  · rw [sgn_even a h]; ring
  · change _ * (dd r ^ _ * _) = _; rw [pow_card (dd r) h.pos]; ring

theorem one_stab (h0 : 0 < r) (hf : stab r (sgn a) ≤ G r) : ∑ S : Finset (Fin n), r ^ (S.card - 1) * coeff (sgn a) S ^ 2 ≤ Jz r := by
  rw [Jz, le_div_iff₀ h0, sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) hf
  rcases Nat.even_or_odd S.card with h | h
  · rw [sgn_even a h]; ring
  · rw [pow_card r h.pos]; ring

theorem one_gram (P : Prm r) (h1 : r < 1) (h0 : 0 < r) (a : Fin n → ℝ) :
    ∑ S : Finset (Fin n), ((1 / 2) ^ (S.card - 1) * gc r a S ^ 2 +
      ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, (1 / 2) ^ (S.card - 1) * et r ^ T.card * cq (pp r) (vis a) S T ^ 2) ≤ Jz (1 / 2) := by
  have hp : 0 < pp r := by linarith [P.p0]
  have h := gram_full hp (by linarith [P.p1]) a
  have e1 : (1 - 2 * pp r) / (2 * (1 - pp r)) = et r := by rw [et]; congr 1; unfold pp; ring
  rw [e1] at h
  rw [Jz, G_half, le_div_iff₀ (by norm_num), sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) h
  rw [sum_split S, pow_zero_card, ← gc, add_mul, sum_mul]
  rcases Nat.even_or_odd S.card with hS | hS
  · rw [gc, cq_even (vis_opp a) ∅ hS]
    rw [sum_eq_zero fun T _ => by rw [cq_even (vis_opp a) T hS]; ring, sum_eq_zero fun T _ => by rw [cq_even (vis_opp a) T hS]; ring]; ring
  · rw [pow_card (1 / 2) hS.pos]; congr 1
    · ring
    · exact sum_congr rfl fun T _ => by ring
where pow_zero_card : et r ^ (∅ : Finset (Fin n)).card = 1 := by rw [card_empty, pow_zero]

/-! ## The tangents -/

theorem tan_A (r : ℝ) (a v : Fin n → ℝ) : ∑ S : Finset (Fin n), (coeff (ho (dd r) v) S - 2 * dd r * coeff (ho r v) S) * coeff (sgn a) S ≤
    Ex fun x => |ho (dd r) v x - 2 * dd r * ho r v x| := by
  have e : ∑ S : Finset (Fin n), (coeff (ho (dd r) v) S - 2 * dd r * coeff (ho r v) S) * coeff (sgn a) S =
      Ex fun x => sgn a x * (ho (dd r) v x - 2 * dd r * ho r v x) := by
    have e1 : (Ex fun x => sgn a x * (ho (dd r) v x - 2 * dd r * ho r v x)) = (Ex fun x => sgn a x * ho (dd r) v x) - 2 * dd r * Ex fun x => sgn a x * ho r v x := by
      rw [← Ex_mul_left, ← Ex_sub]; exact Ex_congr fun x => by ring
    rw [e1, parseval, parseval, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
  rw [e]; refine Ex_mono fun x => (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sgn a x)

theorem hs_vis (p z : ℝ) (v : Fin n → ℝ) : Vis (hs p z v) fun t => hz z (∑ i, v i * (lval (t i) / √p)) := fun I x => by
  rw [hs, zq_eq]; congr 1; refine sum_congr rfl fun i _ => ?_
  rw [Yv, lval_zt]; split_ifs <;> simp

theorem tan_M (P : Prm r) (a v : Fin n → ℝ) :
    ∑ S : Finset (Fin n), (ex r v S ∅ * gc r a S + ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, ex r v S T * cq (pp r) (vis a) S T) ≤
      EQ (pp r) fun I x => |hs (pp r) (dd r) v I x - 2 * be r * hs (pp r) (1 / 2) v I x| := by
  have hp : 0 < pp r := by linarith [P.p0]
  have h := parsevalQ hp (by linarith [P.p1]) (F := fun I x => hs (pp r) (dd r) v I x - 2 * be r * hs (pp r) (1 / 2) v I x) (K := vis a)
    (s := fun t => hz (dd r) (∑ i, v i * (lval (t i) / √(pp r))) - 2 * be r * hz (1 / 2) (∑ i, v i * (lval (t i) / √(pp r))))
    (fun I x => by simp only []; rw [hs_vis (pp r) (dd r) v I x, hs_vis (pp r) (1 / 2) v I x]) (vis_vis a)
  simp only [sum_split] at h
  refine (le_of_eq h.symm).trans (EQ_mono hp.le (by linarith [P.p1]) fun I x => (le_abs_self _).trans ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (vis_le a I x)

/-- The square of the visible sign: Gram, tangent and the mixed coefficients (the last term of (10.3)). -/
theorem part_M (P : Prm r) (h0 : 0 < r) (h1 : r < 1) (a v : Fin n → ℝ) {X : ℝ}
    (hX : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r v S T ^ 2 ≤ X) :
    ∑ S : Finset (Fin n), (be r * (1 / 2) ^ (S.card - 1) * gc r a S ^ 2 + ex r v S ∅ * gc r a S) ≤
      (EQ (pp r) fun I x => |hs (pp r) (dd r) v I x - 2 * be r * hs (pp r) (1 / 2) v I x|) + be r * Jz (1 / 2) + X / (4 * be r) := by
  have hb := P.b0
  have he : 0 < et r := div_pos h0 (by linarith [P.p1])
  have g1 := mul_le_mul_of_nonneg_left (one_gram P h1 h0 a) hb.le
  have g2 := tan_M P a v
  have g3 := div_le_div_of_nonneg_right hX (show 0 ≤ 4 * be r by positivity)
  have key : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T,
      (-(be r * ((1 / 2) ^ (S.card - 1) * et r ^ T.card * cq (pp r) (vis a) S T ^ 2)) - ex r v S T * cq (pp r) (vis a) S T) ≤
      (∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r v S T ^ 2) / (4 * be r) := by
    rw [sum_div]; refine sum_le_sum fun S _ => ?_
    rw [sum_div]; refine sum_le_sum fun T _ => ?_
    have h := quad (l := be r * ((1 / 2) ^ (S.card - 1) * et r ^ T.card)) (by positivity) (ex r v S T) (cq (pp r) (vis a) S T)
    have e : ex r v S T ^ 2 / (4 * (be r * ((1 / 2) ^ (S.card - 1) * et r ^ T.card))) = 2 ^ (S.card - 1) * (1 / et r) ^ T.card * ex r v S T ^ 2 / (4 * be r) := by
      rw [one_div, one_div, inv_pow, inv_pow]; field_simp
    rw [e] at h; linarith
  simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum] at key g1 g2 ⊢
  have e2 : ∑ S : Finset (Fin n), be r * (1 / 2) ^ (S.card - 1) * gc r a S ^ 2 = be r * ∑ S : Finset (Fin n), (1 / 2) ^ (S.card - 1) * gc r a S ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
  rw [e2]; linarith
end
end Every.Band.Dual
