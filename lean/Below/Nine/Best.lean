import Below.One.Interfaces
import Band.Mask.SmallMax

/-! # The comparison of `S_q` with the sign of the visible part of any direction -/
namespace Every.Nine
open Real Finset Noise Every.Erasure Every.Erasure.OP Every.Band
noncomputable section
variable {n : ℕ} {a v : Fin n → ℝ} {p : ℝ}

theorem sign_pair {u h m : ℝ} (h1 : u + h ≠ 0) (h2 : u - h ≠ 0) (hm : |m| ≤ 1) :
    (Real.sign (u + h) + Real.sign (u - h)) * m ≤ (Real.sign (u + h) + Real.sign (u - h)) * Real.sign u := by
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  rcases h1.lt_or_gt with a | a <;> rcases h2.lt_or_gt with b | b
  · rw [Real.sign_of_neg a, Real.sign_of_neg b, Real.sign_of_neg (show u < 0 by linarith)]; linarith
  · rw [Real.sign_of_neg a, Real.sign_of_pos b]; norm_num
  · rw [Real.sign_of_pos a, Real.sign_of_neg b]; norm_num
  · rw [Real.sign_of_pos a, Real.sign_of_pos b, Real.sign_of_pos (show 0 < u by linarith)]; linarith

/-- The visible sign of the normal is the best visible predictor. -/
theorem best_vis (ha : Strict a) (I : Finset (Fin n)) {m : Cube n → ℝ} (hd : Dep I m) (hm : ∀ x, |m x| ≤ 1) :
    (Ex fun x => sgn a x * m x) ≤ Ex fun x => sgn a x * vis a I x := by
  have key : ∀ g : Cube n → ℝ, Dep I g → 2 * (Ex fun x => sgn a x * g x) = Ex fun x => (sgn a x + sgn a (flip (univ \ I) x)) * g x := fun g hg => by
    have h := Ex_equiv (flip (univ \ I)) fun x => sgn a x * g x
    have e : ∀ x, g (flip (univ \ I) x) = g x := fun x => hg _ _ fun i hi => by rw [flip_apply, ite_eq_right (by simp [hi])]
    simp only [e] at h
    rw [two_mul]; nth_rw 2 [← h]; rw [← Ex_add]; exact Ex_congr fun x => by ring
  have h1 := key m hd
  have h2 := key (vis a I) (vis_dep a I)
  have h3 : (Ex fun x => (sgn a x + sgn a (flip (univ \ I) x)) * m x) ≤ Ex fun x => (sgn a x + sgn a (flip (univ \ I) x)) * vis a I x := Ex_mono fun x => by
    have s : lin a x = lin (restr a I) x + lin (restr a (univ \ I)) x := by
      rw [lin, lin, lin, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ I <;> simp [restr, h]
    have f1 := ha x; have f2 := ha (flip (univ \ I) x)
    have e : lin a (flip (univ \ I) x) = lin (restr a I) x - lin (restr a (univ \ I)) x := by rw [lin_flip, s]; ring
    rw [sgn, sgn, vis, e, s]
    rw [e] at f2; rw [s] at f1
    exact sign_pair f1 f2 (hm x)
  linarith

/-- The coefficients of the visible sign of `v`. -/
def Qv (p : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := EQ p fun I x => vis v I x * YS p S I x

theorem Qv_one (p : ℝ) (v : Fin n → ℝ) (i : Fin n) : Qv p v {i} = Band.Q1 p v i := by simp only [Qv, YS, prod_singleton, Band.Q1]

theorem vis_sum (hp : 0 < p) (a v : Fin n → ℝ) : (EQ p fun I x => sgn a x * vis v I x) = ∑ S, coeff (sgn a) S * (√p ^ S.card * Qv p v S) := by
  have hd := sqrt_pos.2 hp
  simp only [EQ, Erasure.parseval, EI_sum, EI_mul_left]
  refine sum_congr rfl fun A _ => ?_
  rw [Qv, EQ_YS (vis_dep v) A, qc]; field_simp

/-- The comparison, integrated over the mask. -/
theorem upper_raw (hp : 0 < p) (hp1 : p < 1 / 2) (ha : Strict a) (v : Fin n → ℝ) :
    stab (1 - 2 * p) (sgn a) / (1 - 2 * p) - Dual.Jz (1 - 2 * p) ≤
      2 * √p / (1 - 2 * p) * (Dual.Jz √p - ∑ S, √p ^ (S.card - 1) * (coeff (sgn a) S * Qv p v S)) := by
  have hd := sqrt_pos.2 hp
  have q0 : 0 < 1 - 2 * p := by linarith
  have h := peres p ha
  change 1 - stab (1 - 2 * p) (sgn a) = 2 * EQ p fun I x => sgn a x * vis a I x at h
  have h1 : (EQ p fun I x => sgn a x * vis v I x) ≤ EQ p fun I x => sgn a x * vis a I x :=
    EI_mono hp.le (by linarith) fun I => best_vis ha I (vis_dep v I) fun x => vis_le v I x
  have h2 : (EQ p fun I x => sgn a x * vis v I x) = √p * ∑ S, √p ^ (S.card - 1) * (coeff (sgn a) S * Qv p v S) := by
    rw [vis_sum hp, mul_sum]; refine sum_congr rfl fun S _ => ?_
    rcases Nat.even_or_odd S.card with h | h
    · rw [coeff_odd (sgn_opp a) h]; ring
    · obtain ⟨k, hk⟩ := h; rw [hk, Nat.add_sub_cancel, pow_succ]; ring
  have h3 := G_double hp.le (by linarith : p ≤ 1)
  rw [Dual.Jz, Dual.Jz, ← sub_div, h3, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ q0.le
  have e : 2 * √p * (Erasure.G √p / √p - ∑ S, √p ^ (S.card - 1) * (coeff (sgn a) S * Qv p v S)) = 2 * Erasure.G √p - 2 * (√p * ∑ S, √p ^ (S.card - 1) * (coeff (sgn a) S * Qv p v S)) := by
    field_simp
  rw [e, ← h2]; linarith

/-- Bessel. -/
theorem bessel (hp : 0 < p) (hp1 : p ≤ 1) (v : Fin n → ℝ) : ∑ S, Qv p v S ^ 2 ≤ 1 := by
  have h := EQ_nonneg (F := fun I x => (vis v I x - ∑ S, Qv p v S * YS p S I x) ^ 2) hp.le hp1 fun I x => sq_nonneg _
  have e : ∀ (I : Finset (Fin n)) (x : Cube n), (vis v I x - ∑ S, Qv p v S * YS p S I x) ^ 2 =
      vis v I x ^ 2 + (∑ S, Qv p v S * YS p S I x) ^ 2 + -2 * ∑ S, Qv p v S * (vis v I x * YS p S I x) := fun I x => by
    have : ∑ S, Qv p v S * (vis v I x * YS p S I x) = vis v I x * ∑ S, Qv p v S * YS p S I x := by rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
    rw [this]; ring
  rw [EQ_congr e, EQ_add, EQ_add, EQ_mul_left, EQ_sum, EQ_poly_sq hp] at h
  have h1 : ∑ S, (EQ p fun I x => Qv p v S * (vis v I x * YS p S I x)) = ∑ S, Qv p v S ^ 2 := sum_congr rfl fun S _ => by rw [EQ_mul_left, sq]; rfl
  have h2 : (EQ p fun I x => vis v I x ^ 2) ≤ 1 := by
    rw [← EQ_const (n := n) (p := p) 1]
    refine EQ_mono hp.le hp1 fun I x => ?_
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (vis_le v I x)
  rw [h1] at h; linarith

end
end Every.Nine
