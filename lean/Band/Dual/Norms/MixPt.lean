import Band.Dual.Norms.NearO
import Band.Dual.Norms.Coef

/-! # `Mixed`, pointwise: the masks of one frequency -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C e κ x : ℝ} {v : Fin n → ℝ}

/-- The factor of a mask. -/
def mu (m w : ℝ) : ℝ := -(exp (w / 2) * √(1 / m * (1 - 1 / m)) * (1 - cos √(m * w)))

/-- At least one mark. -/
theorem marked {ι : Type*} [DecidableEq ι] (R : Finset ι) {a b A : ι → ℝ} (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i) (A1 : ∀ i, 1 ≤ A i) (h : ∀ i, a i + b i ≤ A i) :
    ∏ i ∈ R, (b i + a i) - ∏ i ∈ R, a i ≤ (∑ i ∈ R, b i) * ∏ i ∈ R, A i := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert i R hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi]
    have p1 : ∏ i ∈ R, (b i + a i) ≤ ∏ i ∈ R, A i := prod_le_prod₀ (fun j _ => add_nonneg (b0 j) (a0 j)) fun j _ => by linarith [h j]
    have pA : 0 ≤ ∏ i ∈ R, A i := prod_nonneg fun j _ => by linarith [A1 j]
    have s0 : 0 ≤ ∑ i ∈ R, b i := sum_nonneg fun j _ => b0 j
    have k1 := mul_le_mul_of_nonneg_left p1 (b0 i)
    have k2 := mul_le_mul_of_nonneg_left ih (a0 i)
    have k3 : a i * ((∑ i ∈ R, b i) * ∏ i ∈ R, A i) ≤ A i * ((∑ i ∈ R, b i) * ∏ i ∈ R, A i) := mul_le_mul_of_nonneg_right (by linarith [h i, b0 i]) (mul_nonneg s0 pA)
    have k4 : b i * ∏ i ∈ R, A i ≤ b i * (A i * ∏ i ∈ R, A i) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left pA (A1 i)) (b0 i)
    linarith

/-- The square of a mixed product, `R` the complement of `S`. -/
theorem GX_sq (S T : Finset (Fin n)) (h : Disjoint S T) (x κ : ℝ) :
    κ ^ T.card * GX m v S T x ^ 2 = (∏ i ∈ S, Tl m (v i ^ 2 * x ^ 2) ^ 2) * ((∏ i ∈ T, κ * mu m (v i ^ 2 * x ^ 2) ^ 2) * ∏ i ∈ (univ \ S) \ T, Fl m (v i ^ 2 * x ^ 2) ^ 2) := by
  have e : GX m v S T x = (∏ i ∈ S, Tl m (v i ^ 2 * x ^ 2)) * ((∏ i ∈ T, mu m (v i ^ 2 * x ^ 2)) * ∏ i ∈ (univ \ S) \ T, Fl m (v i ^ 2 * x ^ 2)) := by
    have sT : T ⊆ univ \ S := fun i hi => mem_sdiff.2 ⟨mem_univ i, fun k => disjoint_left.1 h k hi⟩
    rw [GX, ← prod_sdiff (subset_univ S), mul_comm, ← prod_sdiff sT, mul_comm (∏ i ∈ (univ \ S) \ T, _)]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
    · congr 1
      · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.1 (sT hi)).2, ite_eq_left hi]; rfl
      · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.1 (mem_sdiff.1 hi).1).2, ite_eq_right (mem_sdiff.1 hi).2]
  rw [e, prod_mul_distrib, prod_const, prod_pow, prod_pow, prod_pow]; ring

/-- The sum over the nonempty mask sets. -/
theorem sum_T (S : Finset (Fin n)) (x κ : ℝ) :
    ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, κ ^ T.card * GX m v S T x ^ 2 = (∏ i ∈ S, Tl m (v i ^ 2 * x ^ 2) ^ 2) *
      (∏ i ∈ univ \ S, (κ * mu m (v i ^ 2 * x ^ 2) ^ 2 + Fl m (v i ^ 2 * x ^ 2) ^ 2) - ∏ i ∈ univ \ S, Fl m (v i ^ 2 * x ^ 2) ^ 2) := by
  have e : (univ.filter fun T : Finset (Fin n) => T.Nonempty ∧ Disjoint S T) = (univ \ S).powerset.erase ∅ := by
    ext T; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_powerset, ne_empty_iff_nonempty]
    refine and_congr_right fun _ => ⟨fun h i hi => mem_sdiff.2 ⟨mem_univ i, fun k => disjoint_left.1 h k hi⟩, fun h => disjoint_left.2 fun i hi hT => (mem_sdiff.1 (h hT)).2 hi⟩
  rw [e, prod_add, ← add_sum_erase _ _ (empty_mem_powerset _), prod_empty, one_mul, sdiff_empty, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun T hT => GX_sq S T ?_ x κ
  exact disjoint_left.2 fun i hi hT' => (mem_sdiff.1 (mem_powerset.1 (mem_of_mem_erase hT) hT')).2 hi

/-- All masks and signs together. -/
theorem sum_all (q x κ : ℝ) :
    ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, q ^ S.card * (κ ^ T.card * ((∏ i ∈ S, x * v i) * GX m v S T x) ^ 2) =
      ∏ i, (q * (x * v i) ^ 2 * Tl m (v i ^ 2 * x ^ 2) ^ 2 + (κ * mu m (v i ^ 2 * x ^ 2) ^ 2 + Fl m (v i ^ 2 * x ^ 2) ^ 2)) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  have e : (univ.filter fun T : Finset (Fin n) => Disjoint S T) = (univ \ S).powerset := by
    ext T; simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact ⟨fun h i hi => mem_sdiff.2 ⟨mem_univ i, fun k => disjoint_left.1 h k hi⟩, fun h => disjoint_left.2 fun i hi hT => (mem_sdiff.1 (h hT)).2 hi⟩
  rw [e, prod_add, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have k := GX_sq (m := m) (v := v) S T (disjoint_left.2 fun i hi hT' => (mem_sdiff.1 (mem_powerset.1 hT hT')).2 hi) x κ
  have e2 : ∏ i ∈ S, q * (x * v i) ^ 2 * Tl m (v i ^ 2 * x ^ 2) ^ 2 = q ^ S.card * (∏ i ∈ S, x * v i) ^ 2 * ∏ i ∈ S, Tl m (v i ^ 2 * x ^ 2) ^ 2 := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow]
  rw [mul_pow, mul_left_comm (κ ^ T.card), k, e2]; ring

theorem mu_sq (hm : 1 ≤ m) (w : ℝ) : mu m w ^ 2 = exp w * (1 / m * (1 - 1 / m) * (1 - cos √(m * w)) ^ 2) := by
  have h : 0 ≤ 1 / m * (1 - 1 / m) := mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hm)
  rw [mu, neg_sq, mul_pow, mul_pow, sq_sqrt h, ← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (w / 2) = w by push_cast; ring]; ring
theorem Fl_sq' (m w : ℝ) : Fl m w ^ 2 = exp w * (1 - (1 - cos √(m * w)) / m) ^ 2 := by
  rw [Fl, mul_pow, ← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (w / 2) = w by push_cast; ring]

/-- An unmarked coordinate. -/
theorem unmarked (hm : 1 ≤ m) (hκ : 0 ≤ κ) {w : ℝ} (hw : 0 ≤ w) : Fl m w ^ 2 + κ * mu m w ^ 2 ≤ exp ((m / 12 + (1 + (m - 1) * κ) / 4) * w ^ 2) := by
  have m0 : 0 < m := by linarith
  have mw : 0 ≤ m * w := by positivity
  have c1 := one_sub_sq_div_two_le_cos (x := √(m * w))
  have c2 := Erasure.Wide.cos_up4 √(m * w)
  have c3 := cos_le_one √(m * w)
  rw [show √(m * w) ^ 4 = (√(m * w) ^ 2) ^ 2 by ring] at c2
  rw [sq_sqrt mw] at c1 c2
  set c := 1 - cos √(m * w) with hc
  have q1 : c ^ 2 ≤ (m * w / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have r0 : 0 ≤ 1 / m ^ 2 + κ * (1 / m * (1 - 1 / m)) :=
    add_nonneg (by positivity) (mul_nonneg hκ (mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one m0]; exact hm)))
  rw [mu_sq hm, Fl_sq']
  have e : exp w * (1 - c / m) ^ 2 + κ * (exp w * (1 / m * (1 - 1 / m) * c ^ 2)) = exp w * (1 - 2 * (c / m) + (1 / m ^ 2 + κ * (1 / m * (1 - 1 / m))) * c ^ 2) := by field_simp; ring
  have b : 1 - 2 * (c / m) + (1 / m ^ 2 + κ * (1 / m * (1 - 1 / m))) * c ^ 2 ≤ -w + (m / 12 + (1 + (m - 1) * κ) / 4) * w ^ 2 + 1 := by
    have k1 := mul_le_mul_of_nonneg_left q1 r0
    have k2 : (m * w / 2 - (m * w) ^ 2 / 24) / m ≤ c / m := div_le_div_of_nonneg_right (by linarith) m0.le
    have e2 : (m * w / 2 - (m * w) ^ 2 / 24) / m = w / 2 - m * w ^ 2 / 24 := by field_simp
    have e3 : (1 / m ^ 2 + κ * (1 / m * (1 - 1 / m))) * (m * w / 2) ^ 2 = (1 + (m - 1) * κ) / 4 * w ^ 2 := by field_simp; ring
    rw [e2] at k2; rw [e3] at k1; linarith
  rw [e]
  calc _ ≤ exp w * exp (-w + (m / 12 + (1 + (m - 1) * κ) / 4) * w ^ 2) := mul_le_mul_of_nonneg_left (b.trans (add_one_le_exp _)) (exp_pos w).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- A marked coordinate. -/
theorem mask_sq (hm : 1 ≤ m) {w u : ℝ} (hw : 0 ≤ w) (h : m * w ≤ 9.8) (hu : w ≤ u) : mu m w ^ 2 ≤ (m - 1) / 4 * w ^ 2 * exp (max 0 (1 / 2 - m / 12) * u) ^ 2 := by
  have m0 : 0 < m := by linarith
  obtain ⟨z, hz, rfl⟩ : ∃ z, 0 ≤ z ∧ w = z ^ 2 := ⟨√w, sqrt_nonneg w, (sq_sqrt hw).symm⟩
  have k := mask_le m0 h
  have h0 : 0 ≤ 1 / m * (1 - 1 / m) := mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one m0]; exact hm)
  have e : mu m (z ^ 2) ^ 2 = 1 / m * (1 - 1 / m) * (exp (z ^ 2 / 2) * (1 - cos (√m * z))) ^ 2 := by
    rw [mu, sqrt_mul_sq m0.le, abs_of_nonneg hz, neg_sq, mul_pow, mul_pow, sq_sqrt h0]; ring
  have p0 : 0 ≤ exp (z ^ 2 / 2) * (1 - cos (√m * z)) := mul_nonneg (exp_pos _).le (by linarith [cos_le_one (√m * z)])
  have k2 : exp ((1 / 2 - m / 12) * z ^ 2) ≤ exp (max 0 (1 / 2 - m / 12) * u) := exp_le_exp.2
    ((mul_le_mul_of_nonneg_right (le_max_right 0 _) hw).trans (mul_le_mul_of_nonneg_left hu (le_max_left _ _)))
  have k3 := pow_le_pow_left₀ p0 (k.trans (mul_le_mul_of_nonneg_left k2 (by positivity))) 2
  rw [e]
  refine (mul_le_mul_of_nonneg_left k3 h0).trans (le_of_eq ?_)
  field_simp; ring

/-- One coordinate in the far range; `κ - 1 = 1/r` and `c = (1-p)/r`. -/
theorem far_coord (hm : 1 ≤ m) {c w : ℝ} (hw : 0 ≤ w) (hκ : (1 - 1 / m) * (κ - 1) = c) (hc : 1 ≤ c) :
    2 * w * Tl m w ^ 2 + (κ * mu m w ^ 2 + Fl m w ^ 2) ≤ exp ((1 + c) * w) := by
  have m0 : 0 < m := by linarith
  have mw : 0 ≤ m * w := by positivity
  have s : w * sinc √(m * w) ^ 2 = sin √(m * w) ^ 2 / m := by
    have h : √(m * w) * sinc √(m * w) = sin √(m * w) := mul_sinc _
    rw [← h, mul_pow, sq_sqrt mw]; field_simp
  have c1 := one_sub_sq_div_two_le_cos (x := √(m * w))
  rw [sq_sqrt mw] at c1
  have sc := sin_sq_add_cos_sq √(m * w)
  have e2 : Tl m w ^ 2 = exp w * sinc √(m * w) ^ 2 := by rw [Tl, mul_pow, ← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (w / 2) = w by push_cast; ring]
  have e : 2 * w * Tl m w ^ 2 + (κ * mu m w ^ 2 + Fl m w ^ 2) = exp w * (1 + (sin √(m * w) ^ 2 + c * (1 - cos √(m * w)) ^ 2) / m) := by
    rw [e2, mu_sq hm, Fl_sq', ← hκ]
    have : 2 * w * (exp w * sinc √(m * w) ^ 2) = exp w * (2 * (sin √(m * w) ^ 2 / m)) := by rw [← s]; ring
    rw [this, show sin √(m * w) ^ 2 = 1 - cos √(m * w) ^ 2 by linarith]; field_simp; ring
  rw [e]
  have b : (sin √(m * w) ^ 2 + c * (1 - cos √(m * w)) ^ 2) / m ≤ c * w := by
    rw [div_le_iff₀ m0]
    have h1 : sin √(m * w) ^ 2 ≤ c * sin √(m * w) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hc
    have h2 := mul_le_mul_of_nonneg_left (show sin √(m * w) ^ 2 + (1 - cos √(m * w)) ^ 2 ≤ m * w by nlinarith) (by linarith : 0 ≤ c)
    linarith
  calc _ ≤ exp w * exp (c * w) := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c * w)]) (exp_pos w).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- `e^u ≤ 1 + u + 1.6 u²` up to 2.46. -/
theorem exp_quad {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2.46) : exp u ≤ 1 + u + 1.6 * u ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, u = 3 * t := ⟨u / 3, by ring⟩
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ 0.82 := by linarith
  have a := exp_bound' t0 (by linarith) (n := 4) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty] at a
  norm_num [Nat.factorial] at a
  have b : exp (3 * t) = exp t ^ 3 := by rw [← exp_natCast_mul]; push_cast; rfl
  rw [b]
  refine (pow_le_pow_left₀ (exp_pos t).le (show exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 4 by nlinarith [pow_nonneg t0 3]) 3).trans ?_
  have c : 0 ≤ t ^ 2 := sq_nonneg t
  have p : (1 + t + t ^ 2 / 2 + t ^ 3 / 4) ^ 3 = 1 + 3 * t + t ^ 2 * (9 / 2 + 19 / 4 * t + 15 / 4 * t ^ 2 + 9 / 4 * t ^ 3 + 17 / 16 * t ^ 4 + 3 / 8 * t ^ 5 + 3 / 32 * t ^ 6 + 1 / 64 * t ^ 7) := by ring
  rw [p]
  have q (k : ℕ) : t ^ k ≤ 0.82 ^ k := pow_le_pow_left₀ t0 t1 k
  have := mul_le_mul_of_nonneg_left (show 9 / 2 + 19 / 4 * t + 15 / 4 * t ^ 2 + 9 / 4 * t ^ 3 + 17 / 16 * t ^ 4 + 3 / 8 * t ^ 5 + 3 / 32 * t ^ 6 + 1 / 64 * t ^ 7 ≤ 14.4 by
    linarith [q 2, q 3, q 4, q 5, q 6, q 7, show (0.82 : ℝ) ^ 2 ≤ 0.68 by norm_num, show (0.82 : ℝ) ^ 3 ≤ 0.56 by norm_num, show (0.82 : ℝ) ^ 4 ≤ 0.46 by norm_num, show (0.82 : ℝ) ^ 5 ≤ 0.38 by norm_num, show (0.82 : ℝ) ^ 6 ≤ 0.31 by norm_num, show (0.82 : ℝ) ^ 7 ≤ 0.25 by norm_num]) c
  linarith

end
end Every.Band.Dual.Nrm
