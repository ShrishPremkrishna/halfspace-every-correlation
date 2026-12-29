import Band.Dual.Norms.Tail
import Band.Dual.Norms.Factors2

/-! # The far range of `Pure`: the products as vectors over the sets -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ} {m q w x : ℝ} {v : Fin n → ℝ}

theorem w_sinc (hm : 0 < m) (hw : 0 ≤ w) : w * sinc √(m * w) ^ 2 = sin √(m * w) ^ 2 / m := by
  have h : √(m * w) * sinc √(m * w) = sin √(m * w) := by
    rcases eq_or_ne √(m * w) 0 with h | h
    · rw [h]; simp
    · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  rw [← h, mul_pow, sq_sqrt (by positivity)]; field_simp

/-- One coordinate, squared, with weight `q` on the sign. -/
theorem coord_sq (hm : 1 ≤ m) (hq : 1 ≤ q) (hw : 0 ≤ w) : Fl m w ^ 2 + q * w * Tl m w ^ 2 ≤ exp (q * w) := by
  have m0 : 0 < m := by linarith
  have s := w_sinc m0 hw
  have e2 : exp (w / 2) ^ 2 = exp w := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have sc := sin_sq_add_cos_sq √(m * w)
  have sw : sin √(m * w) ^ 2 / m ≤ w := by
    have h1 := sq_le_sq.2 (abs_sin_le_abs (x := √(m * w)))
    rw [sq_sqrt (by positivity : 0 ≤ m * w)] at h1
    rw [div_le_iff₀ m0]; linarith
  have c : (1 - (1 - cos √(m * w)) / m) ^ 2 ≤ 1 - sin √(m * w) ^ 2 / m := by
    have i0 : 0 ≤ 1 / m := by positivity
    have i1 : 1 / m ≤ 1 := by rw [div_le_one m0]; exact hm
    have e : 1 - sin √(m * w) ^ 2 / m - (1 - (1 - cos √(m * w)) / m) ^ 2 = 1 / m * (1 - 1 / m) * (1 - cos √(m * w)) ^ 2 := by
      have : sin √(m * w) ^ 2 = 1 - cos √(m * w) ^ 2 := by linarith
      rw [this]; field_simp; ring
    have := mul_nonneg (mul_nonneg i0 (sub_nonneg.2 i1)) (sq_nonneg (1 - cos √(m * w)))
    linarith
  calc _ = exp w * ((1 - (1 - cos √(m * w)) / m) ^ 2 + q * (w * sinc √(m * w) ^ 2)) := by rw [Fl, Tl, mul_pow, mul_pow, e2]; ring
    _ ≤ exp w * (1 + (q - 1) * w) := by
      rw [s]; refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have := mul_le_mul_of_nonneg_left sw (sub_nonneg.2 hq)
      linarith
    _ ≤ exp w * exp ((q - 1) * w) := by gcongr; linarith [add_one_le_exp ((q - 1) * w)]
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem GX_empty (m : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) : GX m v S ∅ x = ∏ i, if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else Fl m (v i ^ 2 * x ^ 2) := by
  simp [GX]

theorem sum_sq_prod (q : ℝ) (a b c : Fin n → ℝ) : ∑ S : Finset (Fin n), q ^ S.card * ((∏ i ∈ S, a i) * ∏ i, if i ∈ S then b i else c i) ^ 2 = ∏ i, (q * (a i * b i) ^ 2 + c i ^ 2) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  have e : ∏ i, (if i ∈ S then b i else c i) = (∏ i ∈ S, b i) * ∏ i ∈ univ \ S, c i := by
    rw [prod_ite]; congr 1
    · exact prod_congr (by ext; simp) fun _ _ => rfl
    · exact prod_congr (by ext; simp) fun _ _ => rfl
  rw [e, prod_mul_distrib, prod_const, prod_pow, prod_pow, prod_mul_distrib]; ring

theorem exp_unit (hv : ∑ i, v i ^ 2 = 1) (q x : ℝ) : ∏ i, exp (q * (v i ^ 2 * x ^ 2)) = exp (q * x ^ 2 / 2) ^ 2 := by
  rw [← exp_sum, ← mul_sum, ← sum_mul, hv, ← exp_natCast_mul]; congr 1; push_cast; ring

theorem far1 (hm : 1 ≤ m) (hq : 1 ≤ q) (hv : ∑ i, v i ^ 2 = 1) (x : ℝ) :
    ∑ S : Finset (Fin n), q ^ S.card * ((∏ i ∈ S, x * v i) * GX m v S ∅ x) ^ 2 ≤ exp (q * x ^ 2 / 2) ^ 2 := by
  simp only [GX_empty]
  rw [sum_sq_prod, ← exp_unit hv]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  refine le_trans (le_of_eq ?_) (coord_sq hm hq (w := v i ^ 2 * x ^ 2) (by positivity))
  ring
theorem far2 (hq : 0 ≤ q) (hv : ∑ i, v i ^ 2 = 1) (x : ℝ) :
    ∑ S : Finset (Fin n), q ^ S.card * (∏ i ∈ S, x * v i) ^ 2 ≤ exp (q * x ^ 2 / 2) ^ 2 := by
  have := sum_sq_prod q (fun i => x * v i) (fun _ => 1) fun _ => 1
  simp only [ite_self, prod_const_one, mul_one] at this
  rw [this, ← exp_unit hv]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have := add_one_le_exp (q * (v i ^ 2 * x ^ 2))
  linarith [show (x * v i) ^ 2 = v i ^ 2 * x ^ 2 by ring]

/-- The far vector. -/
theorem far (hm : 1 ≤ m) (hq : 1 ≤ q) (hv : ∑ i, v i ^ 2 = 1) (hx : 0 < x) (𝒟 : Finset (Finset (Fin n))) (h𝒟 : ∀ S ∈ 𝒟, S.Nonempty) :
    ∑ S ∈ 𝒟, (√q ^ (S.card - 1) * ((∏ i ∈ S, v i) * (x ^ (S.card - 1) * (GX m v S ∅ x - 1)))) ^ 2 ≤ (2 * exp (q * x ^ 2 / 2) / x) ^ 2 := by
  have q0 : 0 < q := by linarith
  have e0 := exp_pos (q * x ^ 2 / 2)
  have a := tri (univ : Finset (Finset (Fin n))) (f := fun S => √q ^ S.card * ((∏ i ∈ S, x * v i) * GX m v S ∅ x)) (g := fun S => -(√q ^ S.card * ∏ i ∈ S, x * v i)) e0.le e0.le
    (by refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) (far1 hm hq hv x)
        rw [mul_pow, ← pow_mul, mul_comm S.card, pow_mul, sq_sqrt q0.le])
    (by refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) (far2 q0.le hv x)
        rw [neg_sq, mul_pow, ← pow_mul, mul_comm S.card, pow_mul, sq_sqrt q0.le])
  rw [div_pow, le_div_iff₀ (by positivity), show 2 * exp (q * x ^ 2 / 2) = exp (q * x ^ 2 / 2) + exp (q * x ^ 2 / 2) by ring]
  refine le_trans ?_ a
  rw [sum_mul]
  refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ 𝒟) fun S _ _ => sq_nonneg _)
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := (h𝒟 S hS).card_pos; omega⟩
  rw [prod_mul_distrib, prod_const, hk, Nat.add_sub_cancel]
  have s1 : 1 ≤ √q ^ 2 := by rw [sq_sqrt q0.le]; exact hq
  have : √q ^ (k + 1) * (x ^ (k + 1) * (∏ i ∈ S, v i) * GX m v S ∅ x) + -(√q ^ (k + 1) * (x ^ (k + 1) * ∏ i ∈ S, v i)) =
      √q * (√q ^ k * ((∏ i ∈ S, v i) * (x ^ k * (GX m v S ∅ x - 1))) * x) := by ring
  rw [this, mul_pow √q, ← mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) s1

end
end Every.Band.Dual.Nrm
