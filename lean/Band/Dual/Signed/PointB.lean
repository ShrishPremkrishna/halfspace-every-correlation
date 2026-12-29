import Band.Dual.Signed.Point

/-! # `Signed`, both sides, for abstract weights -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure
open scoped Nat
noncomputable section
variable {n : ℕ} {b : Fin n → ℝ} {x s : ℝ}

theorem F0_nonneg (x : ℝ) : 0 ≤ F0 x := (F0_sum x).nonneg fun l => wt_nonneg x l

/-- The main term `(l-3) B (y² F_0/24 - y N/6)` at `l = 1`. -/
def L1 (b : Fin n → ℝ) (x : ℝ) : ℝ := -(∑ i, b i ^ 2) * ((x ^ 2) ^ 2 * F0 x / 12 - x ^ 2 * exp (x ^ 2 / 2) / 3)

/-- `Signed`, lower side, with `B²` and `D` kept. -/
theorem point_low (hF : Fac9) (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i = 1) (hw : ∀ i, b i * x ^ 2 ≤ 1) :
    L1 b x - exp (x ^ 2 / 2) * (0.035 * (∑ i, b i ^ 3) * (x ^ 2) ^ 3 + (∑ i, b i ^ 3) * (x ^ 2) ^ 2 / 3 +
      (∑ i, b i ^ 2) ^ 2 * ((x ^ 2) ^ 2 + (x ^ 2) ^ 3) / 6 + 0.17 * (∑ i, b i ^ 2) ^ 2 * (x ^ 2) ^ 3 / 3) ≤
      AA b x fun S => Gb b (x ^ 2) S - 1 := by
  have m := AA_mono (x := x) hb (Gb_low hF hb (sq_nonneg x) hw)
  rw [AA_add, AA_mul, AA_mul] at m
  refine le_trans ?_ m
  obtain ⟨a1, -⟩ := AA_one (x := x) hb h1
  obtain ⟨w1, w2⟩ := AA_w (x := x) hb h1
  have f1 := F0_le x
  have B0 : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have D0 : 0 ≤ ∑ i, b i ^ 3 := sum_nonneg fun i _ => pow_nonneg (hb i) 3
  have y0 := sq_nonneg x
  rw [L1]
  generalize ∑ i, b i ^ 2 = B at *
  generalize ∑ i, b i ^ 3 = D at *
  generalize x ^ 2 = y at *
  generalize exp (y / 2) = N at *
  have k1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ B * y ^ 2 / 12 + 0.035 * D * y ^ 3 by positivity)
  have k2 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 0.035 * D * y ^ 3 by positivity)
  have k3 := mul_le_mul_of_nonneg_left w2 (show 0 ≤ y / 3 by positivity)
  have k4 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ y / 3 * (0.17 * B * y ^ 2) by positivity)
  linear_combination k1 + k2 + k3 + k4

/-- The exponents of `Signed`: one factor marked, the others `g = 1` or `g = e^(w/3)`. -/
theorem mark_exp (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i = 1) (hs : ∀ i, b i ≤ s) (hw : ∀ i, b i * x ^ 2 ≤ 1)
    (hB : (∑ i, b i ^ 2) * x ^ 2 ≤ 0.0708) (i : Fin n) :
    exp (b i * x ^ 2 / 2) * exp ((x * ∑ k ∈ univ.erase i, b k * 1) ^ 2 / 2) ≤ exp (x ^ 2 / 2) * exp (-((1 - s) * b i * x ^ 2 / 2)) ∧
    exp (b i * x ^ 2 / 2) * exp ((x * ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3)) ^ 2 / 2) ≤
      exp (x ^ 2 / 2) * exp (-((1 - s) * b i * x ^ 2 / 2)) * exp (0.403 * (∑ i, b i ^ 2) * (x ^ 2) ^ 2) := by
  have y0 := sq_nonneg x
  have B0 : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have e1 : ∑ k ∈ univ.erase i, b k = 1 - b i := by rw [← h1, ← add_sum_erase _ _ (mem_univ i)]; ring
  have b1 : b i ≤ 1 := h1 ▸ single_le_sum (fun k _ => hb k) (mem_univ i)
  have e2 : ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3) ≤ 1 - b i + 0.396 * ((∑ i, b i ^ 2) * x ^ 2) := by
    have : ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3) ≤ ∑ k ∈ univ.erase i, (b k + 0.396 * (b k ^ 2 * x ^ 2)) := sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_left (third_exp (mul_nonneg (hb k) y0) (hw k)) (hb k)
      linear_combination this
    refine this.trans ?_
    rw [sum_add_distrib, e1, ← mul_sum, sum_mul]
    have := sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (f := fun k => b k ^ 2 * x ^ 2) fun k _ _ => by positivity
    linarith
  have e0 : 0 ≤ ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3) := sum_nonneg fun k _ => mul_nonneg (hb k) (exp_pos _).le
  have q : b i * (b i * x ^ 2) ≤ s * (b i * x ^ 2) := mul_le_mul_of_nonneg_right (hs i) (mul_nonneg (hb i) y0)
  constructor
  · simp only [mul_one]
    rw [e1, ← exp_add, ← exp_add, exp_le_exp]
    linear_combination q / 2
  · have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 e2 2) y0
    have B1 : 0 ≤ (∑ i, b i ^ 2) * x ^ 2 := mul_nonneg B0 y0
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp, mul_pow x]
    generalize ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3) = E at *
    generalize ∑ i, b i ^ 2 = B at *
    generalize x ^ 2 = y at *
    have t1 : 0 ≤ (B * y) * y * b i := mul_nonneg (mul_nonneg B1 y0) (hb i)
    have t2 := mul_le_mul_of_nonneg_left hB (mul_nonneg B1 y0)
    have t3 := mul_nonneg B1 y0
    linear_combination p / 2 + q / 2 + 0.396 * t1 + 0.078408 * t2 + (0.007 - 0.078408 * 0.0708) * t3

/-- `Signed`, upper side, with `B²` and `D` kept. -/
theorem point_up (hF : Fac9) (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i = 1) (hs : ∀ i, b i ≤ s) (s1 : s ≤ 1) (hw : ∀ i, b i * x ^ 2 ≤ 1)
    (hB : (∑ i, b i ^ 2) * x ^ 2 ≤ 0.0708) (hB2 : (∑ i, b i ^ 2) * (x ^ 2) ^ 2 ≤ 0.99) :
    (AA b x fun S => Gb b (x ^ 2) S - 1) ≤ L1 b x + exp (x ^ 2 / 2) * ((∑ i, b i ^ 2) ^ 2 * (0.126 * (x ^ 2) ^ 3 + (x ^ 2) ^ 4 / 288) -
      (∑ i, b i ^ 3) * ((1 - s) / 6 * ((x ^ 2) ^ 2 - (1 - s) * s / 4 * (x ^ 2) ^ 3))) := by
  have y0 := sq_nonneg x
  have c0 (i : Fin n) : 0 ≤ exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3 := div_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (hb i) y0)) zero_le_three
  have m := AA_mono (x := x) hb (Gb_up hF hb y0 hw)
  rw [AA_add, AA_mul, AA_mul, AA_add] at m
  have a1 := AA_mark (g := fun _ => 1) (h := fun i => exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3) (x := x) hb (fun _ => zero_le_one) c0
  have a2 := AA_mark (g := fun i => exp (b i * x ^ 2 / 3)) (h := fun i => exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3) (x := x) hb (fun _ => (exp_pos _).le) c0
  have B0 : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hv := half_exp (t := 0.403 * (∑ i, b i ^ 2) * (x ^ 2) ^ 2) (by positivity) (by linarith)
  have E := mark_exp hb h1 hs hw hB
  -- one marked index
  have t (i : Fin n) : (b i * (exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3) * exp ((x * ∑ k ∈ univ.erase i, b k * 1) ^ 2 / 2) +
      b i * (exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3) * exp ((x * ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3)) ^ 2 / 2)) / 2 ≤
      exp (x ^ 2 / 2) * (x ^ 2 / 3 * (1 + 0.615 * (0.403 * (∑ i, b i ^ 2) * (x ^ 2) ^ 2)) * b i ^ 2 - (1 - s) / 6 * (x ^ 2) ^ 2 * b i ^ 3 +
        (1 - s) ^ 2 / 24 * (x ^ 2) ^ 3 * (s * b i ^ 3)) := by
    obtain ⟨e1, e2⟩ := E i
    have u0 : 0 ≤ (1 - s) * b i * x ^ 2 / 2 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 s1) (hb i)) y0) zero_le_two
    have g1 : exp (-((1 - s) * b i * x ^ 2 / 2)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 u0)
    have g2 := exp_neg_two u0
    have g0 := exp_pos (-((1 - s) * b i * x ^ 2 / 2))
    have N0 := exp_pos (x ^ 2 / 2)
    have b3 : b i ^ 4 ≤ s * b i ^ 3 := by have := mul_le_mul_of_nonneg_right (hs i) (pow_nonneg (hb i) 3); linear_combination this
    have b2 : 0 ≤ b i ^ 2 * x ^ 2 / 3 := by positivity
    have v0 : 0 ≤ 0.403 * (∑ i, b i ^ 2) * (x ^ 2) ^ 2 := by positivity
    generalize exp (-((1 - s) * b i * x ^ 2 / 2)) = G at *
    generalize exp ((x * ∑ k ∈ univ.erase i, b k * 1) ^ 2 / 2) = X at *
    generalize exp ((x * ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3)) ^ 2 / 2) = Z at *
    generalize 0.403 * (∑ i, b i ^ 2) * (x ^ 2) ^ 2 = w at *
    generalize exp w = V at *
    generalize exp (x ^ 2 / 2) = N at *
    generalize exp (b i * x ^ 2 / 2) = H at *
    generalize x ^ 2 = y at *
    have k1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) b2
    have k2 := mul_le_mul_of_nonneg_left hv (mul_nonneg b2 (mul_nonneg N0.le g0.le))
    have k3 := mul_le_mul_of_nonneg_left g1 (mul_nonneg b2 (mul_nonneg N0.le v0))
    have k4 := mul_le_mul_of_nonneg_left g2 (mul_nonneg b2 N0.le)
    have k5 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ N * ((1 - s) ^ 2 / 24 * y ^ 3) by positivity)
    linear_combination k1 / 2 + k2 + 0.615 * k3 + k4 + k5
  have T := sum_le_sum fun i (_ : i ∈ univ) => t i
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at T
  -- the unmarked part
  obtain ⟨-, o2⟩ := AA_one (x := x) hb h1
  have q0 : 0 ≤ (∑ i, b i ^ 2) * (x ^ 2) ^ 2 / 12 := by positivity
  have o3 := mul_le_mul_of_nonneg_left o2 (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 q0)))
  have o4 := exp_neg_two q0
  have o5 := one_sub_le_exp_neg ((∑ i, b i ^ 2) * (x ^ 2) ^ 2 / 12)
  have f0 := F0_nonneg x
  have f1 := F0_le x
  have N0 := exp_pos (x ^ 2 / 2)
  rw [L1]
  beta_reduce at a1 a2
  generalize ∑ i, b i * (exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3) * exp ((x * ∑ k ∈ univ.erase i, b k * 1) ^ 2 / 2) = X at *
  generalize ∑ i, b i * (exp (b i * x ^ 2 / 2) * (b i * x ^ 2) / 3) * exp ((x * ∑ k ∈ univ.erase i, b k * exp (b k * x ^ 2 / 3)) ^ 2 / 2) = Z at *
  generalize exp (-((∑ i, b i ^ 2) * (x ^ 2) ^ 2 / 12)) = Q at *
  generalize ∑ i, b i ^ 2 = B at *
  generalize ∑ i, b i ^ 3 = D at *
  generalize exp (x ^ 2 / 2) = N at *
  generalize x ^ 2 = y at *
  have r1 := mul_le_mul_of_nonneg_right o4 f0
  have r2 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ (B * y ^ 2 / 12) ^ 2 / 2 by positivity)
  have r3 := mul_le_mul_of_nonneg_right o5 (show 0 ≤ B * (y * N) / 2 by positivity)
  have r4 : 0 ≤ N * B ^ 2 * y ^ 3 := by positivity
  linear_combination m + a1 / 2 + a2 / 2 + T + o3 + r1 + r2 + r3 + (0.126 - 1 / 24 - 0.615 * 0.403 / 3) * r4

end
end Every.Band.Dual.Sig
