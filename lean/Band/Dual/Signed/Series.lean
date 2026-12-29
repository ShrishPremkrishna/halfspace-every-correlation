import Erasure.Scalar

/-! # The series: derivatives of the arcsine and of the exponential series -/
namespace Every.Band.Dual.Sig
open Real Finset Every.Erasure
noncomputable section

/-! ## The binomial series -/

def mc (a : ℝ) (n : ℕ) : ℝ := Ring.choose (a + n - 1) n

theorem mc_step (a : ℝ) (n : ℕ) : (n + 1) * mc a (n + 1) = (a + n) * mc a n := by
  have h (n : ℕ) : (n.factorial : ℝ) * mc a n = (ascPochhammer ℝ n).eval a := by
    rw [mc, ← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  have h1 := h (n + 1)
  rw [ascPochhammer_succ_eval, ← h n, Nat.factorial_succ] at h1
  push_cast at h1
  have h0 : (n.factorial : ℝ) ≠ 0 := by positivity
  refine mul_left_cancel₀ h0 ?_
  linarith

theorem mc_zero (a : ℝ) : mc a 0 = 1 := by simp [mc]

theorem mc_sum (a : ℝ) {Z : ℝ} (h0 : 0 ≤ Z) (h1 : Z < 1) : HasSum (fun n => mc a n * Z ^ n) (1 / (1 - Z) ^ a) := by
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (y := Z) (by
    simp only [Metric.mem_eball, edist_zero_right]
    rw [eNorm_eq_nnNorm]; norm_cast
    rw [← NNReal.coe_lt_coe]; simpa [abs_of_nonneg h0] using h1)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mc, mul_comm] using h

/-- `c_l = binom(2l,l)/4^l`, as `ec l / K`. -/
theorem mc_ec (l : ℕ) : 2 / π * mc (1 / 2) l = ec l := by
  induction l with
  | zero => rw [mc_zero, ec_zero, mul_one]
  | succ l ih =>
    have a := mc_step (1 / 2) l
    have b := ec_step l
    have h0 : (2 * (l : ℝ) + 2) ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 ?_
    rw [b, ← ih]; linear_combination 2 * (2 / π) * a

theorem mc_up {a c : ℝ} (ha : a ≠ 0) (hc : c = a + 1) (l : ℕ) : mc c l = (a + l) / a * mc a l := by
  subst hc
  induction l with
  | zero => simp [mc_zero, ha]
  | succ l ih =>
    have h1 := mc_step (a + 1) l
    have h2 := mc_step a l
    have h0 : ((l : ℝ) + 1) ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 ?_
    rw [h1, ih]
    have : (↑l + 1) * ((a + ↑(l + 1)) / a * mc a (l + 1)) = (a + (l + 1)) / a * ((l + 1) * mc a (l + 1)) := by push_cast; ring
    rw [this, h2]; ring

variable {Z : ℝ}

/-- The four sums, with `R = (1-Z)^(-1/2)`, `v = Z/(1-Z)`. -/
theorem ec_sums (h0 : 0 ≤ Z) (h1 : Z < 1) :
    HasSum (fun l => ec l * Z ^ l) (2 / π * (1 / √(1 - Z))) ∧
    HasSum (fun l : ℕ => 2 * l * ec l * Z ^ l) (2 / π * (1 / √(1 - Z)) * (Z / (1 - Z))) ∧
    HasSum (fun l : ℕ => 2 * l * (2 * l - 1) * ec l * Z ^ l) (2 / π * (1 / √(1 - Z)) * (3 * (Z / (1 - Z)) ^ 2 + Z / (1 - Z))) ∧
    HasSum (fun l : ℕ => 2 * l * (2 * l - 1) * (2 * l - 2) * ec l * Z ^ l) (2 / π * (1 / √(1 - Z)) * (15 * (Z / (1 - Z)) ^ 3 + 9 * (Z / (1 - Z)) ^ 2)) := by
  have hp : 0 < 1 - Z := by linarith
  have e0 : (1 - Z) ^ (1 / 2 : ℝ) = √(1 - Z) := (sqrt_eq_rpow _).symm
  have ep (a : ℝ) : (1 - Z) ^ (a + 1) = (1 - Z) ^ a * (1 - Z) := by rw [rpow_add hp, rpow_one]
  have s0 := mc_sum (1 / 2) h0 h1
  have s1 := mc_sum (1 / 2 + 1) h0 h1
  have s2 := mc_sum (1 / 2 + 1 + 1) h0 h1
  have s3 := mc_sum (1 / 2 + 1 + 1 + 1) h0 h1
  rw [ep, ep, ep, e0] at s3
  rw [ep, ep, e0] at s2
  rw [ep, e0] at s1
  rw [e0] at s0
  have hs : √(1 - Z) ≠ 0 := (sqrt_pos.2 hp).ne'
  have hq := hp.ne'
  have m1 (l : ℕ) := mc_up (a := 1 / 2) (by norm_num) rfl l
  have m2 (l : ℕ) := mc_up (a := 1 / 2 + 1) (by norm_num) rfl l
  have m3 (l : ℕ) := mc_up (a := 1 / 2 + 1 + 1) (by norm_num) rfl l
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (s0.mul_left (2 / π)).congr_fun fun l => ?_
    rw [← mc_ec]; ring
  · have h := ((s1.sub s0).mul_left (2 / π)).congr_fun (g := fun l : ℕ => 2 * l * ec l * Z ^ l) fun l => by
      rw [← mc_ec, m1]; ring
    convert h using 1; field_simp; ring
  · have h := ((((s2.mul_left 3).sub (s1.mul_left 5)).add (s0.mul_left 2)).mul_left (2 / π)).congr_fun
      (g := fun l : ℕ => 2 * l * (2 * l - 1) * ec l * Z ^ l) fun l => by
      rw [← mc_ec, m2, m1]; ring
    convert h using 1; field_simp; ring
  · have h := (((((s3.mul_left 15).sub (s2.mul_left 36)).add (s1.mul_left 27)).sub (s0.mul_left 6)).mul_left (2 / π)).congr_fun
      (g := fun l : ℕ => 2 * l * (2 * l - 1) * (2 * l - 2) * ec l * Z ^ l) fun l => by
      rw [← mc_ec, m3, m2, m1]; ring
    convert h using 1; field_simp; ring

/-- `J_z = ∑ a_j z^(j-1)`. -/
theorem aj_sum {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : HasSum (fun l : ℕ => aj (2 * l + 1) * (z ^ 2) ^ l) (G z / z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun l => mul_nonneg (aj_nonneg _) (by positivity)]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have e (M : ℕ) : ∑ i ∈ range (M + 1), aj (2 * i + 1) * (z ^ 2) ^ i = ser M z / z := by
    rw [ser, sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [pow_succ z (2 * i), pow_mul]; field_simp
  simp only [e]
  refine Filter.Tendsto.div_const ?_ z
  have hz : z ^ 2 < 1 := by nlinarith
  have t : Filter.Tendsto (fun M : ℕ => G z - 2 / π * (z ^ (2 * M + 3) / (1 - z ^ 2))) Filter.atTop (nhds (G z - 2 / π * (0 / (1 - z ^ 2)))) := by
    refine Filter.Tendsto.const_sub _ ((Filter.Tendsto.div_const ?_ _).const_mul _)
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp ?_
    exact Filter.tendsto_atTop_mono (fun M => by change M ≤ 2 * M + 3; omega) Filter.tendsto_id
  rw [zero_div, mul_zero, sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun M => by linarith [le_ser M h0.le h1]) fun M => ser_le M h0.le h1.le

/-! ## The exponential series, `y ≥ 0` -/

/-- `1/((2l)!!)`. -/
def ep (l : ℕ) : ℝ := 1 / (2 ^ l * (l.factorial : ℝ))

theorem ep_nonneg (l : ℕ) : 0 ≤ ep l := by unfold ep; positivity
theorem ep_step (l : ℕ) : 2 * (l + 1) * ep (l + 1) = ep l := by
  unfold ep; rw [Nat.factorial_succ]; push_cast; field_simp; ring

theorem ep_sums (y : ℝ) :
    HasSum (fun l => ep l * y ^ l) (exp (y / 2)) ∧ HasSum (fun l : ℕ => 2 * l * ep l * y ^ l) (y * exp (y / 2)) ∧
    HasSum (fun l : ℕ => 2 * l * (2 * l - 1) * ep l * y ^ l) ((y + y ^ 2) * exp (y / 2)) := by
  have a : HasSum (fun l => ep l * y ^ l) (exp (y / 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (y / 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun fun l => ?_
    rw [ep, div_pow]; field_simp
  have b : HasSum (fun l : ℕ => 2 * l * ep l * y ^ l) (y * exp (y / 2)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    refine (a.mul_left y).congr_fun fun l => ?_
    rw [← ep_step l]; push_cast; ring
  refine ⟨a, b, ?_⟩
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have h := (a.add b).mul_left y
  rw [show y * (exp (y / 2) + y * exp (y / 2)) = (y + y ^ 2) * exp (y / 2) by ring] at h
  refine h.congr_fun fun l => ?_
  have := ep_step l
  push_cast
  linear_combination (y * (2 * l + 1) * y ^ l) * this

end
end Every.Band.Dual.Sig
