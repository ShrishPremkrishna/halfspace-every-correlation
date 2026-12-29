import Below.Small.Brak
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # The contractions of the Hermite tests as polynomials in the power sums: the two recursions

`Cg v k h = ∑_{|S| = k} ∏_S v_i² [y^h] C_S` is the coefficient of `z^k y^h` in `∏ (F_0 (y b_i) + z b_i T_0 (y b_i))`, `b_i = v_i²`. In `k`: Newton's identity
for `x_i = b_i Q (y b_i)`, `Q = T_0 / F_0`. In `h` for `k = 0`: the logarithmic derivative. -/
namespace Every.Band.Price
open Real Finset Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small
open scoped PowerSeries
noncomputable section
variable {n : ℕ}

/-- The power sums of `v_i²`. -/
def ps (v : Fin n → ℝ) (r : ℕ) : ℝ := ∑ i, (v i ^ 2) ^ r
def Cg (v : Fin n → ℝ) (k h : ℕ) : ℝ := lv k fun S => (∏ i ∈ S, v i ^ 2) * PowerSeries.coeff h (Cs v S)
def Qs : ℝ⟦X⟧ := T0s * F0s⁻¹
def Ms : ℝ⟦X⟧ := PowerSeries.derivative F0s * F0s⁻¹
def tau (r i : ℕ) : ℝ := PowerSeries.coeff i (Qs ^ r)
def mu (i : ℕ) : ℝ := PowerSeries.coeff i Ms

theorem F0_ne : PowerSeries.constantCoeff F0s ≠ 0 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cF0]; exact one_ne_zero
theorem QF : Qs * F0s = T0s := by rw [Qs, mul_assoc, PowerSeries.inv_mul_cancel _ F0_ne, mul_one]
theorem MF : Ms * F0s = PowerSeries.derivative F0s := by rw [Ms, mul_assoc, PowerSeries.inv_mul_cancel _ F0_ne, mul_one]

/-- `x_i`. -/
def xs (v : Fin n → ℝ) (i : Fin n) : ℝ⟦X⟧ := PowerSeries.C (v i ^ 2) * PowerSeries.rescale (v i ^ 2) Qs

theorem Cs_fac (v : Fin n → ℝ) (S : Finset (Fin n)) : PowerSeries.C (∏ i ∈ S, v i ^ 2) * Cs v S = Cs v ∅ * ∏ i ∈ S, xs v i := by
  have e : ∀ i, PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s) = PowerSeries.rescale (v i ^ 2) F0s * if i ∈ S then PowerSeries.rescale (v i ^ 2) Qs else 1 := fun i => by
    split_ifs
    · rw [← map_mul, mul_comm, QF]
    · rw [mul_one]
  have e0 : Cs v ∅ = ∏ i, PowerSeries.rescale (v i ^ 2) F0s := by rw [Cs]; simp
  rw [e0, Cs, prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_ite_mem, univ_inter, map_prod]
  simp only [xs, prod_mul_distrib]; ring

theorem Cg_coeff (v : Fin n → ℝ) (k h : ℕ) : Cg v k h = PowerSeries.coeff h (Cs v ∅ * ∑ S ∈ powersetCard k univ, ∏ i ∈ S, xs v i) := by
  rw [Cg, lv, mul_sum, map_sum]
  exact sum_congr rfl fun S _ => by rw [← Cs_fac, PowerSeries.coeff_C_mul]

theorem psum_coeff (v : Fin n → ℝ) (r i : ℕ) : PowerSeries.coeff i (∑ j, xs v j ^ r) = tau r i * ps v (r + i) := by
  rw [map_sum, ps, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [xs, mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, tau, pow_add]; ring

theorem newton (v : Fin n → ℝ) (k : ℕ) : (k : ℝ⟦X⟧) * ∑ S ∈ powersetCard k univ, ∏ i ∈ S, xs v i =
    ∑ r ∈ range k, (-1) ^ r * ((∑ S ∈ powersetCard (k - 1 - r) univ, ∏ i ∈ S, xs v i) * ∑ j, xs v j ^ (r + 1)) := by
  have h := congrArg (MvPolynomial.aeval (xs v)) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.esymm, map_prod, MvPolynomial.aeval_X, MvPolynomial.psum] at h
  rw [h, mul_sum, sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, ite_eq_right (lt_irrefl k), add_zero, ← sum_range_reflect]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  rw [ite_eq_left (by omega), show k - (k - 1 - r) = r + 1 by omega]
  have : (-1 : ℝ⟦X⟧) ^ (k + 1) * (-1) ^ (k - 1 - r) = (-1) ^ r := by
    rw [← pow_add, show k + 1 + (k - 1 - r) = r + 2 * (k - r) by omega, pow_add, pow_mul]; norm_num
  rw [← this]; ring

/-- The recursion in `k`. -/
theorem rec_k (v : Fin n → ℝ) (k h : ℕ) : (k : ℝ) * Cg v k h =
    ∑ r ∈ range k, ∑ i ∈ range (h + 1), (-1) ^ r * tau (r + 1) i * (ps v (r + 1 + i) * Cg v (k - 1 - r) (h - i)) := by
  have e : (k : ℝ) * Cg v k h = PowerSeries.coeff h (Cs v ∅ * ((k : ℝ⟦X⟧) * ∑ S ∈ powersetCard k univ, ∏ i ∈ S, xs v i)) := by
    rw [Cg_coeff, mul_left_comm, ← map_natCast (PowerSeries.C : ℝ →+* ℝ⟦X⟧) k, PowerSeries.coeff_C_mul]
  rw [e, newton, mul_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  have e2 : Cs v ∅ * ((-1) ^ r * ((∑ S ∈ powersetCard (k - 1 - r) univ, ∏ i ∈ S, xs v i) * ∑ j, xs v j ^ (r + 1))) =
      PowerSeries.C ((-1) ^ r) * ((∑ j, xs v j ^ (r + 1)) * (Cs v ∅ * ∑ S ∈ powersetCard (k - 1 - r) univ, ∏ i ∈ S, xs v i)) := by
    rw [map_pow, map_neg, map_one]; ring
  rw [e2, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [psum_coeff, ← Cg_coeff]; ring

theorem deriv_rescale (b : ℝ) (f : ℝ⟦X⟧) : PowerSeries.derivative (PowerSeries.rescale b f) = PowerSeries.C b * PowerSeries.rescale b (PowerSeries.derivative f) := by
  ext i; simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]; ring

theorem deriv_C0 (v : Fin n → ℝ) : PowerSeries.derivative (Cs v ∅) = (∑ i, PowerSeries.C (v i ^ 2) * PowerSeries.rescale (v i ^ 2) Ms) * Cs v ∅ := by
  have e0 : Cs v ∅ = ∏ i, PowerSeries.rescale (v i ^ 2) F0s := by rw [Cs]; simp
  rw [e0]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Derivation.leibniz, ih, deriv_rescale, ← MF, map_mul, smul_eq_mul, smul_eq_mul]; ring

/-- The recursion in `h`, `k = 0`. -/
theorem rec_h (v : Fin n → ℝ) (h : ℕ) : ((h : ℝ) + 1) * Cg v 0 (h + 1) = ∑ i ∈ range (h + 1), mu i * (ps v (i + 1) * Cg v 0 (h - i)) := by
  have e : ∀ m, Cg v 0 m = PowerSeries.coeff m (Cs v ∅) := fun m => by rw [Cg_coeff]; simp
  have d := congrArg (PowerSeries.coeff h) (deriv_C0 v)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at d
  rw [e, mul_comm, d]
  refine sum_congr rfl fun i _ => ?_
  rw [e, map_sum, mu, ps, ← mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_succ]; ring

theorem Cg_00 (v : Fin n → ℝ) : Cg v 0 0 = 1 := by rw [Cg, lv, powersetCard_zero, sum_singleton, prod_empty, one_mul, (cS012 v ∅).1]

end
end Every.Band.Price
