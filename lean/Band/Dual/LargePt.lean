import Band.Dual.Norms.Local
import Band.Dual.Norms.Coef
import Wide.Tensor

/-! # `Large`: the distance of `(cos u, sin u)` and `e^(-u²/2) (1, u)`, and of their tensor products

With `c = ⟨X, Y⟩`, `n = ‖Y‖²` the squared distance of the products is `1 - 2 ∏ c + ∏ n`. -/
namespace Every.Band.Dual.Lrg
open Real Finset Every.Erasure.Wide
noncomputable section
variable {n : ℕ} {u : ℝ}

theorem nn {f f' : ℝ → ℝ} (h : ∀ u, HasDerivAt f (f' u) u) (h0 : f 0 = 0) (hp : ∀ u, 0 < u → 0 ≤ f' u) (hu : 0 ≤ u) : 0 ≤ f u := by
  have m := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    fun x hx => by rw [(h x).deriv]; exact hp x (by simpa using hx)
  have := m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  rwa [h0] at this

def cc (u : ℝ) : ℝ := exp (-(u ^ 2 / 2)) * (cos u + u * sin u)
def nu (u : ℝ) : ℝ := exp (-(u ^ 2 / 2)) ^ 2 * (1 + u ^ 2)

theorem dexp (u : ℝ) : HasDerivAt (fun u : ℝ => exp (-(u ^ 2 / 2))) (-(u * exp (-(u ^ 2 / 2)))) u := by
  have h := (((hasDerivAt_pow 2 u).div_const 2).neg).exp
  simp only [Pi.neg_apply] at h
  refine h.congr_deriv ?_; push_cast; ring
theorem dcc (u : ℝ) : HasDerivAt cc (-(u ^ 2 * sin u * exp (-(u ^ 2 / 2)))) u := by
  have h := (dexp u).mul ((hasDerivAt_cos u).add ((hasDerivAt_id u).mul (hasDerivAt_sin u)))
  refine h.congr_deriv ?_; simp only [id, Pi.add_apply, Pi.mul_apply]; ring
theorem dnu (u : ℝ) : HasDerivAt nu (-(2 * u ^ 3 * exp (-(u ^ 2 / 2)) ^ 2)) u := by
  have h := ((dexp u).pow 2).mul (((hasDerivAt_pow 2 u).const_add 1))
  refine h.congr_deriv ?_; simp only [Pi.pow_apply]; push_cast; ring

theorem e_pos (u : ℝ) : 0 < exp (-(u ^ 2 / 2)) := exp_pos _
theorem e_le (u : ℝ) : exp (-(u ^ 2 / 2)) ≤ 1 := by rw [exp_le_one_iff]; linarith [sq_nonneg u]
theorem e_ge (u : ℝ) : 1 - u ^ 2 / 2 ≤ exp (-(u ^ 2 / 2)) := by have := add_one_le_exp (-(u ^ 2 / 2)); linarith
theorem e_mul (u : ℝ) : exp (-(u ^ 2 / 2)) * (1 + u ^ 2 / 2) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u ^ 2 / 2)) (e_pos u).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h; linarith

theorem sin_up (hu : 0 ≤ u) : sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have := mul_le_mul_of_nonneg_left (sinc_up4 u) hu; rw [mul_sinc] at this; linarith
theorem sin_lo (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ sin u := by
  have := mul_le_mul_of_nonneg_left (sinc_lo2 u) hu; rw [mul_sinc] at this; linarith

/-- The squared distance. -/
theorem dist_pos (hu : 0 ≤ u) : 1 - 2 * cc u + nu u ≤ u ^ 6 / 9 := by
  have h : 0 ≤ u ^ 6 / 9 - (1 - 2 * cc u + nu u) := by
    refine nn (f := fun u => u ^ 6 / 9 - (1 - 2 * cc u + nu u)) (f' := fun u => 2 * u ^ 2 * (u ^ 3 / 3 - exp (-(u ^ 2 / 2)) * (sin u - u * exp (-(u ^ 2 / 2))))) (fun u => ?_) ?_ (fun u h => ?_) hu
    · have h := ((hasDerivAt_pow 6 u).div_const 9).sub ((((dcc u).const_mul 2).const_sub 1).add (dnu u))
      refine h.congr_deriv ?_; push_cast; ring
    · norm_num [cc, nu]
    · refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      have a1 := sin_up h.le
      have a2 := mul_le_mul_of_nonneg_left (e_ge u) h.le
      have a3 : sin u - u * exp (-(u ^ 2 / 2)) ≤ u ^ 3 / 3 * (1 + u ^ 2 / 2) := by
        have : 0 < u ^ 5 := by positivity
        nlinarith
      calc _ ≤ exp (-(u ^ 2 / 2)) * (u ^ 3 / 3 * (1 + u ^ 2 / 2)) := mul_le_mul_of_nonneg_left a3 (e_pos u).le
        _ = u ^ 3 / 3 * (exp (-(u ^ 2 / 2)) * (1 + u ^ 2 / 2)) := by ring
        _ ≤ u ^ 3 / 3 * 1 := mul_le_mul_of_nonneg_left (e_mul u) (by positivity)
        _ = _ := mul_one _
  linarith

theorem nu_pos (hu : 0 ≤ u) : 1 - nu u ≤ u ^ 4 / 2 := by
  have h : 0 ≤ u ^ 4 / 2 - (1 - nu u) := by
    refine nn (f := fun u => u ^ 4 / 2 - (1 - nu u)) (f' := fun u => 2 * u ^ 3 * (1 - exp (-(u ^ 2 / 2)) ^ 2)) (fun u => ?_) ?_ (fun u h => ?_) hu
    · have h := ((hasDerivAt_pow 4 u).div_const 2).sub ((dnu u).const_sub 1)
      refine h.congr_deriv ?_; push_cast; ring
    · simp [nu]
    · exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ (e_pos u).le (e_le u)))
  linarith

theorem diff_pos (hu : 0 ≤ u) : |cc u - nu u| ≤ 4 / 9 * u ^ 4 := by
  have h1 : 0 ≤ 4 / 9 * u ^ 4 - (cc u - nu u) := by
    refine nn (f := fun u => 4 / 9 * u ^ 4 - (cc u - nu u)) (f' := fun u => u ^ 2 * (16 / 9 * u + sin u * exp (-(u ^ 2 / 2)) - 2 * u * exp (-(u ^ 2 / 2)) ^ 2)) (fun u => ?_) ?_ (fun u h => ?_) hu
    · have h := ((hasDerivAt_pow 4 u).const_mul (4 / 9)).sub ((dcc u).sub (dnu u))
      refine h.congr_deriv ?_; push_cast; ring
    · simp [cc, nu]
    · refine mul_nonneg (sq_nonneg u) ?_
      have a1 := mul_le_mul_of_nonneg_right (sin_lo h.le) (e_pos u).le
      have a2 := e_mul u
      have a3 := e_pos u
      have a4 := e_le u
      set E := exp (-(u ^ 2 / 2))
      have a5 : 0 ≤ 16 / 9 + E * (1 - u ^ 2 / 6) - 2 * E ^ 2 := by nlinarith [mul_nonneg a3.le (sub_nonneg.2 a4)]
      have := mul_nonneg h.le a5; nlinarith
  have h2 : 0 ≤ 4 / 9 * u ^ 4 + (cc u - nu u) := by
    refine nn (f := fun u => 4 / 9 * u ^ 4 + (cc u - nu u)) (f' := fun u => u ^ 2 * (16 / 9 * u - sin u * exp (-(u ^ 2 / 2)) + 2 * u * exp (-(u ^ 2 / 2)) ^ 2)) (fun u => ?_) ?_ (fun u h => ?_) hu
    · have h := ((hasDerivAt_pow 4 u).const_mul (4 / 9)).add ((dcc u).sub (dnu u))
      refine h.congr_deriv ?_; push_cast; ring
    · simp [cc, nu]
    · refine mul_nonneg (sq_nonneg u) ?_
      have a1 := mul_le_mul_of_nonneg_right (sin_le h.le) (e_pos u).le
      have a2 := mul_le_mul_of_nonneg_left (e_le u) h.le
      have : 0 ≤ 2 * u * exp (-(u ^ 2 / 2)) ^ 2 := by positivity
      linarith
  rw [abs_le]; constructor <;> linarith

theorem cc_abs (u : ℝ) : cc |u| = cc u := by
  rcases abs_choice u with h | h <;> rw [h]; simp [cc]
theorem nu_abs (u : ℝ) : nu |u| = nu u := by simp [nu]

/-- All that the products need of one coordinate. -/
theorem coord (u : ℝ) : |cc u| ≤ 1 ∧ 0 ≤ nu u ∧ nu u ≤ 1 ∧ 0 ≤ 1 - 2 * cc u + nu u ∧ 1 - 2 * cc u + nu u ≤ u ^ 6 / 9 ∧ 1 - nu u ≤ u ^ 4 / 2 ∧ |cc u - nu u| ≤ 4 / 9 * u ^ 4 := by
  have k1 := dist_pos (abs_nonneg u); have k2 := nu_pos (abs_nonneg u); have k3 := diff_pos (abs_nonneg u)
  rw [cc_abs, nu_abs, Even.pow_abs (by decide)] at k1; rw [nu_abs, Even.pow_abs (by decide)] at k2; rw [cc_abs, nu_abs, Even.pow_abs (by decide)] at k3
  have s := sin_sq_add_cos_sq u
  have n0 : 0 ≤ nu u := mul_nonneg (sq_nonneg _) (by positivity)
  have n1 : nu u ≤ 1 := by
    have h := add_one_le_exp (u ^ 2)
    have e : exp (-(u ^ 2 / 2)) ^ 2 * exp (u ^ 2) = 1 := by rw [← exp_natCast_mul, ← exp_add]; push_cast; ring_nf; simp
    rw [← e]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have e : 1 - 2 * cc u + nu u = (cos u - exp (-(u ^ 2 / 2))) ^ 2 + (sin u - u * exp (-(u ^ 2 / 2))) ^ 2 := by unfold cc nu; linear_combination -s
  refine ⟨?_, n0, n1, by rw [e]; positivity, k1, k2, k3⟩
  refine abs_le_of_sq_le_sq ?_ zero_le_one
  have e2 : cc u ^ 2 + exp (-(u ^ 2 / 2)) ^ 2 * (sin u - u * cos u) ^ 2 = nu u := by unfold cc nu; linear_combination exp (-(u ^ 2 / 2)) ^ 2 * (1 + u ^ 2) * s
  have : 0 ≤ exp (-(u ^ 2 / 2)) ^ 2 * (sin u - u * cos u) ^ 2 := by positivity
  linarith

/-- The products. -/
theorem prods (J : Finset (Fin n)) (w : Fin n → ℝ) :
    1 - 2 * ∏ j ∈ J, cc (w j) + ∏ j ∈ J, nu (w j) ≤ (∑ j ∈ J, w j ^ 6) / 9 + (∑ j ∈ J, w j ^ 4) ^ 2 / 9 ∧
    |∏ j ∈ J, cc (w j) - ∏ j ∈ J, nu (w j)| ≤ 4 / 9 * ∑ j ∈ J, w j ^ 4 := by
  induction J using Finset.induction_on with
  | empty => norm_num
  | insert i J hi ih =>
    obtain ⟨i1, i2⟩ := ih
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := coord (w i)
    have hC : |∏ j ∈ J, cc (w j)| ≤ 1 := by rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => (coord (w j)).1
    rw [prod_insert hi, prod_insert hi, sum_insert hi, sum_insert hi]
    set A := ∏ j ∈ J, cc (w j)
    set N := ∏ j ∈ J, nu (w j)
    set c := cc (w i)
    set m := nu (w i)
    set P := ∑ j ∈ J, w j ^ 4
    have P0 : 0 ≤ P := sum_nonneg fun _ _ => by positivity
    have p0 : 0 ≤ w i ^ 4 := by positivity
    constructor
    · have a1 : A * (1 - 2 * c + m) ≤ w i ^ 6 / 9 := (mul_le_mul_of_nonneg_right (abs_le.1 hC).2 h4).trans (by linarith)
      have a2 : (1 - m) * (A - N) ≤ w i ^ 4 / 2 * (4 / 9 * P) :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans i2) (by linarith)).trans (mul_le_mul_of_nonneg_right h6 (by positivity))
      nlinarith [sq_nonneg (w i ^ 4)]
    · have e : c * A - m * N = A * (c - m) + m * (A - N) := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h2]
      have a1 := mul_le_mul hC h7 (abs_nonneg _) zero_le_one
      have a2 := mul_le_mul h3 i2 (abs_nonneg _) zero_le_one
      linarith

/-- The inner product of two tensor products. -/
theorem ten_dot (J : Finset (Fin n)) (u0 u1 w0 w1 : Fin n → ℝ) : ∑ S ∈ J.powerset, ten J u0 u1 S * ten J w0 w1 S = ∏ j ∈ J, (u0 j * w0 j + u1 j * w1 j) := by
  induction J using Finset.induction_on with
  | empty => simp [ten]
  | insert i J hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, prod_insert hi, ← ih, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨a, b⟩ := ten_insert hi u0 u1 (mem_powerset.1 hS)
    obtain ⟨a', b'⟩ := ten_insert hi w0 w1 (mem_powerset.1 hS)
    rw [a, b, a', b']; ring

/-- The difference at frequency `x`. -/
def dT (v : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) : ℝ :=
  ten univ (fun i => cos (x * v i)) (fun i => sin (x * v i)) S - ten univ (fun i => exp (-((x * v i) ^ 2 / 2))) (fun i => x * v i * exp (-((x * v i) ^ 2 / 2))) S

theorem dT_sum (v : Fin n → ℝ) (x : ℝ) : ∑ S : Finset (Fin n), dT v S x ^ 2 ≤ ((∑ i, v i ^ 6) * x ^ 6 + (∑ i, v i ^ 4) ^ 2 * x ^ 8) / 9 := by
  have h := (prods univ fun i => x * v i).1
  have e : ∑ S : Finset (Fin n), dT v S x ^ 2 = 1 - 2 * ∏ i, cc (x * v i) + ∏ i, nu (x * v i) := by
    have k := ten_dot (univ : Finset (Fin n))
    rw [powerset_univ] at k
    set u0 : Fin n → ℝ := fun i => cos (x * v i)
    set u1 : Fin n → ℝ := fun i => sin (x * v i)
    set w0 : Fin n → ℝ := fun i => exp (-((x * v i) ^ 2 / 2))
    set w1 : Fin n → ℝ := fun i => x * v i * exp (-((x * v i) ^ 2 / 2))
    have a1 : ∑ S : Finset (Fin n), ten univ u0 u1 S * ten univ u0 u1 S = 1 := by
      rw [k]; exact prod_eq_one fun i _ => by have := sin_sq_add_cos_sq (x * v i); simp only [u0, u1]; linarith
    have a2 : ∑ S : Finset (Fin n), ten univ u0 u1 S * ten univ w0 w1 S = ∏ i, cc (x * v i) := by
      rw [k]; exact prod_congr rfl fun i _ => by simp only [u0, u1, w0, w1, cc]; ring
    have a3 : ∑ S : Finset (Fin n), ten univ w0 w1 S * ten univ w0 w1 S = ∏ i, nu (x * v i) := by
      rw [k]; exact prod_congr rfl fun i _ => by simp only [w0, w1, nu]; ring
    have b : ∀ S, dT v S x ^ 2 = ten univ u0 u1 S * ten univ u0 u1 S - 2 * (ten univ u0 u1 S * ten univ w0 w1 S) + ten univ w0 w1 S * ten univ w0 w1 S := fun S => by
      simp only [dT]; ring
    simp only [b]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, a1, a2, a3]
  have e1 : ∑ i, (x * v i) ^ 6 = (∑ i, v i ^ 6) * x ^ 6 := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (x * v i) ^ 4 = (∑ i, v i ^ 4) * x ^ 4 := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2] at h; rw [e]; refine h.trans (le_of_eq ?_); ring
end
end Every.Band.Dual.Lrg
