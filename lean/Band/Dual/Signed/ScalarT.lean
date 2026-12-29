import Band.Dual.Signed.TailS
import Band.Dual.Signed.Scalar

/-! # `ScalarT` from the factors -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure Every.Erasure.Wide OP MeasureTheory Every.Analytic
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C t m r : ℝ}

theorem exp_two {x : ℝ} (hx : 0 ≤ x) : exp x ≤ 1 + x + x ^ 2 / 2 * exp x := by
  have hd (y : ℝ) : HasDerivAt (fun y => 1 + y + y ^ 2 / 2 * exp y - exp y) (1 + (y * exp y + y ^ 2 / 2 * exp y) - exp y) y := by
    have h := (((hasDerivAt_id' y).const_add 1).add (((hasDerivAt_pow 2 y).div_const 2).mul (hasDerivAt_exp y))).sub (hasDerivAt_exp y)
    refine h.congr_deriv ?_
    push_cast; ring
  have hm : MonotoneOn (fun y => 1 + y + y ^ 2 / 2 * exp y - exp y) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [interior_Ici] at hy
      have hy : 0 < y := hy
      rw [(hd y).deriv]
      have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
      rw [← exp_add, neg_add_cancel, exp_zero] at h1
      have h2 : 0 ≤ y ^ 2 / 2 * exp y := by positivity
      linarith
  have := hm Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  norm_num at this; linarith

/-- The far cells, as a function of `t`. -/
def farS (v : Fin n → ℝ) (m t : ℝ) : ℝ := ∑ i, v i ^ 2 * (farb (π * √m / 4 * |v i|) (2 / π * t) / t ^ 2)

/-- The majorant, `c² = m B`. -/
def mS (v : Fin n → ℝ) (m C c t : ℝ) : ℝ :=
  max (m ^ 2 / 720) 0.0375 * √C * B4 v * (t ^ 2 * exp (-t ^ 2 / 2)) + m ^ 2 * B4 v ^ 2 / 1152 * (t ^ 4 * exp (-(0.7 * t ^ 2 / 2))) +
    B4 v * (6 * cut 0.5 (1.89 / c) t + cut 0.125 (1.89 / c) t + cut 0.2 (3 / c) t) + m * B4 v / 9 * farS v m t

theorem farS_nonneg (v : Fin n → ℝ) (m t : ℝ) : 0 ≤ farS v m t :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (div_nonneg (farb_nonneg _ _) (sq_nonneg _))

theorem K4_ge : 0.164 ≤ (2 / π) ^ 4 := by
  have : 0.6366 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; nlinarith [pi_lt_d4]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) this 4)

/-- The two forms of the statement. -/
theorem mS_eq (v : Fin n → ℝ) (m C c t : ℝ) : t ^ 4 * mS v m C c t = max (m ^ 2 / 720) 0.0375 * √C * B4 v * (t ^ 6 * exp (-t ^ 2 / 2)) + m ^ 2 * B4 v ^ 2 / 1152 * (t ^ 8 * exp (-(0.7 * t ^ 2 / 2))) +
      t ^ 4 * (B4 v * (6 * cut 0.5 (1.89 / c) t + cut 0.125 (1.89 / c) t + cut 0.2 (3 / c) t) + m * B4 v / 9 * farS v m t) := by rw [mS]; ring
theorem rstS_eq (v : Fin n → ℝ) (m t : ℝ) : rst (Scalar.Pi v (1 / m)) (-((m - 3) / 24 * B4 v)) t =
    exp (-t ^ 2 / 2) * (1 + (m - 3) / 24 * B4 v * t ^ 4) - Scalar.Pi v (1 / m) t := by
  rw [rst, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]; ring

theorem far_big (h20 : m ≤ 20) (h4 : 4 ≤ m) {c : ℝ} (hc : 0 < c) (hB : c ^ 2 = m * B4 v) (c1 : c ^ 2 ≤ 0.033) (ht : 0 < t) (h : 1.89 / c < t) : 19 ≤ B4 v * t ^ 4 := by
  rw [div_lt_iff₀ hc] at h
  have B0 := B4_nonneg v
  have m0 : 0 < m := by linarith
  have t4 : 0 < t ^ 4 := by positivity
  have Bt : m * B4 v * t ^ 2 = (c * t) ^ 2 := by rw [← hB]; ring
  have a : 3.57 ≤ m * B4 v * t ^ 2 := by rw [Bt]; nlinarith
  have a2 : 12.74 ≤ m * (m * B4 v) * (B4 v * t ^ 4) := by
    have := mul_self_le_mul_self (by norm_num) a
    norm_num at this ⊢; linarith
  have a3 : m * (m * B4 v) ≤ 0.66 := by rw [← hB]; nlinarith
  have a4 := mul_le_mul_of_nonneg_right a3 (mul_nonneg B0 t4.le)
  linarith

theorem far_pay (v : Fin n → ℝ) (ht : 0 < t) (a L : ℝ) (hL : L < t) : exp (-(a * t ^ 2)) * (0.164 * (B4 v * t ^ 4)) ≤ t ^ 4 * (B4 v * cut a L t) := by
  have B0 := B4_nonneg v
  have t4 : 0 < t ^ 4 := by positivity
  rw [cut, Set.indicator_of_mem (show t ∈ Set.Ioi L from hL)]
  have := mul_le_mul_of_nonneg_right K4_ge (mul_nonneg (exp_pos (-(a * t ^ 2))).le (mul_nonneg B0 t4.le))
  linear_combination this

theorem far_Pi (hF : Fac10) (hv : ∑ i, v i ^ 2 = 1) (h4 : 4 ≤ m) (h20 : m ≤ 20) {c : ℝ} (hc : 0 < c) (hB : c ^ 2 = m * B4 v)
    (b19 : 19 ≤ B4 v * t ^ 4) (ht : 0 < t) (h : 1.89 / c < t) :
    Scalar.Pi v (1 / m) t ≤ t ^ 4 * (B4 v * cut 0.125 (1.89 / c) t) + t ^ 4 * (B4 v * cut 0.2 (3 / c) t) + t ^ 4 * (m * B4 v / 9 * farS v m t) := by
  have B0 := B4_nonneg v
  have m0 : 0 < m := by linarith
  have t4 : 0 < t ^ 4 := by positivity
  have Bt : m * B4 v * t ^ 2 = (c * t) ^ 2 := by rw [← hB]; ring
  have F0 := farS_nonneg v m t
  have k2 := cut_nonneg 0.125 (1.89 / c) t
  have k3 := cut_nonneg 0.2 (3 / c) t
  have pay := far_pay v ht
  have big (a : ℝ) : exp (-(a * t ^ 2)) ≤ exp (-(a * t ^ 2)) * (0.164 * (B4 v * t ^ 4)) := le_mul_of_one_le_right (exp_pos _).le (by linarith)
  obtain ⟨L, p1, L0, L1, -, -⟩ := Pi_near hF hv h4 h20 t
  have z1 : 0 ≤ t ^ 4 * (B4 v * cut 0.125 (1.89 / c) t) := by positivity
  have z2 : 0 ≤ t ^ 4 * (B4 v * cut 0.2 (3 / c) t) := by positivity
  have z3 : 0 ≤ t ^ 4 * (m * B4 v / 9 * farS v m t) := by positivity
  rcases le_or_gt t (3 / c) with g | g
  · rw [le_div_iff₀ hc] at g
    have L4 : L ≤ 0.375 * t ^ 2 := by
      have a : m * B4 v * t ^ 2 ≤ 9 := by rw [Bt]; nlinarith [mul_pos ht hc]
      nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg t)]
    have e1 : Scalar.Pi v (1 / m) t ≤ exp (-(0.125 * t ^ 2)) := by rw [p1, ← exp_add]; exact exp_le_exp.2 (by linarith)
    linarith [big 0.125, pay 0.125 _ h]
  · have q := Pi_far hv h4 t
    have q1 : ∑ i, v i ^ 2 * bump (π * √m / 4 * |v i|) (2 * t / π) ≤ exp (-(2 * t / π) ^ 2 / 2) + ∑ i, v i ^ 2 * farb (π * √m / 4 * |v i|) (2 * t / π) := by
      calc _ ≤ ∑ i, v i ^ 2 * (exp (-(2 * t / π) ^ 2 / 2) + farb (π * √m / 4 * |v i|) (2 * t / π)) := sum_le_sum fun i _ => by
            rcases eq_or_ne (v i) 0 with h | h
            · simp [h]
            · exact mul_le_mul_of_nonneg_left (bump_split (by have := abs_pos.2 h; have := sqrt_pos.2 m0; positivity) (by positivity)) (sq_nonneg _)
        _ = _ := by simp only [mul_add]; rw [sum_add_distrib, ← sum_mul, hv, one_mul]
    have q2 : exp (-(2 * t / π) ^ 2 / 2) ≤ exp (-(0.2 * t ^ 2)) := by
      refine exp_le_exp.2 ?_
      have : 0.2 * t ^ 2 ≤ (2 * t / π) ^ 2 / 2 := by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        have : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d4, pi_pos]
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
      linarith
    have q3 : ∑ i, v i ^ 2 * farb (π * √m / 4 * |v i|) (2 * t / π) ≤ t ^ 4 * (m * B4 v / 9 * farS v m t) := by
      have e : t ^ 4 * (m * B4 v / 9 * farS v m t) = m * B4 v * t ^ 2 / 9 * ∑ i, v i ^ 2 * farb (π * √m / 4 * |v i|) (2 * t / π) := by
        rw [farS, mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [show 2 / π * t = 2 * t / π by ring]; field_simp
      rw [e]
      refine le_mul_of_one_le_left (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (farb_nonneg _ _)) ?_
      rw [div_lt_iff₀ hc] at g
      rw [Bt]; nlinarith
    linarith [big 0.2, pay 0.2 _ g]

theorem rstS_le (hF : Fac10) (hv : ∑ i, v i ^ 2 = 1) (hC : B4 v ≤ C) (h4 : 4 ≤ m) (h20 : m ≤ 20) {c : ℝ} (hc : 0 < c) (hB : c ^ 2 = m * B4 v)
    (c1 : c ^ 2 ≤ 0.033) (ht : 0 < t) : |rst (Scalar.Pi v (1 / m)) (-((m - 3) / 24 * B4 v)) t| ≤ t ^ 4 * mS v m C c t := by
  have B0 := B4_nonneg v
  have m0 : 0 < m := by linarith
  have N0 := exp_pos (-t ^ 2 / 2)
  have t4 : 0 < t ^ 4 := by positivity
  have Bt : m * B4 v * t ^ 2 = (c * t) ^ 2 := by rw [← hB]; ring
  have F0 := farS_nonneg v m t
  have k1 := cut_nonneg 0.5 (1.89 / c) t
  have k2 := cut_nonneg 0.125 (1.89 / c) t
  have k3 := cut_nonneg 0.2 (3 / c) t
  have D0 := D6_nonneg v
  have D1 := D6_le hC
  have T1 : 0 ≤ t ^ 4 * (B4 v * (6 * cut 0.5 (1.89 / c) t + cut 0.125 (1.89 / c) t + cut 0.2 (3 / c) t) + m * B4 v / 9 * farS v m t) := by positivity
  have T2 : 0 ≤ max (m ^ 2 / 720) 0.0375 * √C * B4 v * (t ^ 6 * exp (-t ^ 2 / 2)) := by positivity
  have T3 : 0 ≤ m ^ 2 * B4 v ^ 2 / 1152 * (t ^ 8 * exp (-(0.7 * t ^ 2 / 2))) := by positivity
  obtain ⟨L, p1, L0, L1, L2, L3⟩ := Pi_near hF hv h4 h20 t
  have S0 : 0 ≤ (m - 3) / 24 * B4 v * t ^ 4 := mul_nonneg (mul_nonneg (by linarith) B0) t4.le
  rw [mS_eq, rstS_eq]
  rcases le_or_gt t (1.89 / c) with h | h
  · rw [le_div_iff₀ hc] at h
    have L4 : L ≤ 0.15 * t ^ 2 := by
      have a : m * B4 v * t ^ 2 ≤ 3.6 := by rw [Bt]; nlinarith [mul_pos ht hc]
      nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg t)]
    have e1 : exp (-t ^ 2 / 2) * exp L ≤ exp (-(0.7 * t ^ 2 / 2)) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have a1 : exp (-t ^ 2 / 2) * (m ^ 2 / 720 * D6 v * t ^ 6) ≤ max (m ^ 2 / 720) 0.0375 * √C * B4 v * (t ^ 6 * exp (-t ^ 2 / 2)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left (m ^ 2 / 720) (0.0375 : ℝ)) D1 D0 (by positivity)) (show 0 ≤ t ^ 6 * exp (-t ^ 2 / 2) by positivity)
      linarith
    have a2 : exp (-t ^ 2 / 2) * (0.0375 * D6 v * t ^ 6) ≤ max (m ^ 2 / 720) 0.0375 * √C * B4 v * (t ^ 6 * exp (-t ^ 2 / 2)) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right (m ^ 2 / 720) (0.0375 : ℝ)) D1 D0 (by positivity)) (show 0 ≤ t ^ 6 * exp (-t ^ 2 / 2) by positivity)
      linarith
    have a3 : L ^ 2 / 2 * (exp (-t ^ 2 / 2) * exp L) ≤ m ^ 2 * B4 v ^ 2 / 1152 * (t ^ 8 * exp (-(0.7 * t ^ 2 / 2))) := by
      have := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ L0 L1 2) zero_le_two) e1 (by positivity) (by positivity)
      refine this.trans (le_of_eq ?_); ring
    have x := mul_le_mul_of_nonneg_left (exp_two L0) N0.le
    have b1 := mul_le_mul_of_nonneg_left L2 N0.le
    have b2 := mul_le_mul_of_nonneg_left L3 N0.le
    rw [p1, abs_le]
    constructor <;> linarith
  · have b19 := far_big h20 h4 hc hB c1 ht h
    have pay := far_pay v ht
    have g1 := pay 0.5 _ h
    rw [show -(0.5 * t ^ 2) = -t ^ 2 / 2 by ring] at g1
    have g2 : exp (-t ^ 2 / 2) * (1 + (m - 3) / 24 * B4 v * t ^ 4) ≤ 6 * (t ^ 4 * (B4 v * cut 0.5 (1.89 / c) t)) := by
      have : 1 + (m - 3) / 24 * B4 v * t ^ 4 ≤ 6 * (0.164 * (B4 v * t ^ 4)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h20) (mul_nonneg B0 t4.le)]
      have := mul_le_mul_of_nonneg_left this N0.le
      linarith
    have g3 : 0 ≤ exp (-t ^ 2 / 2) * (1 + (m - 3) / 24 * B4 v * t ^ 4) := by positivity
    have P0 : 0 ≤ Scalar.Pi v (1 / m) t := by rw [p1]; positivity
    have P1 := far_Pi hF hv h4 h20 hc hB b19 ht h
    rw [abs_le]
    constructor <;> linarith

theorem farS_int (m0 : 0 < m) (hC : B4 v ≤ C) (hs : m * √C ≤ 0.7) :
    IntegrableOn (farS v m) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, farS v m t ≤ 0.201 * m * B4 v := by
  have hp := pi_pos
  have f (i : Fin n) : IntegrableOn (fun t => v i ^ 2 * (farb (π * √m / 4 * |v i|) (2 / π * t) / t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, v i ^ 2 * (farb (π * √m / 4 * |v i|) (2 / π * t) / t ^ 2) ≤ 0.201 * m * v i ^ 4 := by
    rcases eq_or_ne (v i) 0 with h | h
    · simp [h]
    have hw : 0 < π * √m / 4 * |v i| := by have := abs_pos.2 h; have := sqrt_pos.2 m0; positivity
    obtain ⟨a, b⟩ := farb_int' hw
    have b0 : 0 < 2 / π := by positivity
    have e (t : ℝ) : v i ^ 2 * (farb (π * √m / 4 * |v i|) (2 / π * t) / t ^ 2) =
        v i ^ 2 * (2 / π) ^ 2 * (farb (π * √m / 4 * |v i|) (2 / π * t) / (2 / π * t) ^ 2) := by
      rcases eq_or_ne t 0 with h | h
      · simp [h]
      · field_simp
    simp only [e]
    have a' : IntegrableOn (fun t => farb (π * √m / 4 * |v i|) (2 / π * t) / (2 / π * t) ^ 2) (Set.Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun t => farb (π * √m / 4 * |v i|) t / t ^ 2) 0 b0).2 (by rwa [mul_zero])
      exact this
    refine ⟨a'.const_mul _, ?_⟩
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => farb (π * √m / 4 * |v i|) t / t ^ 2) 0 b0, mul_zero, smul_eq_mul]
    have w2 : (π * √m / 4 * |v i|) ^ 2 = π ^ 2 * m * v i ^ 2 / 16 := by rw [mul_pow, div_pow, mul_pow, sq_sqrt m0.le, sq_abs]; ring
    rw [w2] at b
    have hvs : v i ^ 2 ≤ √C := by
      refine le_sqrt_of_sq_le (le_trans ?_ hC)
      rw [← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
    have b1 : 1 + 5 * (π ^ 2 * m * v i ^ 2 / 16) / π ^ 2 ≤ 1.219 := by
      have e : 5 * (π ^ 2 * m * v i ^ 2 / 16) / π ^ 2 = 5 / 16 * (m * v i ^ 2) := by field_simp
      rw [e]; have := mul_le_mul_of_nonneg_left hvs m0.le; linarith
    have hr : √(π / 2) ≤ 1.2534 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
    have b2 : √(π / 2) * (π ^ 2 * m * v i ^ 2 / 16) / 3 * (1 + 5 * (π ^ 2 * m * v i ^ 2 / 16) / π ^ 2) ≤ 1.2534 * (π ^ 2 * m * v i ^ 2 / 16) / 3 * 1.219 :=
      mul_le_mul (by gcongr) b1 (by positivity) (by positivity)
    have b3 := mul_le_mul_of_nonneg_left (b.trans b2) (show 0 ≤ v i ^ 2 * (2 / π) ^ 2 * (2 / π)⁻¹ by positivity)
    have e2 : v i ^ 2 * (2 / π) ^ 2 * (2 / π)⁻¹ * (1.2534 * (π ^ 2 * m * v i ^ 2 / 16) / 3 * 1.219) = 1.2534 * 1.219 * 2 / 48 * π * (m * v i ^ 4) := by
      field_simp; norm_num
    rw [e2] at b3
    have b4 : 0 ≤ m * v i ^ 4 := by positivity
    rw [mul_assoc] at b3
    refine b3.trans ?_
    nlinarith [pi_lt_d4]
  refine ⟨integrable_finsetSum _ fun i _ => (f i).1, ?_⟩
  unfold farS
  rw [integral_finsetSum _ fun i _ => (f i).1, B4, mul_sum]
  exact sum_le_sum fun i _ => (f i).2

theorem mom_four' : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-(0.7 * t ^ 2 / 2)) = 3 / (0.7 ^ 2 * √0.7) * √(π / 2) := by
  have h7 : (0 : ℝ) < 0.7 := by norm_num
  have a := Every.Need.hm_step h7 0
  have b := Every.Need.hm_step h7 2
  rw [Every.Need.hm_zero h7] at a
  have : √(0.7 : ℝ) ≠ 0 := (sqrt_pos.2 h7).ne'
  change Every.Need.hm 0.7 4 = _
  have a' : Every.Need.hm 0.7 2 = √(π / 2) / √0.7 / 0.7 := by rw [eq_div_iff h7.ne']; norm_num at a ⊢; linarith
  rw [show 2 + 2 = 4 by rfl, a'] at b
  have b' : Every.Need.hm 0.7 4 = 3 * (√(π / 2) / √0.7 / 0.7) / 0.7 := by rw [eq_div_iff h7.ne']; norm_num at b ⊢; linarith
  rw [b']; field_simp

theorem mS_int (hC : B4 v ≤ C) (h4 : 4 ≤ m) (hs : m * √C ≤ 0.7) {c : ℝ} (hc : 0 < c) (c1 : c ^ 2 ≤ 0.033) :
    IntegrableOn (mS v m C c) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, mS v m C c t ≤
      ((max (m ^ 2 / 720) 0.0375 * √C + m ^ 2 * C / 1152 * 3 / (0.7 ^ 2 * √0.7)) / k0 + 0.03 * m ^ 2 * C + 0.0001) * B4 v := by
  have m0 : 0 < m := by linarith
  have B0 := B4_nonneg v
  have cs : c ≤ 0.1817 := by nlinarith
  have L1 : 10.4 ≤ 1.89 / c := by rw [le_div_iff₀ hc]; linarith
  have L2 : 16.5 ≤ 3 / c := by rw [le_div_iff₀ hc]; linarith
  obtain ⟨i1, j1⟩ := cut_int (c := 0.5) (e := 0.00001) (by norm_num) (by linarith : 0 < 1.89 / c) (by nlinarith) (by linarith)
  obtain ⟨i2, j2⟩ := cut_int (c := 0.125) (e := 0.00001) (by norm_num) (by linarith : 0 < 1.89 / c) (by nlinarith) (by linarith)
  obtain ⟨i3, j3⟩ := cut_int (c := 0.2) (e := 0.00001) (by norm_num) (by linarith : 0 < 3 / c) (by nlinarith) (by linarith)
  obtain ⟨i4, j4⟩ := farS_int m0 hC hs
  have m2 := (Scalar.mom_int 2).const_mul (max (m ^ 2 / 720) 0.0375 * √C * B4 v)
  have m4 := (Every.Need.pow_int (c := 0.7) (by norm_num) 4).const_mul (m ^ 2 * B4 v ^ 2 / 1152)
  have ic := (((i1.const_mul 6).add i2).add i3).const_mul (B4 v)
  refine ⟨((m2.add m4).add ic).add (i4.const_mul (m * B4 v / 9)), ?_⟩
  have e : ∫ t in Set.Ioi 0, mS v m C c t = max (m ^ 2 / 720) 0.0375 * √C * B4 v * √(π / 2) + m ^ 2 * B4 v ^ 2 / 1152 * (3 / (0.7 ^ 2 * √0.7) * √(π / 2)) +
      B4 v * (6 * (∫ t in Set.Ioi 0, cut 0.5 (1.89 / c) t) + (∫ t in Set.Ioi 0, cut 0.125 (1.89 / c) t) + ∫ t in Set.Ioi 0, cut 0.2 (3 / c) t) +
      m * B4 v / 9 * ∫ t in Set.Ioi 0, farS v m t := by
    refine (integral_add ((m2.add m4).add ic) (i4.const_mul (m * B4 v / 9))).trans (congrArg₂ (· + ·) ?_ (integral_const_mul _ _))
    refine (integral_add (m2.add m4) ic).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (integral_add m2 m4).trans ?_
      rw [integral_const_mul, integral_const_mul, mom_four', mom_two]
    · refine (integral_const_mul _ _).trans (congrArg (B4 v * ·) ?_)
      refine (integral_add ((i1.const_mul 6).add i2) i3).trans (congrArg₂ (· + ·) ((integral_add (i1.const_mul 6) i2).trans (congrArg₂ (· + ·) (integral_const_mul _ _) rfl)) rfl)
  have hk : √(π / 2) = 1 / k0 := by rw [eq_div_iff k0_pos.ne', mul_comm]; exact k0_half
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left j1 (show (0 : ℝ) ≤ 6 by norm_num)) j2) j3) B0
  have h2 := mul_le_mul_of_nonneg_left j4 (show 0 ≤ m * B4 v / 9 by positivity)
  have h3 : B4 v ^ 2 ≤ C * B4 v := by rw [sq]; exact mul_le_mul_of_nonneg_right hC B0
  have r0 := sqrt_nonneg (π / 2)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ m ^ 2 / 1152 * (3 / (0.7 ^ 2 * √0.7) * √(π / 2)) by positivity)
  have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ m ^ 2 by positivity)
  have e2 : ((max (m ^ 2 / 720) 0.0375 * √C + m ^ 2 * C / 1152 * 3 / (0.7 ^ 2 * √0.7)) / k0 + 0.03 * m ^ 2 * C + 0.0001) * B4 v =
      max (m ^ 2 / 720) 0.0375 * √C * B4 v * √(π / 2) + C * B4 v * (m ^ 2 / 1152 * (3 / (0.7 ^ 2 * √0.7) * √(π / 2))) + 0.03 * (C * B4 v * m ^ 2) + 0.0001 * B4 v := by
    rw [hk]; ring
  rw [e, e2]
  have h6 : 0 ≤ C * B4 v * m ^ 2 := le_trans (by positivity) h5
  linarith

theorem _root_.Every.Band.Dual.Dom.mm_ge (h : Dom r C) : 4 ≤ mm r := by rw [mm, le_div_iff₀ h.pp_pos]; linarith [h.pp_lt]
theorem _root_.Every.Band.Dual.Dom.mm_le (h : Dom r C) : mm r ≤ 20 := by
  rw [mm, div_le_iff₀ h.pp_pos]; have := h.hi; unfold pp; linarith

theorem scalarT (hF : Factors) : ScalarT := by
  intro n v r C h hS
  have hB : 0 < B4 v := by
    obtain ⟨i, _, hne⟩ := exists_ne_zero_of_sum_ne_zero (hS.1.trans_ne one_ne_zero)
    have h0 : v i ≠ 0 := fun h => hne (by rw [h]; ring)
    exact (by positivity : 0 < v i ^ 4).trans_le (single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i))
  have m4 := h.mm_ge
  have c0 : 0 < √(mm r * B4 v) := sqrt_pos.2 (by positivity)
  have c2 : √(mm r * B4 v) ^ 2 = mm r * B4 v := sq_sqrt (by positivity)
  have c3 : √(mm r * B4 v) ^ 2 ≤ 0.033 := by rw [c2]; exact (mul_le_mul_of_nonneg_left hS.2 (by linarith)).trans h.mC
  have hs : mm r * √C ≤ 0.7 := by have := h.far; unfold Yo at this; norm_num at this ⊢; linarith
  obtain ⟨hM, hJ⟩ := mS_int hS.2 m4 hs c0 c3
  have ep : 1 / mm r = pp r := by rw [mm, one_div_one_div]
  have hb := fun t ht => rstS_le (t := t) hF.2 hS.1 hS.2 m4 h.mm_le c0 c2 c3 ht
  rw [ep] at hb
  have hd : dd r ≤ 1 / 2 := by
    refine (sq_le_sq₀ h.dd_pos.le (by norm_num)).1 ?_
    rw [h.dd_sq]; linarith [h.pp_lt]
  have k := RA_two (c := 2 * be r) h.dd_pos hd (by norm_num) (by rw [mul_assoc, be_uz, h.uz_dd]; ring) (fun z a b => (xs_RA a b (pp r) v).1) hM hJ hb
  rw [← (xs_RA h.dd_pos h.dd_lt (pp r) v).2, ← (xs_RA (by norm_num) (by norm_num) (pp r) v).2, h.gapT, h.uz_dd] at k
  rw [gT, Ko]
  refine k.trans (le_of_eq ?_)
  ring

theorem scalar (hF : Factors) : Scalar := ⟨scalarA, scalarD, scalarT hF⟩

end
end Every.Band.Dual.Sig
