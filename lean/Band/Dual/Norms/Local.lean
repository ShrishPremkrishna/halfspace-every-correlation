import Band.Dual.Norms.Bern
import Wide.Signed.Taylor

/-! # One coordinate: the factors, as far as the norms need them, and the factor of a mask

`F m z = e^(z²/2) (1 - (1 - cos (√m z)) / m)`, `T m z = e^(z²/2) sinc (√m z)`; `m = 1` is the ordinary cube, `m = 1/p` the sparse one. `w = z²`. -/
namespace Every.Band.Dual
open Real Bern
open Erasure.Wide (cos_taylor taylor Cp Sp cos_up4 cos_low6 sin_low7)
noncomputable section
variable {m z : ℝ}

def F (m z : ℝ) : ℝ := exp (z ^ 2 / 2) * (1 - (1 - cos (√m * z)) / m)
def T (m z : ℝ) : ℝ := exp (z ^ 2 / 2) * sinc (√m * z)

theorem F_one (z : ℝ) : F 1 z = exp (z ^ 2 / 2) * cos z := by simp [F]
theorem T_one (z : ℝ) : T 1 z = exp (z ^ 2 / 2) * sinc z := by simp [T]
theorem F_abs (m z : ℝ) : F m |z| = F m z := by
  rcases abs_choice z with h | h <;> rw [h]; simp [F]
theorem T_abs (m z : ℝ) : T m |z| = T m z := by
  rcases abs_choice z with h | h <;> rw [h]; simp [T]

/-! ## Taylor bounds of the sine quotient -/

theorem sinc_low (n : ℕ) (z : ℝ) : 0 ≤ (-1) ^ (n + 1) * (sinc z - ∑ i ∈ Finset.range (n + 1), (-1) ^ i * z ^ (2 * i) / (2 * i + 1).factorial) := by
  wlog h : 0 ≤ z generalizing z
  · have := this (-z) (by linarith)
    simpa only [sinc_neg, pow_mul, neg_sq] using this
  rcases h.eq_or_lt with rfl | h
  · rw [Finset.sum_range_succ']; simp
  have h1 := (taylor n).2 z h.le
  rw [sinc_of_ne_zero h.ne']
  have e : sin z - Sp (n + 1) z = z * (sin z / z - ∑ i ∈ Finset.range (n + 1), (-1) ^ i * z ^ (2 * i) / (2 * i + 1).factorial) := by
    rw [mul_sub, mul_div_cancel₀ _ h.ne', Sp, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, mul_left_comm] at h1
  exact nonneg_of_mul_nonneg_right h1 h
theorem sinc_lo2 (z : ℝ) : 1 - z ^ 2 / 6 ≤ sinc z := by
  have h := sinc_low 1 z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith
theorem sinc_up4 (z : ℝ) : sinc z ≤ 1 - z ^ 2 / 6 + z ^ 4 / 120 := by
  have h := sinc_low 2 z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith
theorem sinc_lo10 (z : ℝ) : 1 - z ^ 2 / 6 + (z ^ 2) ^ 2 / 120 - (z ^ 2) ^ 3 / 5040 + (z ^ 2) ^ 4 / 362880 - (z ^ 2) ^ 5 / 39916800 ≤ sinc z := by
  have h := sinc_low 5 z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith
theorem sinc_up8 (z : ℝ) : sinc z ≤ 1 - z ^ 2 / 6 + (z ^ 2) ^ 2 / 120 - (z ^ 2) ^ 3 / 5040 + (z ^ 2) ^ 4 / 362880 := by
  have h := sinc_low 4 z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

theorem exp_low4 {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ exp u := by
  have h := sum_le_exp_of_nonneg hu 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith
theorem exp_low2 {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 ≤ exp u := by
  have := exp_low4 hu; have : 0 ≤ u ^ 3 / 6 + u ^ 4 / 24 := by positivity
  linarith
theorem exp_neg3 {u : ℝ} (hu : 0 ≤ u) : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) := by
  have hb : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x + x ^ 2 / 2 - exp (-x) := fun x hx =>
    Erasure.Wide.mono_from (h := fun x => 1 - x + x ^ 2 / 2 - exp (-x)) (h' := fun x => -1 + x + exp (-x))
      (fun x => ((((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_id' x).neg.exp).congr_deriv (by norm_num))
      (by simp) (fun x _ => by linarith [add_one_le_exp (-x)]) hx
  have := Erasure.Wide.mono_from (h := fun x => exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (h' := fun x => 1 - x + x ^ 2 / 2 - exp (-x))
      (fun x => ((hasDerivAt_id' x).neg.exp.sub ((((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by norm_num; ring))
      (by simp) hb hu
  linarith

/-- `sinc z ≤ e^(-z²/6)`. -/
theorem sinc_le_exp {z : ℝ} (h : z ^ 2 ≤ 7) : sinc z ≤ exp (-(z ^ 2 / 6)) := by
  have h1 := exp_neg3 (u := z ^ 2 / 6) (by positivity)
  have h2 := sinc_up4 z
  have h3 : 0 ≤ (z ^ 2) ^ 2 * (7 - z ^ 2) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-! ## The ordinary cube, `z² ≤ 1` -/

theorem ordF (h : z ^ 2 ≤ 1) : 0 ≤ F 1 z ∧ F 1 z ≤ 1 ∧ 1 - F 1 z ≤ 0.17 * z ^ 4 := by
  have hz := sq_nonneg z
  have c1 := cos_low6 z
  have c2 := cos_up4 z
  have e1 := exp_low2 (u := z ^ 2 / 2) (by positivity)
  have e2 := exp_neg3 (u := z ^ 2 / 2) (by positivity)
  have p := exp_pos (z ^ 2 / 2)
  have q : exp (z ^ 2 / 2) * exp (-(z ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
  obtain ⟨w, hw⟩ : ∃ w, w = z ^ 2 := ⟨_, rfl⟩
  rw [show z ^ 4 = w ^ 2 by rw [hw]; ring, show z ^ 6 = w ^ 3 by rw [hw]; ring] at c1
  rw [show z ^ 4 = w ^ 2 by rw [hw]; ring] at c2 ⊢
  rw [F_one]
  rw [← hw] at h hz e1 e2 p q c1 c2 ⊢
  have c0 : 0 ≤ 1 - w / 2 + w ^ 2 / 24 - w ^ 3 / 720 := by nlinarith [pow_nonneg hz 2, mul_nonneg (pow_nonneg hz 2) (sub_nonneg.2 h)]
  refine ⟨mul_nonneg p.le (c0.trans c1), ?_, ?_⟩
  · rw [← q]; refine mul_le_mul_of_nonneg_left (c2.trans (le_trans ?_ e2)) p.le
    nlinarith [mul_nonneg (pow_nonneg hz 2) (sub_nonneg.2 h)]
  · have h1 : (1 + w / 2 + (w / 2) ^ 2 / 2) * (1 - w / 2 + w ^ 2 / 24 - w ^ 3 / 720) ≤ exp (w / 2) * cos z :=
      mul_le_mul e1 c1 c0 p.le
    nlinarith [mul_nonneg (pow_nonneg hz 2) (sub_nonneg.2 h), mul_nonneg (pow_nonneg hz 3) (sub_nonneg.2 h), mul_nonneg (pow_nonneg hz 4) (sub_nonneg.2 h), pow_nonneg hz 4]
theorem ordT (h : z ^ 2 ≤ 1) : 1 ≤ T 1 z ∧ T 1 z ≤ exp (z ^ 2 / 3) := by
  have hz := sq_nonneg z
  have s1 := sinc_lo2 z
  have e1 := add_one_le_exp (z ^ 2 / 2)
  rw [T_one]
  constructor
  · have : (z ^ 2 / 2 + 1) * (1 - z ^ 2 / 6) ≤ exp (z ^ 2 / 2) * sinc z := mul_le_mul e1 s1 (by linarith) (exp_pos _).le
    nlinarith
  · calc _ ≤ exp (z ^ 2 / 2) * exp (-(z ^ 2 / 6)) := mul_le_mul_of_nonneg_left (sinc_le_exp (by linarith)) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring

/-! ## The sparse cube, `m z² ≤ 9.8`; the polynomials are in `x = m z²` and `y = 1/m` -/

def c1 : List (List ℚ) := [[0, 1 / 24, -1 / 8], [0, -1 / 720, 1 / 48, -1 / 16], [0, 0, -1 / 1440, 1 / 192], [0, 0, 0, -1 / 5760]]
def c2 : List (List ℚ) := [[1 / 120, -1 / 12, 9 / 40], [-1 / 5040, 1 / 240, -1 / 48, 1 / 48], [1 / 362880, -1 / 10080, 1 / 960, -1 / 288, 1 / 384], [-1 / 39916800, 1 / 725760, -1 / 40320, 1 / 5760, -1 / 2304], [0, -1 / 79833600, 1 / 2903040, -1 / 241920, 1 / 46080], [0, 0, -1 / 319334400, 1 / 17418240, -1 / 1935360], [0, 0, 0, -1 / 1916006400, 1 / 139345920], [0, 0, 0, 0, -1 / 15328051200]]
def c3 : List (List ℚ) := [[1 / 24], [-1 / 1920], [-41 / 322560], [-1 / 362880]]
theorem c1_ok : ok2 0 9.81 (1 / 20) 0.2501 c1 = true := by decide +kernel
theorem c2_ok : ok2 0 9.81 (1 / 20) 0.2501 c2 = true := by decide +kernel
theorem c3_ok : ok2 0 9.81 0 1 c3 = true := by decide +kernel

theorem p1 {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 9.8) (h2 : 1 / 20 ≤ y) (h3 : y ≤ 1 / 4) :
    1 ≤ (1 - (x / 2 - x ^ 2 / 24 + x ^ 3 / 720) * y) * (1 + y * x / 2 + (y * x / 2) ^ 2 / 2) := by
  have h := mul_nonneg (pow_nonneg h0 2) (nonneg2 c1_ok (x := x) (y := y) (by simpa using h0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
  simp only [ev2, ev, c1] at h; push_cast at h; linarith
theorem p2 {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 9.8) (h2 : 1 / 20 ≤ y) (h3 : y ≤ 1 / 4) :
    1 - (1 - 3 * y) * x / 6 - 0.1 * (y * x) ^ 2 ≤ (1 + y * x / 2 + (y * x / 2) ^ 2 / 2 + (y * x / 2) ^ 3 / 6 + (y * x / 2) ^ 4 / 24) *
      (1 - x / 6 + x ^ 2 / 120 - x ^ 3 / 5040 + x ^ 4 / 362880 - x ^ 5 / 39916800) := by
  have h := mul_nonneg (pow_nonneg h0 2) (nonneg2 c2_ok (x := x) (y := y) (by simpa using h0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
  simp only [ev2, ev, c2] at h; push_cast at h; linarith
theorem p3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 9.8) :
    1 - x / 6 + x ^ 2 / 120 - x ^ 3 / 5040 + x ^ 4 / 362880 ≤ 1 - x / 8 + (x / 8) ^ 2 / 2 - (x / 8) ^ 3 / 6 := by
  have h := mul_nonneg (pow_nonneg h0 1) (nonneg2 c3_ok (x := x) (y := 0) (by simpa using h0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
  simp only [ev2, ev, c3] at h; push_cast at h; linarith

theorem sq_mul_sq (hm : 0 ≤ m) (z : ℝ) : (√m * z) ^ 2 = m * z ^ 2 := by rw [mul_pow, sq_sqrt hm]
theorem sparse_box (h4 : 4 ≤ m) (h20 : m ≤ 20) : 1 / 20 ≤ 1 / m ∧ 1 / m ≤ 1 / 4 :=
  ⟨one_div_le_one_div_of_le (by linarith) h20, one_div_le_one_div_of_le (by norm_num) h4⟩

/-- `F ≤ e^(m w²/24)`, everywhere. -/
theorem F_le (hm : 0 < m) (z : ℝ) : F m z ≤ exp (m * z ^ 4 / 24) := by
  have c := cos_up4 (√m * z)
  rw [show (√m * z) ^ 4 = ((√m * z) ^ 2) ^ 2 by ring, sq_mul_sq hm.le] at c
  have h1 : 1 - (1 - cos (√m * z)) / m ≤ exp (-(z ^ 2 / 2) + m * z ^ 4 / 24) := by
    refine le_trans ?_ (add_one_le_exp _)
    have : (m * z ^ 2 / 2 - (m * z ^ 2) ^ 2 / 24) / m ≤ (1 - cos (√m * z)) / m := div_le_div_of_nonneg_right (by linarith) hm.le
    have e : (m * z ^ 2 / 2 - (m * z ^ 2) ^ 2 / 24) / m = z ^ 2 / 2 - m * z ^ 4 / 24 := by field_simp
    linarith
  calc _ ≤ exp (z ^ 2 / 2) * exp (-(z ^ 2 / 2) + m * z ^ 4 / 24) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem spF (h4 : 4 ≤ m) (h20 : m ≤ 20) (h : m * z ^ 2 ≤ 9.8) : 1 ≤ F m z := by
  have hm : 0 < m := by linarith
  obtain ⟨b1, b2⟩ := sparse_box h4 h20
  have h0 : 0 ≤ m * z ^ 2 := by positivity
  have k := p1 h0 h b1 b2
  have c := cos_low6 (√m * z)
  rw [show (√m * z) ^ 6 = ((√m * z) ^ 2) ^ 3 by ring, show (√m * z) ^ 4 = ((√m * z) ^ 2) ^ 2 by ring, sq_mul_sq hm.le] at c
  have e := exp_low2 (u := z ^ 2 / 2) (by positivity)
  have e0 : 1 / m * (m * z ^ 2) = z ^ 2 := by field_simp
  rw [e0] at k
  refine k.trans ?_
  rw [mul_comm, F]
  have q : (1 - cos (√m * z)) * (1 / m) ≤ (m * z ^ 2 / 2 - (m * z ^ 2) ^ 2 / 24 + (m * z ^ 2) ^ 3 / 720) * (1 / m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have q0 : (1 - cos (√m * z)) * (1 / m) ≤ 2 * (1 / m) := mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos (√m * z)]) (by positivity)
  rw [div_eq_mul_one_div (1 - cos (√m * z))]
  calc _ ≤ (1 + z ^ 2 / 2 + (z ^ 2 / 2) ^ 2 / 2) * (1 - (1 - cos (√m * z)) * (1 / m)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right e (by linarith)

theorem spT (h4 : 4 ≤ m) (h20 : m ≤ 20) (h : m * z ^ 2 ≤ 9.8) :
    0 ≤ T m z ∧ T m z ≤ 1 ∧ 1 - T m z ≤ (m - 3) / 6 * z ^ 2 + 0.1 * z ^ 4 := by
  have hm : 0 < m := by linarith
  obtain ⟨b1, b2⟩ := sparse_box h4 h20
  have h0 : 0 ≤ m * z ^ 2 := by positivity
  have p := exp_pos (z ^ 2 / 2)
  have s0 : 0 ≤ sinc (√m * z) := by
    have ea : sinc |√m * z| = sinc (√m * z) := by rcases abs_choice (√m * z) with h | h <;> rw [h]; simp
    rw [← ea]
    rcases (abs_nonneg (√m * z)).eq_or_lt with h' | h'
    · rw [← h']; simp
    rw [sinc_of_ne_zero h'.ne']
    refine div_nonneg (sin_nonneg_of_nonneg_of_le_pi h'.le ((pow_le_pow_iff_left₀ h'.le pi_pos.le two_ne_zero).1 ?_)) h'.le
    rw [sq_abs, sq_mul_sq hm.le]; nlinarith [pi_gt_d2]
  have e0 : 1 / m * (m * z ^ 2) = z ^ 2 := by field_simp
  refine ⟨mul_nonneg p.le s0, ?_, ?_⟩
  · have s := sinc_up8 (√m * z)
    rw [sq_mul_sq hm.le] at s
    have k := p3 h0 h
    have e := exp_neg3 (u := m * z ^ 2 / 8) (by positivity)
    have e2 : exp (-(m * z ^ 2 / 8)) ≤ exp (-(z ^ 2 / 2)) := exp_le_exp.2 (by nlinarith [sq_nonneg z])
    calc _ ≤ exp (z ^ 2 / 2) * exp (-(z ^ 2 / 2)) := mul_le_mul_of_nonneg_left (by linarith) p.le
      _ = 1 := by rw [← exp_add]; simp
  · have s := sinc_lo10 (√m * z)
    rw [sq_mul_sq hm.le] at s
    have k := p2 h0 h b1 b2
    have e := exp_low4 (u := z ^ 2 / 2) (by positivity)
    rw [e0] at k
    have e3 : (1 - 3 * (1 / m)) * (m * z ^ 2) / 6 = (m - 3) / 6 * z ^ 2 := by field_simp
    rw [e3] at k
    have a1 := mul_le_mul_of_nonneg_left s (show 0 ≤ 1 + z ^ 2 / 2 + (z ^ 2 / 2) ^ 2 / 2 + (z ^ 2 / 2) ^ 3 / 6 + (z ^ 2 / 2) ^ 4 / 24 by positivity)
    have a2 := mul_le_mul_of_nonneg_right e s0
    rw [T]; linarith

/-- The factor of a mask through `m z² ≤ 9.8`. -/
theorem mask_le (hm : 0 < m) (h : m * z ^ 2 ≤ 9.8) : exp (z ^ 2 / 2) * (1 - cos (√m * z)) ≤ m * z ^ 2 / 2 * exp ((1 / 2 - m / 12) * z ^ 2) := by
  have e : 1 - cos (√m * z) = m * z ^ 2 / 2 * sinc (√m * z / 2) ^ 2 := by
    rcases eq_or_ne (√m * z) 0 with h' | h'
    · have : m * z ^ 2 = 0 := by rw [← sq_mul_sq hm.le, h']; ring
      rw [this, h']; simp
    · rw [← sq_mul_sq hm.le]
      generalize √m * z = u at h' ⊢
      rw [sinc_of_ne_zero (div_ne_zero h' two_ne_zero), div_pow, sin_sq_eq_half_sub, show 2 * (u / 2) = u by ring]
      field_simp
  have a : |sinc (√m * z / 2)| ≤ exp (-(m * z ^ 2 / 24)) := by
    have k : (√m * z / 2) ^ 2 ≤ 7 := by rw [div_pow, sq_mul_sq hm.le]; linarith
    have k1 := sinc_le_exp k
    have k2 := sinc_lo2 (√m * z / 2)
    rw [show (√m * z / 2) ^ 2 / 6 = m * z ^ 2 / 24 by rw [div_pow, sq_mul_sq hm.le]; ring] at k1 k2
    exact abs_le.2 ⟨by linarith [exp_pos (-(m * z ^ 2 / 24))], k1⟩
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, ← exp_natCast_mul] at b
  rw [e, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left b (exp_pos _).le).trans (le_of_eq ?_)) (by positivity)
  rw [← exp_add]; congr 1; push_cast; ring

end
end Every.Band.Dual
