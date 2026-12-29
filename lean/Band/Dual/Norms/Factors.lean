import Band.Dual.Norms.Local
import Band.Dual.Interfaces

/-! # `Factors`: the factors of one coordinate -/
namespace Every.Band.Dual
open Real Bern
open Erasure.Wide (cos_taylor cos_up4 cos_low6 mono_from)
noncomputable section
variable {m w z x y : ℝ}

theorem sqrt_mul_sq (hm : 0 ≤ m) (z : ℝ) : √(m * z ^ 2) = √m * |z| := by rw [sqrt_mul hm, sqrt_sq_eq_abs]
theorem Fl_sq (hm : 0 ≤ m) (z : ℝ) : Fl m (z ^ 2) = F m z := by rw [Fl, sqrt_mul_sq hm, ← F_abs, F, sq_abs]
theorem Tl_sq (hm : 0 ≤ m) (z : ℝ) : Tl m (z ^ 2) = T m z := by rw [Tl, sqrt_mul_sq hm, ← T_abs, T, sq_abs]
theorem Fl_eq (hm : 0 ≤ m) (hw : 0 ≤ w) : Fl m w = F m √w := by rw [← Fl_sq hm, sq_sqrt hw]
theorem Tl_eq (hm : 0 ≤ m) (hw : 0 ≤ w) : Tl m w = T m √w := by rw [← Tl_sq hm, sq_sqrt hw]

theorem exp_low3 {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ exp u := by
  have := exp_low4 hu; have : 0 ≤ u ^ 4 / 24 := by positivity
  linarith
theorem sinc_lo6 (z : ℝ) : 1 - z ^ 2 / 6 + z ^ 4 / 120 - z ^ 6 / 5040 ≤ sinc z := by
  have h := sinc_low 3 z
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

theorem fac9 : Fac9 := by
  intro w h0 h1
  obtain ⟨z, rfl⟩ : ∃ z, w = z ^ 2 := ⟨√w, (sq_sqrt h0).symm⟩
  rw [Fl_sq zero_le_one, Tl_sq zero_le_one]
  obtain ⟨a1, a2, a3⟩ := ordF h1
  obtain ⟨b1, b2⟩ := ordT h1
  have c1 := cos_low6 z
  have c2 := cos_up4 z
  have s1 := sinc_lo6 z
  have s2 := sinc_up4 z
  have e1 := exp_low3 (u := z ^ 2 / 2) (by positivity)
  have p := exp_pos (z ^ 2 / 2)
  refine ⟨a1, a2, ?_, by linarith [show (z ^ 2) ^ 2 = z ^ 4 by ring], b1, b2, ?_, ?_⟩
  all_goals
    rw [F_one]; try rw [T_one]
    rw [show z ^ 6 = (z ^ 2) ^ 3 by ring, show z ^ 4 = (z ^ 2) ^ 2 by ring] at c1 s1
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring] at c2 s2
    generalize z ^ 2 = w at *
  · have c0 : 0 ≤ 1 - w / 2 + w ^ 2 / 24 - w ^ 3 / 720 := by nlinarith [pow_nonneg h0 2, mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1)]
    have h2 := mul_le_mul e1 c1 c0 p.le
    have k3 := mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)
    have k4 := mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 h1)
    have k5 := mul_nonneg (pow_nonneg h0 5) (sub_nonneg.2 h1)
    have k6 := pow_nonneg h0 6
    have k7 := pow_nonneg h0 3
    nlinarith
  · have h2 : (1 + w / 2) * (w / 3 - w ^ 2 / 30 - w ^ 3 / 5040) ≤ exp (w / 2) * (sinc z - cos z) := by
      refine mul_le_mul (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]) (by linarith) ?_ p.le
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1)]
    nlinarith [mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1), pow_nonneg h0 2]
  · rw [← mul_sub, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    nlinarith [mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1)]

/-! ## The sparse factors: `x = m w`, `y = 1/m`; `Dd` is `F` without the exponential -/

def Dd (y u : ℝ) : ℝ := 1 - y * (1 - cos u)
theorem Dd_le (hy : 0 ≤ y) (u : ℝ) : Dd y u ≤ 1 := by
  have := mul_nonneg hy (sub_nonneg.2 (cos_le_one u)); rw [Dd]; linarith
theorem Dd_ge (hy : 0 ≤ y) (h : y ≤ 1 / 4) (u : ℝ) : 1 / 2 ≤ Dd y u ∧ (3 + cos u) / 4 ≤ Dd y u := by
  have h1 := neg_one_le_cos u
  have h2 := cos_le_one u
  rw [Dd]; constructor <;> nlinarith
theorem sinc_le_Dd (hy : 0 ≤ y) (h : y ≤ 1 / 4) {u : ℝ} (hu : 0 ≤ u) : sinc u ≤ Dd y u := by
  refine le_trans ?_ (Dd_ge hy h u).2
  rcases le_total u 2 with h2 | h2
  · have a := sinc_up4 u
    have b := cos_low6 u
    have h4 : u ^ 2 ≤ 4 := by nlinarith
    have k0 := sq_nonneg u
    rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, show u ^ 4 = (u ^ 2) ^ 2 by ring] at b
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring] at a
    generalize u ^ 2 = s at *
    nlinarith [mul_nonneg (pow_nonneg k0 2) (sub_nonneg.2 h4)]
  · have h0 : 0 < u := by linarith
    have a : sinc u ≤ 1 / 2 := by
      rw [sinc_of_ne_zero h0.ne', div_le_iff₀ h0]; linarith [sin_le_one u]
    linarith [neg_one_le_cos u]

def e1 : List (List ℚ) := [[1 / 120, -1 / 8, 19 / 40], [-1 / 5040, 1 / 120, -1 / 48, -9 / 80], [1 / 362880, -31 / 120960, 1 / 1440, 3 / 320], [-1 / 39916800, 1 / 241920, -1 / 80640, -1 / 3200], [0, -1 / 21772800, 1 / 7257600, 1 / 179200], [0, 0, 0, -1 / 16128000]]
def g1 : List (List ℚ) := [[-1 / 120, 11 / 40, -71 / 50], [1 / 5040, -1 / 120, -13 / 240, 117 / 200], [-1 / 362880, 31 / 120960, 1 / 180, -39 / 800], [0, -1 / 226800, -79 / 403200, 13 / 8000], [0, 0, 1 / 268800, -13 / 448000], [0, 0, -1 / 24192000, 13 / 40320000]]
def g2 : List (List ℚ) := [[-1 / 120, 1 / 8, -11 / 50], [1 / 5040, -1 / 120, 1 / 48, -3 / 200], [-1 / 362880, 31 / 120960, -1 / 1440, 1 / 800], [0, -1 / 226800, 1 / 80640, -1 / 24000], [0, 0, 0, 1 / 1344000], [0, 0, 0, -1 / 120960000]]
theorem e1_ok : ok2 0 12.1 (1 / 20) (1 / 8) e1 = true ∧ ok2 0 12.1 0.12499 (1 / 6) e1 = true ∧ ok2 0 12.1 0.1666 0.2501 e1 = true := by decide +kernel
theorem g1_ok : ok2 0 9.81 (1 / 20) 0.1251 g1 = true := by decide +kernel
theorem g2_ok : ok2 0 9.81 0.12499 0.2501 g2 = true := by decide +kernel

theorem pe {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 12) (h2 : 1 / 20 ≤ y) (h3 : y ≤ 1 / 4) : 0 ≤ ev2 x y e1 := by
  rcases lt_or_ge y (1 / 8) with h | h
  · exact nonneg2 e1_ok.1 (by simpa using h0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge y (1 / 6) with h' | h'
  · exact nonneg2 e1_ok.2.1 (by simpa using h0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  · exact nonneg2 e1_ok.2.2 (by simpa using h0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

theorem cos_up16 (z : ℝ) : cos z ≤ 1 - z ^ 2 / 2 + (z ^ 2) ^ 2 / 24 - (z ^ 2) ^ 3 / 720 + (z ^ 2) ^ 4 / 40320 := by
  have h := cos_taylor 4 z
  simp only [Erasure.Wide.Cp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith
theorem cos_lo20 (z : ℝ) : 1 - z ^ 2 / 2 + (z ^ 2) ^ 2 / 24 - (z ^ 2) ^ 3 / 720 + (z ^ 2) ^ 4 / 40320 - (z ^ 2) ^ 5 / 3628800 ≤ cos z := by
  have h := cos_taylor 5 z
  simp only [Erasure.Wide.Cp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

/-- The upper bound of `1 - T/F`, multiplied out. -/
theorem ratio_up {u : ℝ} (hu : 0 ≤ u) (h2 : 1 / 20 ≤ y) (h3 : y ≤ 1 / 4) :
    Dd y u - sinc u ≤ Dd y u * ((1 - 3 * y) * u ^ 2 / 6 + 0.225 * (y * u ^ 2) ^ 2) := by
  have y0 : 0 ≤ y := by linarith
  have hE : 0 ≤ (1 - 3 * y) * u ^ 2 / 6 + 0.225 * (y * u ^ 2) ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg u)) (by norm_num)) (by positivity)
  obtain ⟨d1, -⟩ := Dd_ge y0 h3 u
  rcases le_total (u ^ 2) 12 with h | h
  · have k := mul_nonneg (pow_nonneg (sq_nonneg u) 2) (pe (sq_nonneg u) h h2 h3)
    simp only [ev2, ev, e1] at k; push_cast at k
    have c1 := mul_le_mul_of_nonneg_left (cos_lo20 u) y0
    have c2 := mul_le_mul_of_nonneg_left (cos_up16 u) y0
    have s := sinc_lo10 u
    have a1 : (1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320 - (u ^ 2) ^ 5 / 3628800))) *
        ((1 - 3 * y) * u ^ 2 / 6 + 0.225 * (y * u ^ 2) ^ 2) ≤ Dd y u * ((1 - 3 * y) * u ^ 2 / 6 + 0.225 * (y * u ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [Dd]; linarith) hE
    rw [Dd] at a1 ⊢; linarith
  · have h0 : 0 < u := by nlinarith
    have h34 : 3.4 ≤ u := by nlinarith
    have s : -(0.3 : ℝ) ≤ sinc u := by
      rw [sinc_of_ne_zero h0.ne', le_div_iff₀ h0]; nlinarith [neg_one_le_sin u]
    have q : 1.6 ≤ (1 - 3 * y) * u ^ 2 / 6 + 0.225 * (y * u ^ 2) ^ 2 := by nlinarith [sq_nonneg (y * u ^ 2 - 1.1)]
    nlinarith [mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ Dd y u)]

theorem ratio_low {u : ℝ} (h : u ^ 2 ≤ 9.8) (h2 : 1 / 20 ≤ y) (h3 : y ≤ 1 / 4) :
    Dd y u * ((1 - 3 * y) * u ^ 2 / 6 - (0.03 * y ^ 2 + max 0 (0.15 * (y - 8 * y ^ 2))) * (u ^ 2) ^ 2) ≤ Dd y u - sinc u := by
  have y0 : 0 ≤ y := by linarith
  have x0 := sq_nonneg u
  have c1 := mul_le_mul_of_nonneg_left (cos_lo20 u) y0
  have c2 := mul_le_mul_of_nonneg_left (cos_up16 u) y0
  have s := sinc_up8 u
  have hA : 0 ≤ (1 - 3 * y) * u ^ 2 / 6 := div_nonneg (mul_nonneg (by linarith) x0) (by norm_num)
  have fin (b : ℝ) (hb : 0 ≤ b) (hk : 0 ≤ (1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320 - (u ^ 2) ^ 5 / 3628800))) -
        (1 - u ^ 2 / 6 + (u ^ 2) ^ 2 / 120 - (u ^ 2) ^ 3 / 5040 + (u ^ 2) ^ 4 / 362880) -
        (1 - 3 * y) * u ^ 2 / 6 * (1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320))) +
        b * (u ^ 2) ^ 2 * (1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320 - (u ^ 2) ^ 5 / 3628800)))) :
      Dd y u * ((1 - 3 * y) * u ^ 2 / 6 - b * (u ^ 2) ^ 2) ≤ Dd y u - sinc u := by
    have a1 : Dd y u * ((1 - 3 * y) * u ^ 2 / 6) ≤ (1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320))) * ((1 - 3 * y) * u ^ 2 / 6) :=
      mul_le_mul_of_nonneg_right (by rw [Dd]; linarith) hA
    have a2 : (1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320 - (u ^ 2) ^ 5 / 3628800))) * (b * (u ^ 2) ^ 2) ≤ Dd y u * (b * (u ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [Dd]; linarith) (by positivity)
    have a3 : 1 - y * (1 - (1 - u ^ 2 / 2 + (u ^ 2) ^ 2 / 24 - (u ^ 2) ^ 3 / 720 + (u ^ 2) ^ 4 / 40320 - (u ^ 2) ^ 5 / 3628800)) ≤ Dd y u := by rw [Dd]; linarith
    rw [mul_sub]; linarith
  rcases le_total y (1 / 8) with h' | h'
  · rw [max_eq_right (by nlinarith)]
    refine fin _ (by nlinarith) ?_
    have k := mul_nonneg (pow_nonneg x0 2) (nonneg2 g1_ok (x := u ^ 2) (y := y) (by simpa using x0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
    simp only [ev2, ev, g1] at k; push_cast at k; linarith
  · rw [max_eq_left (by nlinarith)]
    refine fin _ (by positivity) ?_
    have k := mul_nonneg (pow_nonneg x0 2) (nonneg2 g2_ok (x := u ^ 2) (y := y) (by simpa using x0) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
    simp only [ev2, ev, g2] at k; push_cast at k; linarith

end
end Every.Band.Dual
