import Below.Grid.Fn
import Below.Grid.Defs
import Band.Dual.Norms.Bern
import Band.Dual.Norms.Factors
import Band.Dual.Norms.Local

/-! # The polynomial above the multiplier: `km y ≤ (1 - y) P(y)`, and the right side decreases -/
namespace Every.Band.Grid
open Real Every.Erasure.Wide Every.Band.Dual Every.Band.Dual.Bern
noncomputable section

/-! ## Lists of coefficients: products, derivatives, the reflection -/

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: l, m => Bern.add (smul c m) (0 :: pmul l m)
def pder : List ℚ → List ℚ
  | [] => []
  | _ :: l => Bern.add l (0 :: pder l)
def pref : List ℚ → List ℚ
  | [] => []
  | c :: l => Bern.add [c] (Bern.lin 1 (-1) (pref l))

theorem ev_pmul (x : ℝ) : ∀ l m : List ℚ, ev x (pmul l m) = ev x l * ev x m
  | [], m => by simp [pmul, ev]
  | c :: l, m => by rw [pmul, ev_add, ev_smul, ev, ev, ev_pmul x l m]; push_cast; ring
theorem ev_pref (x : ℝ) : ∀ l : List ℚ, ev x (pref l) = ev (1 - x) l
  | [] => rfl
  | c :: l => by rw [pref, ev_add, ev_lin, ev_pref x l, ev, ev, ev]; push_cast; ring
theorem ev_pder (x : ℝ) : ∀ l : List ℚ, HasDerivAt (fun y => ev y l) (ev x (pder l)) x
  | [] => hasDerivAt_const x 0
  | c :: l => by
    have h := ((hasDerivAt_id x).mul (ev_pder x l)).const_add (c : ℝ)
    refine h.congr_deriv ?_
    rw [pder, ev_add, ev]; simp

/-! ## The polynomials, in `y` -/

/-- `P`. -/
def Pl : List ℚ := [10011 / 10000, 9814 / 10000, -3976 / 10000, 12853 / 10000, 7533 / 10000, -14971 / 10000, 11637 / 10000]
def lo' : ℚ := 3.1415
def hi' : ℚ := 3.1416
/-- `sinc (π y)` from below and above, `cos (π y)` from above, `π² (sin v - v cos v) / v³` from above. -/
def Sl' : List ℚ := [1, 0, -hi' ^ 2 / 6, 0, lo' ^ 4 / 120, 0, -hi' ^ 6 / 5040, 0, lo' ^ 8 / 362880, 0, -hi' ^ 10 / 39916800]
def Ul : List ℚ := [1, 0, -lo' ^ 2 / 6, 0, hi' ^ 4 / 120, 0, -lo' ^ 6 / 5040, 0, hi' ^ 8 / 362880]
def Cl : List ℚ := [1, 0, -lo' ^ 2 / 2, 0, hi' ^ 4 / 24, 0, -lo' ^ 6 / 720, 0, hi' ^ 8 / 40320]
def Tl' : List ℚ := [hi' ^ 2 / 3, 0, -lo' ^ 4 / 30, 0, hi' ^ 6 / 840, 0, -lo' ^ 8 / 45360, 0, hi' ^ 10 / 3991680]
def Kl : List ℚ := pmul [1, -1] Pl

theorem chk1 : ok1 0 (501 / 1000) (Bern.add (pmul Kl (pmul Sl' Sl')) (smul (-1) (Bern.add (pmul [1, -1] Cl) (pmul [0, 1] Ul)))) = true := by decide +kernel
theorem chk2 : ok1 0 (501 / 1000) (Bern.add (pmul (pref Pl) (pmul Sl' Sl')) (smul (-1) (pmul (pmul [1, -1] [1, -1]) Tl'))) = true := by decide +kernel
theorem chk3 : ok1 0 1 (smul (-1) (pder Kl)) = true := by decide +kernel
theorem chk4 : ok1 0 (501 / 1000) Sl' = true := by decide +kernel
theorem chk5 : ok1 0 1 Pl = true := by decide +kernel

/-! ## Taylor -/

theorem mul_sc (u : ℝ) : u * sinc u = sin u := by
  rcases eq_or_ne u 0 with rfl | h
  · simp
  · rw [sinc_of_ne_zero h]; field_simp

theorem sc_up11 {x : ℝ} (hx : 0 ≤ x) : sin x - x * cos x ≤ x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 - x ^ 9 / 45360 + x ^ 11 / 3991680 := by
  have := mono0 (f := fun x => x ^ 3 / 3 - x ^ 5 / 30 + x ^ 7 / 840 - x ^ 9 / 45360 + x ^ 11 / 3991680 - (sin x - x * cos x))
    (f' := fun x => x * (x * (1 - x ^ 2 / 6 + (x ^ 2) ^ 2 / 120 - (x ^ 2) ^ 3 / 5040 + (x ^ 2) ^ 4 / 362880) - sin x)) (fun x => by
    refine ((((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 5 x).div_const 30)).add ((hasDerivAt_pow 7 x).div_const 840)).sub ((hasDerivAt_pow 9 x).div_const 45360)).add
      ((hasDerivAt_pow 11 x).div_const 3991680) |>.sub (hasDerivAt_sc x)).congr_deriv ?_
    push_cast; ring) (by simp) (fun x h => mul_nonneg h (by rw [← mul_sc x]; exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (sinc_up8 x) h))) hx
  linarith

theorem pi_pow (i : ℕ) : (lo' : ℝ) ^ i ≤ π ^ i ∧ π ^ i ≤ (hi' : ℝ) ^ i := by
  have h1 : (lo' : ℝ) ≤ π := by have := pi_gt_d4; unfold lo'; push_cast; linarith
  have h2 : π ≤ (hi' : ℝ) := by have := pi_lt_d4; unfold hi'; push_cast; linarith
  exact ⟨pow_le_pow_left₀ (by unfold lo'; norm_num) h1 i, pow_le_pow_left₀ pi_pos.le h2 i⟩

section
variable (y : ℝ)
theorem pw (i : ℕ) : 0 ≤ y ^ (2 * i) := by rw [pow_mul]; positivity
theorem Sl_le : ev y Sl' ≤ sinc (π * y) := by
  refine le_trans ?_ (sinc_lo10 (π * y))
  have a1 := mul_le_mul_of_nonneg_right (pi_pow 2).2 (pw y 1)
  have a2 := mul_le_mul_of_nonneg_right (pi_pow 4).1 (pw y 2)
  have a3 := mul_le_mul_of_nonneg_right (pi_pow 6).2 (pw y 3)
  have a4 := mul_le_mul_of_nonneg_right (pi_pow 8).1 (pw y 4)
  have a5 := mul_le_mul_of_nonneg_right (pi_pow 10).2 (pw y 5)
  simp only [Nat.reduceMul] at a1 a2 a3 a4 a5
  simp only [Sl', ev]; push_cast
  linarith
theorem Ul_ge : sinc (π * y) ≤ ev y Ul := by
  refine (sinc_up8 (π * y)).trans ?_
  have a1 := mul_le_mul_of_nonneg_right (pi_pow 2).1 (pw y 1)
  have a2 := mul_le_mul_of_nonneg_right (pi_pow 4).2 (pw y 2)
  have a3 := mul_le_mul_of_nonneg_right (pi_pow 6).1 (pw y 3)
  have a4 := mul_le_mul_of_nonneg_right (pi_pow 8).2 (pw y 4)
  simp only [Nat.reduceMul] at a1 a2 a3 a4
  simp only [Ul, ev]; push_cast
  linarith
theorem Cl_ge : cos (π * y) ≤ ev y Cl := by
  refine (cos_up16 (π * y)).trans ?_
  have a1 := mul_le_mul_of_nonneg_right (pi_pow 2).1 (pw y 1)
  have a2 := mul_le_mul_of_nonneg_right (pi_pow 4).2 (pw y 2)
  have a3 := mul_le_mul_of_nonneg_right (pi_pow 6).1 (pw y 3)
  have a4 := mul_le_mul_of_nonneg_right (pi_pow 8).2 (pw y 4)
  simp only [Nat.reduceMul] at a1 a2 a3 a4
  simp only [Cl, ev]; push_cast
  linarith
theorem Tl_ge (h0 : 0 ≤ y) : sin (π * y) - π * y * cos (π * y) ≤ π * y ^ 3 * ev y Tl' := by
  refine (sc_up11 (mul_nonneg pi_pos.le h0)).trans ?_
  have a2 := mul_le_mul_of_nonneg_right (pi_pow 2).2 (pw y 0)
  have a3 := mul_le_mul_of_nonneg_right (pi_pow 4).1 (pw y 1)
  have a4 := mul_le_mul_of_nonneg_right (pi_pow 6).2 (pw y 2)
  have a5 := mul_le_mul_of_nonneg_right (pi_pow 8).1 (pw y 3)
  have a6 := mul_le_mul_of_nonneg_right (pi_pow 10).2 (pw y 4)
  have b : π ^ 2 / 3 - π ^ 4 * y ^ 2 / 30 + π ^ 6 * y ^ 4 / 840 - π ^ 8 * y ^ 6 / 45360 + π ^ 10 * y ^ 8 / 3991680 ≤ ev y Tl' := by
    simp only [Nat.reduceMul, pow_zero, mul_one] at a2 a3 a4 a5 a6
    simp only [Tl', ev]; push_cast; linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (show 0 ≤ π * y ^ 3 by have := pi_pos; positivity)); ring
end

/-! ## The bound -/

/-- `(1 - y) P(y)`. -/
def kP (y : ℝ) : ℝ := (1 - y) * ev y Pl
theorem ev_Kl (y : ℝ) : ev y Kl = kP y := by rw [Kl, ev_pmul, kP]; simp only [ev]; push_cast; ring

theorem kP_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : 0 ≤ kP y := mul_nonneg (by linarith) (nonneg1 chk5 (by simpa using h0) (by simpa using h1))

theorem kk_div {x : ℝ} (hx : 0 < x) (hs : 0 < sinc x) : kk x = (x * sinc x + (π - x) * cos x) / (π * sinc x ^ 2) := by
  rw [kk, ← mul_sc x]; field_simp

theorem km_le_low {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) : km y ≤ kP y := by
  have y0 : ((0 : ℚ) : ℝ) ≤ y := by push_cast; exact h0.le
  have y1 : y < ((501 / 1000 : ℚ) : ℝ) := by push_cast; linarith
  have c := nonneg1 chk1 y0 y1
  have s0 := nonneg1 chk4 y0 y1
  have hx : 0 < π * y := mul_pos pi_pos h0
  have hs : 0 < sinc (π * y) := by
    rw [sinc_of_ne_zero hx.ne']; exact div_pos (sin_pos_of_pos_of_lt_pi hx (by nlinarith [pi_pos])) hx
  rw [km_in h0 (by linarith), kk_div hx hs, div_le_iff₀ (by have := pi_pos; positivity)]
  rw [ev_add, ev_pmul, ev_pmul, ev_smul, ev_add, ev_pmul, ev_pmul, ev_Kl] at c
  simp only [ev] at c; push_cast at c
  have a := mul_le_mul_of_nonneg_left (Ul_ge y) h0.le
  have b := mul_le_mul_of_nonneg_left (Cl_ge y) (show 0 ≤ 1 - y by linarith)
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 (Sl_le y) 2) (kP_nonneg h0.le (by linarith))
  have e : y * sinc (π * y) + (1 - y) * cos (π * y) ≤ kP y * sinc (π * y) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left e pi_pos.le
  linarith

theorem km_le_high {y : ℝ} (h0 : 1 / 2 ≤ y) (h1 : y < 1) : km y ≤ kP y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = 1 - z := ⟨1 - y, by ring⟩
  have z0 : 0 < z := by linarith
  have y0 : ((0 : ℚ) : ℝ) ≤ z := by push_cast; exact z0.le
  have y1 : z < ((501 / 1000 : ℚ) : ℝ) := by push_cast; linarith
  have c := nonneg1 chk2 y0 y1
  have s0 := nonneg1 chk4 y0 y1
  have hx : 0 < π * z := mul_pos pi_pos z0
  have hs : 0 < sinc (π * z) := by
    rw [sinc_of_ne_zero hx.ne']; exact div_pos (sin_pos_of_pos_of_lt_pi hx (by nlinarith [pi_pos])) hx
  have p0 := pi_pos
  have P0 : 0 ≤ ev (1 - z) Pl := nonneg1 chk5 (by push_cast; linarith) (by push_cast; linarith)
  rw [km_in (by linarith) h1, show π * (1 - z) = π - π * z by ring, kk_refl, ← mul_sc (π * z), div_le_iff₀ (by positivity), kP]
  rw [ev_add, ev_pmul, ev_pmul, ev_smul, ev_pmul, ev_pmul, ev_pref] at c
  have t := Tl_ge z z0.le
  rw [← mul_sc (π * z)] at t
  have l1 : ev z [1, -1] = 1 - z := by simp only [ev]; push_cast; ring
  rw [l1] at c
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 (Sl_le z) 2) P0
  have e : (1 - z) ^ 2 * ev z Tl' ≤ ev (1 - z) Pl * sinc (π * z) ^ 2 := by push_cast at c; nlinarith
  have f := mul_le_mul_of_nonneg_left t (show 0 ≤ (π - π * z) ^ 2 by positivity)
  have g := mul_le_mul_of_nonneg_left e (show 0 ≤ π ^ 3 * z ^ 3 by positivity)
  refine f.trans ((le_of_eq ?_).trans (g.trans (le_of_eq ?_))) <;> ring

theorem km_le_kP {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : km y ≤ kP y := (le_total y (1 / 2)).elim (km_le_low h0) fun h => km_le_high h h1

theorem kP_anti {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : kP y ≤ kP x := by
  have m : AntitoneOn (fun y => ev y Kl) (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun x _ => (ev_pder x Kl).continuousAt.continuousWithinAt) (fun x _ => (ev_pder x Kl).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [interior_Icc] at hx
      rw [(ev_pder x Kl).deriv]
      have := nonneg1 chk3 (x := x) (by simpa using hx.1.le) (by simpa using hx.2)
      rw [ev_smul] at this; push_cast at this; linarith
  have := m ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h
  simpa only [ev_Kl] using this

end
end Every.Band.Grid
