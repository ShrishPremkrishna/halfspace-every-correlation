import Band.Basic
import Wide.Signed.Taylor

/-! # `arcsin √p / √p`: convex in `p`, secants, rational values

`G r / r = K φ(r²)` and `Γ = K φ((1-r)/2)`. -/
namespace Every.Band
open Real Finset Noise Every.Erasure MeasureTheory
noncomputable section

def phS (p : ℝ) : ℝ := arcsin √p / √p

theorem invSqrt_convex : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun x => 1 / √x := by
  have h : ConvexOn ℝ (sqrt '' Set.Ioi 0) fun x : ℝ => x ^ (-1 : ℤ) := (convexOn_zpow (-1)).subset
    (by rintro _ ⟨x, hx, rfl⟩; exact sqrt_pos.2 hx) ((isPreconnected_Ioi.image _ continuous_sqrt.continuousOn).convex)
  have h2 := h.comp_concaveOn (strictConcaveOn_sqrt.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have := sqrt_pos.2 hx
    simp only [zpow_neg_one]; exact inv_anti₀ this hxy)
  refine h2.congr fun x _ => ?_
  simp

theorem phS_int {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    IntervalIntegrable (fun s : ℝ => 1 / √(1 - p * s ^ 2)) volume 0 1 ∧ ∫ s in (0 : ℝ)..1, 1 / √(1 - p * s ^ 2) = phS p := by
  have hp := sqrt_pos.2 h0
  have pos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - p * s ^ 2 := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith
  have hi : IntervalIntegrable (fun s : ℝ => 1 / √(1 - p * s ^ 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have := (sqrt_pos.2 (pos s hs)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => arcsin (√p * s) / √p) (fun s hs => ?_) hi]
  · simp [phS]
  · have h2 := pos s hs
    have e : 1 - (√p * s) ^ 2 = 1 - p * s ^ 2 := by rw [mul_pow, sq_sqrt h0.le]
    have h3 : (√p * s) ^ 2 < 1 := by linarith
    have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h3)
    have := ((hasDerivAt_arcsin h4.1.ne' h4.2.ne).comp s ((hasDerivAt_id s).const_mul √p)).div_const √p
    refine this.congr_deriv ?_
    rw [e]; field_simp

theorem phS_convex : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) phS := by
  refine ⟨convex_Ioo 0 1, fun p hp q hq a b ha hb hab => ?_⟩
  have hm := convex_Ioo (0 : ℝ) 1 hp hq ha hb hab
  obtain ⟨i1, e1⟩ := phS_int hp.1 hp.2
  obtain ⟨i2, e2⟩ := phS_int hq.1 hq.2
  obtain ⟨i3, e3⟩ := phS_int hm.1 hm.2
  rw [← e1, ← e2, ← e3, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul a) (i2.const_mul b)]
  refine intervalIntegral.integral_mono_on zero_le_one i3 ((i1.const_mul a).add (i2.const_mul b)) fun s hs => ?_
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have := invSqrt_convex.2 (show (1 - p * s ^ 2) ∈ Set.Ioi (0 : ℝ) by have := hp.1; have := hp.2; simp only [Set.mem_Ioi]; nlinarith)
    (show (1 - q * s ^ 2) ∈ Set.Ioi (0 : ℝ) by have := hq.1; have := hq.2; simp only [Set.mem_Ioi]; nlinarith) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  rwa [show a * (1 - p * s ^ 2) + b * (1 - q * s ^ 2) = 1 - (a * p + b * q) * s ^ 2 by linear_combination hab] at this

theorem phS_quarter : phS (1 / 4) = π / 3 := by
  have : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have h : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [phS, this, h]; ring

theorem K_quarter : 2 / π * phS (1 / 4) = 2 / 3 := by rw [phS_quarter]; field_simp [pi_pos.ne']

theorem EE_eq {r : ℝ} (h : 0 < r) : EE r = 2 / π * phS (r ^ 2) := by
  rw [EE, Every.Erasure.G, phS, sqrt_sq h.le]; ring
theorem Gam_ph (r : ℝ) : Gam r = 2 / π * phS ((1 - r) / 2) := by rw [Gam, Every.Erasure.G, phS]; ring

/-! ## Rational values: `Q(q² p) = sin(q √p) / (q √p)` cut -/

def sincp (N : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range N, (-1) ^ i * z ^ i / (2 * i + 1).factorial

theorem Sp_eq (N : ℕ) {q p : ℝ} (hp : 0 ≤ p) : Wide.Sp N (q * √p) = √p * (q * sincp N (q ^ 2 * p)) := by
  rw [Wide.Sp, sincp, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : (q * √p) ^ (2 * i + 1) = √p * (q * (q ^ 2 * p) ^ i) := by
    rw [pow_succ, pow_mul, mul_pow, sq_sqrt hp]; ring
  rw [this]; ring

theorem phS_le {p q : ℝ} (h0 : 0 < p) (hq : 0 ≤ q) (hq1 : q ^ 2 * p ≤ 2.46) (N : ℕ) (h : 1 ≤ q * sincp (2 * N + 2) (q ^ 2 * p)) : phS p ≤ q := by
  have hs := sqrt_pos.2 h0
  have h1 := (Wide.taylor (2 * N + 1)).2 (q * √p) (by positivity)
  rw [Sp_eq _ h0.le, show (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 by rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul]; simp, one_mul] at h1
  have h2 : √p ≤ sin (q * √p) := by nlinarith
  have hpi : q * √p ≤ π / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith [pi_pos]) |>.2
    rw [mul_pow, sq_sqrt h0.le]; nlinarith [pi_gt_d6]
  rw [phS, div_le_iff₀ hs]
  calc arcsin √p ≤ arcsin (sin (q * √p)) := monotone_arcsin h2
    _ = q * √p := arcsin_sin (by linarith [pi_pos, mul_nonneg hq hs.le]) hpi

theorem le_phS {p q : ℝ} (h0 : 0 < p) (hq : 0 ≤ q) (hq1 : q ^ 2 * p ≤ 2.46) (N : ℕ) (h : q * sincp (2 * N + 1) (q ^ 2 * p) ≤ 1) : q ≤ phS p := by
  have hs := sqrt_pos.2 h0
  have h1 := (Wide.taylor (2 * N)).2 (q * √p) (by positivity)
  rw [Sp_eq _ h0.le, show (-1 : ℝ) ^ (2 * N + 1) = -1 by rw [pow_succ, pow_mul]; simp] at h1
  have h2 : sin (q * √p) ≤ √p := by nlinarith
  have hpi : q * √p ≤ π / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith [pi_pos]) |>.2
    rw [mul_pow, sq_sqrt h0.le]; nlinarith [pi_gt_d6]
  rw [phS, le_div_iff₀ hs]
  calc q * √p = arcsin (sin (q * √p)) := (arcsin_sin (by linarith [pi_pos, mul_nonneg hq hs.le]) hpi).symm
    _ ≤ arcsin √p := monotone_arcsin h2

/-! ## The two secants of `S` -/

theorem secE {r u : ℝ} (hr : 1 / 2 < r) (hu : r ≤ u) (h1 : u < 1) : (EE r - 2 / 3) / (2 * r - 1) ≤ (EE u - 2 / 3) / (2 * u - 1) := by
  have hK : 0 < 2 / π := by positivity
  have h := phS_convex.secant_mono (a := 1 / 4) (x := r ^ 2) (y := u ^ 2) ⟨by norm_num, by norm_num⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    (by nlinarith) (by nlinarith) (by nlinarith)
  have h0 : 0 ≤ (phS (r ^ 2) - phS (1 / 4)) / (r ^ 2 - 1 / 4) := by
    refine le_trans ?_ (phS_convex.secant_mono (a := 1 / 4) (x := 1 / 100) (y := r ^ 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by nlinarith, by nlinarith⟩
      (by norm_num) (by nlinarith) (by nlinarith))
    refine div_nonneg_of_nonpos (sub_nonpos.2 ?_) (by norm_num)
    have : phS (1 / 100) ≤ 1.04 := phS_le (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num [sincp, sum_range_succ, Nat.factorial])
    rw [phS_quarter]; linarith [pi_gt_d6]
  have e : ∀ x : ℝ, 1 / 2 < x → (EE x - 2 / 3) / (2 * x - 1) = 2 / π * (((phS (x ^ 2) - phS (1 / 4)) / (x ^ 2 - 1 / 4)) * ((x + 1 / 2) / 2)) := fun x hx => by
    have a : 2 * x - 1 ≠ 0 := by linarith
    have b : x ^ 2 - 1 / 4 ≠ 0 := by nlinarith
    have c : 2 * x + 1 ≠ 0 := by linarith
    rw [EE_eq (by linarith), ← K_quarter, show x ^ 2 - 1 / 4 = (2 * x - 1) * (2 * x + 1) / 4 by ring]
    generalize phS (x ^ 2) = y; generalize phS (1 / 4) = z
    field_simp; ring
  rw [e r hr, e u (hr.trans_le hu)]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  exact mul_le_mul h (by linarith) (by linarith) (h0.trans h)

/-- `l` may lie on either side of 1/2. -/
theorem secG {r l : ℝ} (hr : 1 / 2 < r) (h1 : r < 1) (hl : l ≤ r) (h0 : -1 < l) (hn : l ≠ 1 / 2) :
    (2 / 3 - Gam r) / (2 * r - 1) ≤ (2 / 3 - Gam l) / (2 * l - 1) := by
  have hK : 0 < 2 / π := by positivity
  have h := phS_convex.secant_mono (a := 1 / 4) (x := (1 - r) / 2) (y := (1 - l) / 2) ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by intro h; linarith) (by intro h; apply hn; linarith) (by linarith)
  have e : ∀ x : ℝ, x ≠ 1 / 2 → (2 / 3 - Gam x) / (2 * x - 1) = 2 / π * ((phS ((1 - x) / 2) - phS (1 / 4)) / ((1 - x) / 2 - 1 / 4) / 4) := fun x hx => by
    have a : 2 * x - 1 ≠ 0 := fun h => hx (by linarith)
    have b : (1 - x) / 2 - 1 / 4 ≠ 0 := fun h => hx (by linarith)
    rw [Gam_ph, ← K_quarter, show (1 - x) / 2 - 1 / 4 = -(2 * x - 1) / 4 by ring]
    generalize phS ((1 - x) / 2) = y; generalize phS (1 / 4) = z
    field_simp; ring
  rw [e r hr.ne', e l hn]
  exact mul_le_mul_of_nonneg_left (by linarith) hK.le

end
end Every.Band
