import Band.Dual.Interfaces
import Band.Last

/-! # The functions `A = h_d - 2α h_r`, `M = h_d - 2β h_t` have the sign of the argument, and their first absolute moments -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure OP MeasureTheory
noncomputable section
variable {n : ℕ} {r z z1 z2 c l1 l2 y : ℝ}

/-! ## Parameters -/

theorem uz_pos (h0 : 0 < z) (h1 : z < 1) : 0 < uz z := by
  have : 0 < 1 - z ^ 2 := by nlinarith
  unfold uz; positivity

theorem uz_sq (h0 : 0 < z) (h1 : z < 1) : uz z ^ 2 * (1 - z ^ 2) = 1 := by
  have : 0 < 1 - z ^ 2 := by nlinarith
  rw [uz, div_pow, sq_sqrt this.le]; field_simp

theorem sig_uz (z : ℝ) : sig z = z * uz z := by rw [sig, uz]; ring

structure Prm (r : ℝ) : Prop where
  p0 : 1 / 20 ≤ pp r
  p1 : pp r ≤ 1 / 4
  d0 : 0 < dd r
  d1 : dd r ≤ 1 / 2
  dr : dd r ≤ r
  u0 : 0 < ud r
  b0 : 0 < be r
  ud2 : ud r ^ 2 * (1 - pp r) = 1
  uzd : uz (dd r) = ud r
  al : 2 * dd r * uz r = ud r
  bt : 2 * be r * uz (1 / 2) = ud r
  dsq : dd r ^ 2 = pp r

theorem prm (h0 : 1 / 2 ≤ r) (h1 : r ≤ 9 / 10) : Prm r := by
  have p0 : 1 / 20 ≤ pp r := by unfold pp; linarith
  have p1 : pp r ≤ 1 / 4 := by unfold pp; linarith
  have pp0 : 0 < pp r := by linarith
  have q0 : 0 < 1 - pp r := by linarith
  have e : dd r ^ 2 = pp r := sq_sqrt pp0.le
  have d0 : 0 < dd r := sqrt_pos.2 pp0
  have d1 : dd r ≤ 1 / 2 := by nlinarith
  have u0 : 0 < ud r := by unfold ud; positivity
  have h3 : (0 : ℝ) < √(3 / 4) := sqrt_pos.2 (by norm_num)
  refine ⟨p0, p1, d0, d1, d1.trans h0, u0, by unfold be; positivity, ?_, ?_, ?_, ?_, e⟩
  · rw [ud, div_pow, sq_sqrt q0.le]; field_simp
  · rw [uz, e, ud]
  · have k : 1 - r ^ 2 = 2 ^ 2 * pp r * (1 - pp r) := by unfold pp; ring
    have k2 : √(1 - r ^ 2) = 2 * dd r * √(1 - pp r) := by rw [k, sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq (by norm_num), dd]
    rw [uz, k2, ud]; field_simp
  · rw [uz, be, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num]; field_simp

/-! ## Monotony in the parameter -/

theorem clip_mono {R1 R2 : ℝ} (hy : 0 ≤ y) (h0 : 0 ≤ R1) (h : R1 ≤ R2) : Every.Need.clip y R1 ≤ Every.Need.clip y R2 := by
  unfold Every.Need.clip
  rw [abs_of_nonneg (add_nonneg hy h0), abs_of_nonneg (add_nonneg hy (h0.trans h))]
  have := abs_sub_abs_le_abs_sub (y - R2) (y - R1)
  rw [show y - R2 - (y - R1) = -(R2 - R1) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 h)] at this
  linarith

theorem clip_int' (y l : ℝ) : IntegrableOn (fun t => Every.Need.ray t * Every.Need.clip y (√l * t)) (Set.Ioi 0) := by
  refine Integrable.mul_bdd (c := |y|) Every.Need.ray_int (Continuous.aestronglyMeasurable (by unfold Every.Need.clip; fun_prop)) (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Every.Need.clip, abs_div, abs_two, div_le_iff₀ (by norm_num)]
  have := abs_abs_sub_abs_le (y + √l * t) (-(y - √l * t))
  rw [abs_neg, show y + √l * t - -(y - √l * t) = y * 2 by ring, abs_mul, abs_two] at this
  exact this

theorem psi_root (h : 0 < l1) (y : ℝ) : √l1 * psi l1 y = √(2 / π) * ∫ t in Set.Ioi (0 : ℝ), Every.Need.ray t * Every.Need.clip y (√l1 * t) := by
  have := sqrt_pos.2 h
  rw [psi_eq, Every.Need.psi_clip h]; field_simp

theorem psi_mono (h1 : 0 < l1) (h : l1 ≤ l2) (hy : 0 ≤ y) : √l1 * psi l1 y ≤ √l2 * psi l2 y := by
  rw [psi_root h1, psi_root (h1.trans_le h)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (clip_int' y l1) (clip_int' y l2) measurableSet_Ioi fun t ht => ?_) (sqrt_nonneg _)
  have h0 : (0 : ℝ) ≤ t := le_of_lt ht
  exact mul_le_mul_of_nonneg_left (clip_mono hy (by positivity) (mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) h0)) (Every.Need.ray_nonneg ht)

theorem hz_eq (h0 : 0 < z) (h1 : z < 1) (y : ℝ) : hz z y = uz z * (√(ell z) * psi (ell z) y) := by
  have hu := uz_pos h0 h1
  rw [hz, (ell_eq h0 h1).2, sig_uz]; field_simp

theorem hz_neg (z y : ℝ) : hz z (-y) = -hz z y := by rw [hz, hz, psi_neg, neg_div]

/-- `|h_z| = κ u_z |y| - χ_z`. -/
theorem abs_hz (h0 : 0 < z) (y : ℝ) : |hz z y| = k0 * uz z * |y| - chi z y / z := by
  rw [hz, abs_div, abs_of_pos h0, chi, sig_uz]; field_simp; ring

/-- The sign, with the two linear parts equal. -/
theorem abs_diff (h0 : 0 < z1) (h : z1 ≤ z2) (h1 : z2 < 1) (hc : 2 * c * uz z2 = uz z1) (y : ℝ) :
    |hz z1 y - 2 * c * hz z2 y| = 2 * c * (chi z2 y / z2) - chi z1 y / z1 := by
  have h2 := h0.trans_le h
  have h3 := h.trans_lt h1
  have u1 := uz_pos h0 h3
  have u2 := uz_pos h2 h1
  have c0 : 0 < c := by
    by_contra! hn; nlinarith [mul_nonneg (neg_nonneg.2 hn) u2.le]
  have key : ∀ y, 0 ≤ y → |hz z1 y - 2 * c * hz z2 y| = |hz z1 y| - 2 * c * |hz z2 y| := fun y hy => by
    have p1 := psi_nonneg (ell_eq h0 h3).1 hy
    have p2 := psi_nonneg (ell_eq h2 h1).1 hy
    have a1 : 0 ≤ hz z1 y := div_nonneg p1 h0.le
    have a2 : 0 ≤ hz z2 y := div_nonneg p2 h2.le
    have l12 : ell z2 ≤ ell z1 := by
      unfold ell; have := one_div_le_one_div_of_le h0 h; have h4 : 0 < 1 / z2 := by positivity
      nlinarith
    have m := psi_mono (ell_eq h2 h1).1 l12 hy
    have a3 : 0 ≤ hz z1 y - 2 * c * hz z2 y := by
      rw [hz_eq h0 h3, hz_eq h2 h1, ← hc]; nlinarith [mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * c * uz z2 by positivity)]
    rw [abs_of_nonneg a3, abs_of_nonneg a1, abs_of_nonneg a2]
  have key2 : |hz z1 y - 2 * c * hz z2 y| = |hz z1 y| - 2 * c * |hz z2 y| := by
    rcases le_total 0 y with hy | hy
    · exact key y hy
    · have := key (-y) (by linarith)
      rw [hz_neg, hz_neg, show -hz z1 y - 2 * c * -hz z2 y = -(hz z1 y - 2 * c * hz z2 y) by ring, abs_neg, abs_neg, abs_neg] at this
      exact this
  rw [key2, abs_hz h0, abs_hz h2, ← hc]; ring

/-! ## The first moments -/

theorem chiN_eq (h0 : 0 < z) : chiN z / z = Ko * uz z - Jz z := by rw [chiN, sig_uz, Jz, Ko]; field_simp

theorem mean_A (h0 : 0 < z1) (h : z1 ≤ z2) (h1 : z2 < 1) (hc : 2 * c * uz z2 = uz z1) (v : Fin n → ℝ) :
    (Ex fun x => |ho z1 v x - 2 * c * ho z2 v x|) - Jz z1 + 2 * c * Jz z2 = -xo z1 v + 2 * c * xo z2 v := by
  have e : (Ex fun x => |ho z1 v x - 2 * c * ho z2 v x|) = 2 * c * ((Ex fun x => chi z2 (lin v x)) / z2) - (Ex fun x => chi z1 (lin v x)) / z1 := by
    rw [← Ex_div, ← Ex_div, ← Ex_mul_left, ← Ex_sub]; exact Ex_congr fun x => abs_diff h0 h h1 hc _
  rw [e, xo, xo, sub_div, sub_div, chiN_eq h0, chiN_eq (h0.trans_le h), ← hc]; ring

theorem mean_M (p : ℝ) (h0 : 0 < z1) (h : z1 ≤ z2) (h1 : z2 < 1) (hc : 2 * c * uz z2 = uz z1) (v : Fin n → ℝ) :
    (EQ p fun I x => |hs p z1 v I x - 2 * c * hs p z2 v I x|) - Jz z1 + 2 * c * Jz z2 = -xs p z1 v + 2 * c * xs p z2 v := by
  have e : (EQ p fun I x => |hs p z1 v I x - 2 * c * hs p z2 v I x|) =
      2 * c / z2 * (EQ p fun I x => chi z2 (zq p v I x)) + -(1 / z1) * (EQ p fun I x => chi z1 (zq p v I x)) := by
    rw [← EQ_mul_left, ← EQ_mul_left, ← EQ_add]; exact EQ_congr fun I x => by rw [hs, hs, abs_diff h0 h h1 hc]; ring
  rw [e, xs, xs, sub_div, sub_div, chiN_eq h0, chiN_eq (h0.trans_le h), ← hc]; ring
end
end Every.Band.Dual
