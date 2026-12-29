import Band.Basic

/-! # `G(r)/r` increases, `Γ` decreases, and `Γ` from the arcsine of `r`; the price from two numbers -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section

theorem EE_mono {r u : ℝ} (h0 : 0 < r) (h : r ≤ u) (h1 : u ≤ 1) : EE r ≤ EE u := by
  have u0 : 0 < u := h0.trans_le h
  have a0 : 0 ≤ arcsin u := arcsin_nonneg.2 u0.le
  have a1 := arcsin_le_pi_div_two u
  have t1 : r / u ≤ 1 := (div_le_one u0).2 h
  have key : arcsin r ≤ r / u * arcsin u := by
    have k0 : 0 ≤ r / u * arcsin u := by positivity
    have k1 : r / u * arcsin u ≤ arcsin u := mul_le_of_le_one_left a0 t1
    rw [arcsin_le_iff_le_sin ⟨by linarith, h.trans h1⟩ ⟨by linarith [pi_pos], k1.trans a1⟩]
    have c : (1 - r / u) • sin 0 + (r / u) • sin (arcsin u) ≤ sin ((1 - r / u) • 0 + (r / u) • arcsin u) :=
      strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ⟨a0, by linarith [pi_pos]⟩ (by linarith) (by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, sin_zero, zero_add, sin_arcsin (by linarith) h1] at c
    rwa [div_mul_cancel₀ _ u0.ne'] at c
  unfold EE G
  rw [div_le_div_iff₀ h0 u0]
  have : arcsin r * u ≤ arcsin u * r := by
    have := mul_le_mul_of_nonneg_right key u0.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ u0.ne', mul_comm r] at this
  have k : 0 ≤ 2 / π := by positivity
  nlinarith

theorem half_pos {r : ℝ} (h1 : r < 1) : 0 < √((1 - r) / 2) := sqrt_pos.2 (by linarith)

theorem Gam_eq {r : ℝ} (h0 : -1 ≤ r) (h1 : r < 1) : Gam r = (1 - 2 / π * arcsin r) / (2 * √((1 - r) / 2)) := by
  have e : arcsin √((1 - r) / 2) = arccos r / 2 := by
    have := sin_half_eq_sqrt (arccos_nonneg r) (by linarith [arccos_le_pi r, pi_pos])
    rw [cos_arccos h0 h1.le] at this
    rw [← this]
    exact arcsin_sin (by linarith [arccos_nonneg r, pi_pos]) (by linarith [arccos_le_pi r])
  have := half_pos h1
  have := pi_pos
  rw [Gam, G, e, arccos]; field_simp

theorem Gam_anti {r u : ℝ} (h0 : 0 ≤ r) (h : r ≤ u) (h1 : u < 1) : Gam u ≤ Gam r :=
  EE_mono (half_pos h1) (sqrt_le_sqrt (by linarith)) (sqrt_le_one.2 (by linarith))

/-- The price from below by a tangent of the square: any `s ≤ U - w u0` with `2 v s w ≤ z`. -/
theorem price_tangent {z v U w u0 s Z V X W u : ℝ} (hz : z ≤ Z) (hv : v ≤ V) (v0 : 0 ≤ v) (hU : U ≤ X) (hw : W ≤ w) (hu0 : 0 ≤ u0) (hu : u0 ≤ u)
    (hs : 0 ≤ s) (h : 2 * v * s * w ≤ z) : z * u0 + v * s * (2 * (U - w * u0) - s) ≤ Z * u + V * max 0 (X - W * u) ^ 2 := by
  have u1 : 0 ≤ u := hu0.trans hu
  have a : U - w * u ≤ X - W * u := by nlinarith
  have b : max 0 (U - w * u) ^ 2 ≤ max 0 (X - W * u) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl a) 2
  have c : 2 * s * (U - w * u) - s ^ 2 ≤ max 0 (U - w * u) ^ 2 := by
    nlinarith [le_max_right 0 (U - w * u), sq_nonneg (max 0 (U - w * u) - s), mul_le_mul_of_nonneg_left (le_max_right 0 (U - w * u)) hs]
  have d : v * max 0 (U - w * u) ^ 2 ≤ V * max 0 (X - W * u) ^ 2 := mul_le_mul hv b (by positivity) (v0.trans hv)
  nlinarith [mul_le_mul_of_nonneg_right hz u1, mul_le_mul_of_nonneg_left c v0, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hu)]

end
end Every.Band
