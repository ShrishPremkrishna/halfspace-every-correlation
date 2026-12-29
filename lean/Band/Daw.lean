import Band.Need.Gamma

/-!
# The multiplier `g(z) = ∫ u e^{-u²/2} cos(zu)`: `g ≤ (1 - z²/2.25)₊`, `-g ≤ 1/3`, `z²|g| ≤ 1.8`

`g = 1 - z S`, `S(z) = ∫ e^{-u²/2} sin(zu)`, `S' = g`. So `S' + z S = 1`, and every `U` with `U' + z U ≥ 1` stays above `S` once it is above.
-/
namespace Every.Band
open Real MeasureTheory Set
noncomputable section

open Every.Need (gam)
open Every.Need (ray)

def daw (z : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2)) * sin (z * u)

theorem gau_int : IntegrableOn (fun u : ℝ => exp (-(u ^ 2 / 2))) (Ioi 0) := by
  have := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).integrableOn (s := Ioi 0)
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  show exp _ = exp _; congr 1; ring

theorem daw_deriv (z : ℝ) : HasDerivAt daw (gam z) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z u => exp (-(u ^ 2 / 2)) * sin (z * u))
    (F' := fun z u => ray u * cos (z * u)) (x₀ := z) (bound := ray) Filter.univ_mem
    (.of_forall fun z => (by fun_prop : Continuous fun u => exp (-(u ^ 2 / 2)) * sin (z * u)).aestronglyMeasurable)
    ((gau_int).mono' (by fun_prop : Continuous fun u => exp (-(u ^ 2 / 2)) * sin (z * u)).aestronglyMeasurable (.of_forall fun u => by
      rw [norm_mul, norm_of_nonneg (exp_pos _).le]; exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)))
    (Every.Need.gam_int z).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u hu z _ => by
      rw [norm_mul, norm_of_nonneg (Every.Need.ray_nonneg hu)]; exact mul_le_of_le_one_right (Every.Need.ray_nonneg hu) (abs_cos_le_one _)))
    Every.Need.ray_int
    (.of_forall fun u z _ => by
      have h1 := ((hasDerivAt_mul_const u (x := z)).sin).const_mul (exp (-(u ^ 2 / 2)))
      convert h1 using 1; unfold Every.Need.ray; ring)
  exact h.2

theorem gam_daw (z : ℝ) : gam z = 1 - z * daw z := by
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun u => -(exp (-(u ^ 2 / 2)) * cos (z * u))) (ray u * cos (z * u) + z * (exp (-(u ^ 2 / 2)) * sin (z * u))) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => exp (-(u ^ 2 / 2))) (exp (-(u ^ 2 / 2)) * -(2 * u / 2)) u := by
      have := ((hasDerivAt_pow 2 u).div_const 2).neg.exp; simpa using this
    have h2 : HasDerivAt (fun u : ℝ => cos (z * u)) (-sin (z * u) * z) u := by simpa using ((hasDerivAt_id u).const_mul z).cos
    convert (h1.mul h2).neg using 1; unfold Every.Need.ray; ring
  have hi : IntegrableOn (fun u => exp (-(u ^ 2 / 2)) * sin (z * u)) (Ioi 0) :=
    (gau_int).mono' (by fun_prop : Continuous fun u => exp (-(u ^ 2 / 2)) * sin (z * u)).aestronglyMeasurable (.of_forall fun u => by
      rw [norm_mul, norm_of_nonneg (exp_pos _).le]; exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _))
  have ht : Filter.Tendsto (fun u => -(exp (-(u ^ 2 / 2)) * cos (z * u))) Filter.atTop (nhds 0) := by
    rw [← neg_zero]; refine Filter.Tendsto.neg ?_
    refine squeeze_zero_norm (a := fun u => exp (-(u ^ 2 / 2))) (fun u => by
      rw [norm_mul, norm_of_nonneg (exp_pos _).le]; exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)) ?_
    exact tendsto_exp_neg_atTop_nhds_zero.comp ((Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((Every.Need.gam_int z).add (hi.const_mul z)) ht
  rw [integral_add (Every.Need.gam_int z) (hi.const_mul z), integral_const_mul] at h
  simp at h; change gam z + z * daw z = 1 at h; linarith

theorem daw_zero : daw 0 = 0 := by simp [daw]

/-- The barrier. `s = 1` from above, `s = -1` from below. -/
theorem barrier {U U' : ℝ → ℝ} {s a b : ℝ} (hab : a ≤ b) (hU : ∀ x ∈ Icc a b, HasDerivAt U (U' x) x)
    (h : ∀ x ∈ Icc a b, 0 ≤ s * (U' x + x * U x - 1)) (h0 : 0 ≤ s * (U a - daw a)) : 0 ≤ s * (U b - daw b) := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun x => s * (U x - daw x) * exp (x ^ 2 / 2)) (s * (U' x + x * U x - 1) * exp (x ^ 2 / 2)) x := fun x hx => by
    have h1 : HasDerivAt (fun x : ℝ => exp (x ^ 2 / 2)) (exp (x ^ 2 / 2) * (2 * x / 2)) x := by simpa using ((hasDerivAt_pow 2 x).div_const 2).exp
    convert (((hU x hx).sub (daw_deriv x)).const_mul s).mul h1 using 1
    rw [gam_daw]; simp only [Pi.sub_apply]; ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact mul_nonneg (h x (interior_subset hx)) (exp_pos _).le)
  have h2 := hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  exact nonneg_of_mul_nonneg_left ((mul_nonneg h0 (exp_pos _).le).trans h2) (exp_pos _)

end
end Every.Band
