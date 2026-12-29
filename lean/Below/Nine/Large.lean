import Below.Nine.Poi
import Wide.StarMean

/-! # `E(u) ≥ κ √u - .126/√u` for `u ≥ 3`, by the integral over one period -/
namespace Every.Nine
open Real Finset MeasureTheory Every.Erasure Every.Erasure.Wide
noncomputable section

/-- The polynomial below `cos (z/2)`, in `h = 2 √u sin (z/2)`. -/
def gP (u h : ℝ) : ℝ := (1 - h ^ 2 / (8 * u) - h ^ 4 / (32 * u ^ 2)) * exp (-h ^ 2 / 2)

theorem gP_int {u : ℝ} (_hu : 0 < u) : IntegrableOn (gP u) (Set.Ioi 0) ∧ 2 / π * ∫ h in Set.Ioi (0 : ℝ), gP u h = k0 * (1 - 1 / (8 * u) - 3 / (32 * u ^ 2)) := by
  obtain ⟨m0, m2, m4⟩ := gauss_moments
  have g := pow_gauss_integrable
  have e : gP u = fun h => (h ^ 0 * exp (-h ^ 2 / 2) - 1 / (8 * u) * (h ^ 2 * exp (-h ^ 2 / 2))) - 1 / (32 * u ^ 2) * (h ^ 4 * exp (-h ^ 2 / 2)) := by
    funext h; rw [gP]; ring
  have i1 : IntegrableOn (fun h : ℝ => h ^ 0 * exp (-h ^ 2 / 2) - 1 / (8 * u) * (h ^ 2 * exp (-h ^ 2 / 2))) (Set.Ioi 0) := (g 0).sub ((g 2).const_mul _)
  have i2 : IntegrableOn (fun h : ℝ => 1 / (32 * u ^ 2) * (h ^ 4 * exp (-h ^ 2 / 2))) (Set.Ioi 0) := (g 4).const_mul _
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, integral_sub (g 0) ((g 2).const_mul _), integral_const_mul, integral_const_mul]
  linear_combination m0 - 1 / (8 * u) * m2 - 1 / (32 * u ^ 2) * m4

theorem half_cos {u z : ℝ} (hu : 0 < u) (h0 : 0 ≤ z) (h1 : z ≤ π) :
    2 / √u * (gP u (2 * √u * sin (z / 2)) * (√u * cos (z / 2))) ≤ (1 + cos z) * exp (-(u * (1 - cos z))) := by
  have r := sqrt_pos.2 hu
  have r2 : √u ^ 2 = u := sq_sqrt hu.le
  have c0 : 0 ≤ cos (z / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have sc := sin_sq_add_cos_sq (z / 2)
  have e1 : cos z = 2 * cos (z / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  set s := sin (z / 2)
  set c := cos (z / 2)
  have e2 : (2 * √u * s) ^ 2 = 4 * u * s ^ 2 := by rw [mul_pow, mul_pow, r2]; ring
  have e3 : (2 * √u * s) ^ 4 = 16 * u ^ 2 * (s ^ 2) ^ 2 := by rw [show (2 * √u * s) ^ 4 = ((2 * √u * s) ^ 2) ^ 2 by ring, e2]; ring
  have e4 : -(2 * √u * s) ^ 2 / 2 = -(u * (1 - cos z)) := by rw [neg_div, e2, e1]; linear_combination (-(2 * u)) * sc
  have p : 1 - s ^ 2 / 2 - (s ^ 2) ^ 2 / 2 ≤ c := by
    have x0 := sq_nonneg s
    have x1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
    refine le_of_sq_le_sq ?_ c0 |> fun h => h
    have : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [this]; nlinarith [mul_nonneg x0 x0, mul_nonneg (mul_nonneg x0 x0) x0, mul_nonneg (mul_nonneg x0 x0) (sub_nonneg.2 x1), mul_nonneg (mul_nonneg (mul_nonneg x0 x0) x0) (sub_nonneg.2 x1)]
  have e5 : 2 / √u * (gP u (2 * √u * s) * (√u * c)) = 2 * c * (1 - s ^ 2 / 2 - (s ^ 2) ^ 2 / 2) * exp (-(u * (1 - cos z))) := by
    rw [gP, e4, e2, e3]; field_simp; ring
  rw [e5]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have := mul_le_mul_of_nonneg_left p (show 0 ≤ 2 * c by linarith)
  rw [e1]; nlinarith

theorem gP_period {u : ℝ} (hu : 0 < u) : ∫ h in Set.Ioi (0 : ℝ), gP u h ≤ ∫ z in (0 : ℝ)..π, gP u (2 * √u * sin (z / 2)) * (√u * cos (z / 2)) := by
  have r := sqrt_pos.2 hu
  have r2 : √u ^ 2 = u := sq_sqrt hu.le
  have cg : Continuous (gP u) := by unfold gP; fun_prop
  have sub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := fun z => 2 * √u * sin (z / 2)) (f' := fun z => √u * cos (z / 2)) (g := gP u)
    (fun z _ => by
      have h := ((hasDerivAt_id' z).div_const 2).sin.const_mul (2 * √u)
      convert h using 1; ring) (by fun_prop) cg
  simp only [Function.comp_def, zero_div, sin_zero, mul_zero, sin_pi_div_two, mul_one] at sub
  rw [sub, intervalIntegral.integral_of_le (by positivity)]
  have i := (gP_int hu).1
  have un : Set.Ioc (0 : ℝ) (2 * √u) ∪ Set.Ioi (2 * √u) = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by positivity)
  rw [← un, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i.mono_set (by rw [← un]; exact Set.subset_union_left)) (i.mono_set (by rw [← un]; exact Set.subset_union_right))]
  have neg : ∫ h in Set.Ioi (2 * √u), gP u h ≤ 0 := setIntegral_nonpos measurableSet_Ioi fun h (hh : 2 * √u < h) => by
    have h1 : 4 * u ≤ h ^ 2 := by have := pow_le_pow_left₀ (by positivity) hh.le 2; rw [mul_pow, r2] at this; linarith
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    have h2 : 1 / 2 ≤ h ^ 2 / (8 * u) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : 1 / 2 ≤ h ^ 4 / (32 * u ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    linarith
  linarith

/-- The target. -/
theorem mE_large {u : ℝ} (hu : 3 ≤ u) : k0 * √u - 0.126 / √u ≤ mE u := by
  have u0 : 0 < u := by linarith
  have r := sqrt_pos.2 u0
  have r2 : √u ^ 2 = u := sq_sqrt u0.le
  have h1 := mE_period u0.le
  have h2 := gP_period u0
  have h3 := (gP_int u0).2
  have h4 : 2 / √u * ∫ z in (0 : ℝ)..π, gP u (2 * √u * sin (z / 2)) * (√u * cos (z / 2)) ≤ ∫ z in (0 : ℝ)..π, (1 + cos z) * exp (-(u * (1 - cos z))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on pi_pos.le ?_ ?_ fun z hz => half_cos u0 hz.1 hz.2
    · exact (by unfold gP; fun_prop : Continuous fun z : ℝ => 2 / √u * (gP u (2 * √u * sin (z / 2)) * (√u * cos (z / 2)))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun z : ℝ => (1 + cos z) * exp (-(u * (1 - cos z)))).intervalIntegrable _ _
  have h5 : √u * (k0 * (1 - 1 / (8 * u) - 3 / (32 * u ^ 2))) ≤ mE u := by
    rw [← h3]
    refine le_trans ?_ h1
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / √u by positivity)).trans h4) (show 0 ≤ u / π by positivity)
    refine le_trans (le_of_eq ?_) a
    have : u / π * (2 / √u * ∫ h in Set.Ioi (0 : ℝ), gP u h) = u / √u * (2 / π * ∫ h in Set.Ioi (0 : ℝ), gP u h) := by ring
    rw [this]; congr 1; rw [eq_div_iff r.ne', ← sq, r2]
  refine le_trans ?_ h5
  have k := k0_lt
  have b : k0 * (1 / 8 + 3 / (32 * u)) ≤ 0.126 := by
    have : 3 / (32 * u) ≤ 1 / 32 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have := mul_le_mul k.le (add_le_add (le_refl (1 / 8 : ℝ)) this) (by positivity) (by norm_num)
    norm_num at this ⊢; linarith
  have e : √u * (k0 * (1 - 1 / (8 * u) - 3 / (32 * u ^ 2))) = k0 * √u - k0 * (1 / 8 + 3 / (32 * u)) / √u := by
    have : √u / u = 1 / √u := by rw [div_eq_div_iff u0.ne' r.ne', ← sq, r2, one_mul]
    have e2 : √u * (k0 * (1 - 1 / (8 * u) - 3 / (32 * u ^ 2))) = k0 * √u - k0 * (1 / 8 + 3 / (32 * u)) * (√u / u) := by field_simp; ring
    rw [e2, this]; ring
  rw [e]
  have := div_le_div_of_nonneg_right b r.le
  linarith
end
end Every.Nine
