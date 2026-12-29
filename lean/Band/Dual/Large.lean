import Band.Dual.LargePt
import Band.Dual.Norms.Moment

/-! # `Large`

Cauchy with the weight `x² e^(-l x²/2)`, `l = 1/r² - 1`, in place of Minkowski and Jensen; it gives the same constant. -/
namespace Every.Band.Dual.Lrg
open Real Finset Noise Every.Erasure OP MeasureTheory Every.Erasure.Wide
open Every.Need (hm pow_int)
open scoped Nat
noncomputable section
variable {n : ℕ} {r : ℝ} {v : Fin n → ℝ}

theorem cs_int {μ : Measure ℝ} {f w g : ℝ → ℝ} (hf : Integrable f μ) (hw : Integrable w μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ∀ t : ℝ, 2 * t * f x ≤ t ^ 2 * w x + g x) : (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, g x ∂μ := by
  have k : ∀ t : ℝ, 0 ≤ (∫ x, w x ∂μ) * (t * t) + -(2 * ∫ x, f x ∂μ) * t + ∫ x, g x ∂μ := fun t => by
    have h1 := integral_mono_ae (hf.const_mul (2 * t)) ((hw.const_mul (t ^ 2)).add hg) (h.mono fun x hx => hx t)
    rw [integral_const_mul] at h1
    have h2 : ∫ x, ((fun x => t ^ 2 * w x) + g) x ∂μ = t ^ 2 * (∫ x, w x ∂μ) + ∫ x, g x ∂μ := by
      rw [← integral_const_mul]; exact integral_add (hw.const_mul (t ^ 2)) hg
    rw [h2] at h1; linarith
  have := discrim_le_zero k; unfold discrim at this; linarith

theorem dT_eq (hv : ∑ i, v i ^ 2 = 1) (S : Finset (Fin n)) (x : ℝ) :
    dT v S x = exp (-(x ^ 2 / 2)) * (x ^ S.card * (∏ i ∈ S, v i) * (GX 1 v S ∅ x - 1)) := by
  have h := fc_prod (p := 1) one_pos (s := x) v hv S ∅
  rw [one_div_one] at h
  have a1 : ten univ (fun i => cos (x * v i)) (fun i => sin (x * v i)) S = ∏ i, fc 1 x v S ∅ i := prod_congr rfl fun i _ => by
    simp only [fc, sqrt_one, div_one, one_mul, notMem_empty, ite_false]; split_ifs <;> ring
  have a2 : ten univ (fun i => exp (-((x * v i) ^ 2 / 2))) (fun i => x * v i * exp (-((x * v i) ^ 2 / 2))) S = exp (-(x ^ 2 / 2)) * (x ^ S.card * ∏ i ∈ S, v i) := by
    have e1 : exp (-(x ^ 2 / 2)) = ∏ i, exp (-((x * v i) ^ 2 / 2)) := by
      rw [← exp_sum]; congr 1; rw [sum_neg_distrib, ← sum_div]; congr 2
      rw [← mul_one (x ^ 2), ← hv, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e2 : x ^ S.card * ∏ i ∈ S, v i = ∏ i, if i ∈ S then x * v i else 1 := by rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
    rw [e1, e2, ← prod_mul_distrib, ten]; exact prod_congr rfl fun i _ => by split_ifs <;> ring
  rw [dT, a1, a2, h]; ring

theorem dT_cont (v : Fin n → ℝ) (S : Finset (Fin n)) : Continuous (dT v S) := by
  have e : dT v S = fun x => (∏ j, if j ∈ S then sin (x * v j) else cos (x * v j)) -
      ∏ j, if j ∈ S then x * v j * exp (-((x * v j) ^ 2 / 2)) else exp (-((x * v j) ^ 2 / 2)) := rfl
  rw [e]
  have c1 : ∀ j, Continuous fun x : ℝ => if j ∈ S then sin (x * v j) else cos (x * v j) := fun j => by
    by_cases h : j ∈ S <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have c2 : ∀ j, Continuous fun x : ℝ => if j ∈ S then x * v j * exp (-((x * v j) ^ 2 / 2)) else exp (-((x * v j) ^ 2 / 2)) := fun j => by
    by_cases h : j ∈ S <;> simp only [h, ite_true, ite_false] <;> fun_prop
  fun_prop

theorem odd_ho (r : ℝ) (v : Fin n → ℝ) (x : Cube n) : ho r v (opp x) = -ho r v x := by
  rw [ho, ho, hz, hz, lin_opp, show psi (ell r) (-lin v x) = -psi (ell r) (lin v x) by simp only [psi, mul_neg, sin_neg, neg_div]; rw [integral_neg, mul_neg], neg_div]

/-- `l = 1/r² - 1`. -/
theorem l_facts (h0 : 0 < r) (h1 : r < 1) : 0 < ell r ∧ 1 / ell r = (r * uz r) ^ 2 ∧ 1 / √(ell r) = r * uz r ∧ 0 < uz r := by
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  have hu : 0 < uz r := by unfold uz; positivity
  have e : ell r = (1 - r ^ 2) / r ^ 2 := by rw [ell]; field_simp
  have e1 : 1 / ell r = (r * uz r) ^ 2 := by rw [e, mul_pow, uz, div_pow, sq_sqrt h2.le]; field_simp
  exact ⟨by rw [e]; positivity, e1, by rw [← sqrt_sq (show 0 ≤ r * uz r by positivity), ← e1, sqrt_div zero_le_one, sqrt_one], hu⟩

/-- The error as an integral of `dT`. -/
theorem eo_int (hv : ∑ i, v i ^ 2 = 1) (h0 : 0 < r) (h1 : r < 1) {S : Finset (Fin n)} (hS : Odd S.card) (hi : IntegrableOn (fun x => exp (-(ell r * x ^ 2 / 2)) * (dT v S x / x)) (Set.Ioi 0)) :
    eo r v S = (-1) ^ ((S.card - 1) / 2) * (Ko / r) * ∫ x in Set.Ioi (0 : ℝ), exp (-(ell r * x ^ 2 / 2)) * (dT v S x / x) := by
  obtain ⟨m, hm⟩ := hS
  have hk : S.card - 1 = 2 * m := by omega
  have hc := (coef n v r S ∅ hv h0 h1 ⟨m, hm⟩ (disjoint_empty_right S)).1
  have g := single (z := r) (q := 0) h0 (by simp) m
  have gv : Ko * (gz r 0 m / Ko) = k0 * r ^ (2 * m) * ((2 * m - 1)‼ : ℕ) := by
    have := Ko_pos.ne'
    rw [gz, zero_mul, sub_zero, sqrt_one, div_one, div_one, ← pow_mul]; field_simp
  set P := ∏ i ∈ S, v i with hP
  have hG : Wide.HI (fun x => P * (x ^ (2 * m) * exp (0 * x ^ 2 / 2) * (1 / r * exp (-x ^ 2 / (2 * r ^ 2))))) (P * (gz r 0 m / Ko)) := g.mul P
  have ex2 : ∀ x : ℝ, exp (-x ^ 2 / (2 * r ^ 2)) = exp (-(ell r * x ^ 2 / 2)) * exp (-(x ^ 2 / 2)) := fun x => by
    rw [← exp_add]; congr 1; rw [ell]; field_simp; ring
  have pt : ∀ x ∈ Set.Ioi (0 : ℝ), P * (1 / r * exp (-x ^ 2 / (2 * r ^ 2)) * x ^ (S.card - 1) * GX 1 v S ∅ x) =
      1 / r * (exp (-(ell r * x ^ 2 / 2)) * (dT v S x / x)) + P * (x ^ (2 * m) * exp (0 * x ^ 2 / 2) * (1 / r * exp (-x ^ 2 / (2 * r ^ 2)))) := fun x hx => by
    have x0 : x ≠ 0 := (show 0 < x from hx).ne'
    rw [dT_eq hv, hm, show 2 * m + 1 - 1 = 2 * m by omega, pow_succ x (2 * m), ex2, ← hP]; simp only [zero_mul, zero_div, exp_zero]; field_simp; ring
  have I1 : P * ∫ x in Set.Ioi (0 : ℝ), 1 / r * exp (-x ^ 2 / (2 * r ^ 2)) * x ^ (S.card - 1) * GX 1 v S ∅ x =
      1 / r * (∫ x in Set.Ioi (0 : ℝ), exp (-(ell r * x ^ 2 / 2)) * (dT v S x / x)) + P * (gz r 0 m / Ko) := by
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi pt, ← hG.2, ← integral_const_mul]
    exact integral_add (hi.const_mul (1 / r)) hG.1
  rw [eo, hc, cof, Hr, ite_eq_left ⟨m, hm⟩, ← hP, show S.card - 2 = 2 * m - 1 by omega, hk]
  rw [hk] at I1
  linear_combination ((-1) ^ (2 * m / 2) * Ko) * I1 + ((-1) ^ (2 * m / 2) * P) * gv

theorem large : Large := by
  intro n v r C hD _ hv
  obtain ⟨hv1, hB⟩ := hv
  have h0 : 0 < r := by linarith [hD.lo]
  have h1 : r < 1 := by linarith [hD.hi]
  obtain ⟨l0, l1, l2, hu⟩ := l_facts h0 h1
  set B := B4 v with hBd
  have B0 : 0 ≤ B := B4_nonneg v
  have hD6 : D6 v ≤ √C * B := by
    rw [D6, hBd, B4, mul_sum]; refine sum_le_sum fun i _ => ?_
    have h1 : v i ^ 4 ≤ C := (single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)).trans hB
    have h2 : v i ^ 2 ≤ √C := le_sqrt_of_sq_le (by rw [← pow_mul]; exact h1)
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ v i ^ 4 by positivity)]
  have D0 : 0 ≤ D6 v := sum_nonneg fun _ _ => by positivity
  set l := ell r with hl
  set ν := volume.restrict (Set.Ioi (0 : ℝ)) with hν
  have i2 : Integrable (fun x : ℝ => x ^ 2 * exp (-(l * x ^ 2 / 2))) ν := pow_int l0 2
  have i4 : Integrable (fun x : ℝ => x ^ 4 * exp (-(l * x ^ 2 / 2))) ν := pow_int l0 4
  set M : ℝ → ℝ := fun x => D6 v / 9 * (x ^ 2 * exp (-(l * x ^ 2 / 2))) + B ^ 2 / 9 * (x ^ 4 * exp (-(l * x ^ 2 / 2))) with hM
  have iM : Integrable M ν := (i2.const_mul _).add (i4.const_mul _)
  set g : Finset (Fin n) → ℝ → ℝ := fun S x => exp (-(l * x ^ 2 / 2)) * (dT v S x ^ 2 / x ^ 4) with hg
  have ae0 : ∀ᵐ x ∂ν, 0 < x := (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => hx)
  have g0 : ∀ S x, 0 ≤ g S x := fun S x => mul_nonneg (exp_pos _).le (by positivity)
  have gM : ∀ x, 0 < x → ∑ S : Finset (Fin n), g S x ≤ M x := fun x hx => by
    simp only [hg]; rw [← mul_sum, ← sum_div]
    have h := div_le_div_of_nonneg_right (dT_sum v x) (show 0 ≤ x ^ 4 by positivity)
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq ?_)
    simp only [hM, D6, hBd, B4]; field_simp
  have ig : ∀ S, Integrable (g S) ν := fun S => by
    have hc := dT_cont v S
    refine iM.mono' (by have := hc.measurable; simp only [hg]; fun_prop : Measurable (g S)).aestronglyMeasurable (ae0.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 S x)]
    exact (single_le_sum (f := fun S => g S x) (fun S _ => g0 S x) (mem_univ S)).trans (gM x hx)
  have pw : ∀ S, ∀ x : ℝ, 0 < x → ∀ t : ℝ, 2 * t * (exp (-(l * x ^ 2 / 2)) * (dT v S x / x)) ≤ t ^ 2 * (x ^ 2 * exp (-(l * x ^ 2 / 2))) + g S x := fun S x hx t => by
    have e : t ^ 2 * (x ^ 2 * exp (-(l * x ^ 2 / 2))) + g S x - 2 * t * (exp (-(l * x ^ 2 / 2)) * (dT v S x / x)) = exp (-(l * x ^ 2 / 2)) * (t * x - dT v S x / x ^ 2) ^ 2 := by
      simp only [hg]; field_simp; ring
    linarith [mul_nonneg (exp_pos (-(l * x ^ 2 / 2))).le (sq_nonneg (t * x - dT v S x / x ^ 2))]
  have iφ : ∀ S, Integrable (fun x => exp (-(l * x ^ 2 / 2)) * (dT v S x / x)) ν := fun S => by
    have hc := dT_cont v S
    refine (i2.add (ig S)).mono' (by have := hc.measurable; fun_prop : Measurable _).aestronglyMeasurable (ae0.mono fun x hx => ?_)
    have a1 := pw S x hx 1; have a2 := pw S x hx (-1)
    have a3 := g0 S x
    have a4 : 0 ≤ x ^ 2 * exp (-(l * x ^ 2 / 2)) := by positivity
    rw [Real.norm_eq_abs, Pi.add_apply]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have key : ∀ S : Finset (Fin n), eo r v S ^ 2 ≤ (Ko / r) ^ 2 * (hm l 2 * ∫ x, g S x ∂ν) := fun S => by
    have hm0 : 0 ≤ hm l 2 * ∫ x, g S x ∂ν := mul_nonneg (Every.Need.hm_nonneg l 2) (integral_nonneg (g0 S))
    rcases Nat.even_or_odd S.card with h | h
    · rw [eo, coeff_odd (odd_ho r v) h, Hr, ite_eq_right (Nat.not_odd_iff_even.2 h)]
      norm_num; positivity
    · have c := cs_int (iφ S) i2 (ig S) (ae0.mono fun x hx => pw S x hx)
      rw [eo_int hv1 h0 h1 h (iφ S), mul_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left c (sq_nonneg _)
  have sumg : ∑ S : Finset (Fin n), ∫ x, g S x ∂ν ≤ D6 v / 9 * hm l 2 + B ^ 2 / 9 * hm l 4 := by
    rw [← integral_finsetSum _ fun S _ => ig S]
    refine (integral_mono_ae (integrable_finsetSum _ fun S _ => ig S) iM (ae0.mono fun x hx => gM x hx)).trans (le_of_eq ?_)
    simp only [hM]; rw [integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul]; rfl
  have m2 : hm l 2 = √(π / 2) * (r * uz r) ^ 3 := by
    have h : hm l 2 = √(π / 2) / √l * (1 / l) ^ 1 * ((1 : ℕ) : ℝ) := hm_even l0 1
    rw [h, div_eq_mul_one_div _ √l, l2, l1]; push_cast; ring
  have m4 : hm l 4 = 3 * √(π / 2) * (r * uz r) ^ 5 := by
    have h : hm l 4 = √(π / 2) / √l * (1 / l) ^ 2 * ((3 : ℕ) : ℝ) := hm_even l0 2
    rw [h, div_eq_mul_one_div _ √l, l2, l1]; push_cast; ring
  have hq : √(π / 2) ^ 2 = π / 2 := sq_sqrt (by positivity)
  have hs : √(√C + 3 * C * r ^ 2 * uz r ^ 2) ^ 2 = √C + 3 * C * r ^ 2 * uz r ^ 2 := sq_sqrt (by have := hD.pos; positivity)
  have hk : k0 ^ 2 = 2 / π := sq_sqrt (by positivity)
  calc _ ≤ ∑ S : Finset (Fin n), eo r v S ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ S : Finset (Fin n), (Ko / r) ^ 2 * (hm l 2 * ∫ x, g S x ∂ν) := sum_le_sum fun S _ => key S
    _ = (Ko / r) ^ 2 * (hm l 2 * ∑ S : Finset (Fin n), ∫ x, g S x ∂ν) := by rw [mul_sum, mul_sum]
    _ ≤ (Ko / r) ^ 2 * (hm l 2 * (D6 v / 9 * hm l 2 + B ^ 2 / 9 * hm l 4)) := by have := Every.Need.hm_nonneg l 2; gcongr
    _ = k0 ^ 2 * r ^ 4 * uz r ^ 6 / 9 * (D6 v + 3 * r ^ 2 * uz r ^ 2 * (B * B)) := by
      rw [m2, m4, hk, Ko]
      have e : ∀ q : ℝ, q ^ 2 = π / 2 → (2 / π / r) ^ 2 * (q * (r * uz r) ^ 3 * (D6 v / 9 * (q * (r * uz r) ^ 3) + B ^ 2 / 9 * (3 * q * (r * uz r) ^ 5))) =
          2 / π * r ^ 4 * uz r ^ 6 / 9 * (D6 v + 3 * r ^ 2 * uz r ^ 2 * (B * B)) := fun q hq => by
        have e1 : (2 / π / r) ^ 2 * (q * (r * uz r) ^ 3 * (D6 v / 9 * (q * (r * uz r) ^ 3) + B ^ 2 / 9 * (3 * q * (r * uz r) ^ 5))) =
          (2 / π / r) ^ 2 * q ^ 2 * (r * uz r) ^ 6 / 9 * (D6 v + 3 * r ^ 2 * uz r ^ 2 * (B * B)) := by ring
        rw [e1, hq]; field_simp
      exact e _ hq
    _ ≤ k0 ^ 2 * r ^ 4 * uz r ^ 6 / 9 * (√C * B + 3 * r ^ 2 * uz r ^ 2 * (C * B)) := by gcongr
    _ = _ := by rw [nL, mul_pow, hs]; ring
end
end Every.Band.Dual.Lrg

theorem Every.Band.Dual.large : Every.Band.Dual.Large := Every.Band.Dual.Lrg.large
