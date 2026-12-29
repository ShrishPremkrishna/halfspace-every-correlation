import Band.Last
import Cube.QFun
import Common.Gauss

/-! # The scalar test of `Fifteen`: positive through 5, small loss beyond -/
namespace Every.Band
open Real Finset Noise Every.Erasure MeasureTheory
noncomputable section
variable {n : ℕ} {l r : ℝ}

/-- `ψ` as the normal integral of `Cube/QFun`. -/
theorem psi_Q1 (hl : 0 < l) (y : ℝ) : psi l y = Q1 (y / √l) := by
  have hs : 0 < √l := sqrt_pos.2 hl
  have h := integral_comp_mul_left_Ioi (fun t => sin (t * (y / √l)) / t * exp (-t ^ 2 / 2)) 0 hs
  rw [mul_zero] at h
  rw [psi, Q1]; congr 1
  rw [smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hs.ne', ← integral_const_mul] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : t ≠ 0 := (show 0 < t from ht).ne'
  rw [show √l * t * (y / √l) = t * y by field_simp, show -(√l * t) ^ 2 / 2 = -(l * t ^ 2 / 2) by rw [mul_pow, sq_sqrt hl.le]; ring]
  field_simp

/-- `κσu - ψ(u)` -/
def hh (s u : ℝ) : ℝ := k0 * s * u - Q1 (s * u)

theorem hh_deriv (s u : ℝ) : HasDerivAt (hh s) (k0 * s * (1 - exp (-(s * u) ^ 2 / 2))) u := by
  have h1 : HasDerivAt (fun u => s * u) s u := by simpa using (hasDerivAt_id u).const_mul s
  have h2 : HasDerivAt (fun u => k0 * s * u) (k0 * s) u := by simpa using (hasDerivAt_id u).const_mul (k0 * s)
  refine (h2.sub ((Q1_deriv (s * u)).comp u h1)).congr_deriv ?_
  ring

theorem hh_zero (s : ℝ) : hh s 0 = 0 := by simp [hh, Q1_zero]

theorem mono_ge {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; exact h x (le_of_lt hx)
  exact hm hx (hx.trans hxy) hxy

theorem hh_mono {s : ℝ} (hs : 0 ≤ s) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : hh s x ≤ hh s y :=
  mono_ge (hh_deriv s) (fun u _ => mul_nonneg (mul_nonneg k0_pos.le hs) (by
    have : exp (-(s * u) ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (s * u)])
    linarith)) hx hxy

/-- `3 h - u h' ≥ 0`. -/
theorem hh_three {s : ℝ} (hs : 0 ≤ s) {u : ℝ} (hu : 0 ≤ u) : u * (k0 * s * (1 - exp (-(s * u) ^ 2 / 2))) ≤ 3 * hh s u := by
  have he : ∀ u, HasDerivAt (fun u => exp (-(s * u) ^ 2 / 2)) (-(s ^ 2 * u) * exp (-(s * u) ^ 2 / 2)) u := fun u => by
    have h1 : HasDerivAt (fun u => s * u) s u := by simpa using (hasDerivAt_id u).const_mul s
    refine ((((h1.pow 2).neg).div_const 2).exp).congr_deriv ?_
    simp; ring
  have h := mono_ge (f := fun u => 3 * hh s u - u * (k0 * s * (1 - exp (-(s * u) ^ 2 / 2)))) (fun u =>
    ((hh_deriv s u).const_mul 3).sub ((hasDerivAt_id' u).mul (((he u).const_sub 1).const_mul (k0 * s)))) (fun u hu => ?_) le_rfl hu
  · simp only [hh_zero, mul_zero, zero_mul, sub_zero] at h; linarith
  · set w := (s * u) ^ 2 / 2
    have hw : 0 ≤ w := by positivity
    have e1 : -(s * u) ^ 2 / 2 = -w := by simp only [w]; ring
    rw [e1]
    have h2 : (1 + w) * exp (-w) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith [add_one_le_exp w]
    have h3 : 0 ≤ 2 * (k0 * s) * (1 - (1 + w) * exp (-w)) := mul_nonneg (mul_nonneg two_pos.le (mul_nonneg k0_pos.le hs)) (by linarith)
    refine h3.trans_eq ?_
    simp only [w]; ring

/-- `h(u)/u^3` decreases. -/
theorem hh_cube {s : ℝ} (hs : 0 ≤ s) {u w : ℝ} (hu : 0 < u) (h : u ≤ w) : u ^ 3 * hh s w ≤ w ^ 3 * hh s u := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => hh s x / x ^ 3) ((x * (k0 * s * (1 - exp (-(s * x) ^ 2 / 2))) - 3 * hh s x) / x ^ 4) x := fun x hx => by
    refine ((hh_deriv s x).div (hasDerivAt_pow 3 x) (by positivity)).congr_deriv ?_
    field_simp; push_cast; ring
  have hm : AntitoneOn (fun x => hh s x / x ^ 3) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' : 0 < x := interior_subset hx
    rw [(hd x hx').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hh_three hs hx'.le]) (by positivity)
  have hw := hu.trans_le h
  have := hm hu hw h
  simp only at this
  rwa [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm (hh s u)] at this

theorem Q1_le_one {s : ℝ} (hs : 0 ≤ s) : Q1 s ≤ 1 := by
  have h2 : Q1 s = k0 * ∫ t in (0 : ℝ)..s, exp (-t ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Q1_deriv x) (Continuous.intervalIntegrable (by fun_prop) _ _), Q1_zero, sub_zero]
  rw [h2, intervalIntegral.integral_of_le hs]
  have h3 : ∫ t in Set.Ioc 0 s, exp (-t ^ 2 / 2) ≤ √(π / 2) := by
    rw [← gauss_int_Ioi]
    exact setIntegral_mono_set gauss_integrable.integrableOn (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun _ h => Set.Ioc_subset_Ioi_self h)
  refine (mul_le_mul_of_nonneg_left h3 k0_pos.le).trans_eq ?_
  exact Every.Need.roots

/-- The scalar test, `c = 2ℓ/r`, `d = bκ/3`: what the pairing with a function bounded by one loses. -/
theorem scalar (h0 : 0 < r) (h1 : r < 1) {c d f : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h5 : 125 * d ≤ c * (5 * (k0 * sig r) - 1)) (hf : |f| ≤ 1) (u : ℝ) :
    f * (c * (k0 * sig r * u - psi (ell r) u) - d * u ^ 3) ≤ c * chi r u - d * |u| ^ 3 + 2 * d * max 0 (|u| ^ 3 - 125) := by
  obtain ⟨hl, hs⟩ := ell_eq h0 h1
  have gp := sig_pos h0 h1
  have eq : ∀ u, k0 * sig r * u - psi (ell r) u = hh (sig r) u := fun u => by
    rw [psi_Q1 hl, hs, hh]; congr 2; field_simp
  have key : ∀ u, 0 ≤ u → |c * hh (sig r) u - d * u ^ 3| ≤ c * hh (sig r) u - d * u ^ 3 + 2 * d * max 0 (u ^ 3 - 125) := fun u hu => by
    have h5' : 125 * d ≤ c * hh (sig r) 5 := h5.trans (mul_le_mul_of_nonneg_left (by unfold hh; linarith [Q1_le_one (show 0 ≤ sig r * 5 by positivity)]) hc)
    have mx := le_max_left 0 (u ^ 3 - 125)
    have mx' := le_max_right 0 (u ^ 3 - 125)
    have dm := mul_nonneg hd mx
    rcases le_total u 5 with h | h
    · have : 0 ≤ c * hh (sig r) u - d * u ^ 3 := by
        rcases hu.eq_or_lt with h' | h'
        · rw [← h', hh_zero]; simp
        · have := mul_le_mul_of_nonneg_left (hh_cube gp.le h' h) hc
          have := mul_le_mul_of_nonneg_left h5' (show 0 ≤ u ^ 3 by positivity)
          linarith
      rw [abs_of_nonneg this]; linarith
    · have h2 := mul_le_mul_of_nonneg_left (hh_mono gp.le (by norm_num : (0 : ℝ) ≤ 5) h) hc
      have h3 := mul_le_mul_of_nonneg_left mx' hd
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hx : hh (sig r) |u| = chi r u := by
    have h2 := chi_eq h0 h1 |u|
    rw [eq, abs_of_nonneg (by have := hh_mono gp.le le_rfl (abs_nonneg u); rwa [hh_zero] at this)] at h2
    rw [h2, chi, chi, abs_abs]
    rcases abs_choice u with h | h <;> rw [h]
    rw [psi_neg, abs_neg]
  have h3 := key |u| (abs_nonneg u)
  rw [hx] at h3
  refine le_trans ?_ h3
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hf).trans_eq ?_
  rw [eq, ← hx]
  rcases abs_choice u with h | h <;> rw [h]
  rw [← abs_neg, show hh (sig r) (-u) = -hh (sig r) u by rw [← eq, ← eq, psi_neg]; ring]
  congr 1; ring

/-! ## The tail beyond 5 -/

theorem Ex_cosh (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) (s : ℝ) : (Ex fun x => cosh (s * lin v x)) ≤ exp (s ^ 2 / 2) := by
  have h : ∀ s, (Ex fun x => exp (s * lin v x)) = ∏ i, cosh (s * v i) := fun s => by
    have := Ex_prod fun i b => exp (s * v i * sg b)
    simp only [sg, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg] at this
    rw [show ∏ i, cosh (s * v i) = ∏ i, (exp (s * v i) + exp (-(s * v i))) / 2 from prod_congr rfl fun i _ => cosh_eq _, ← this]
    refine Ex_congr fun x => ?_
    rw [← exp_sum, lin, mul_sum]; congr 1
    exact sum_congr rfl fun i _ => by rw [sg]; split_ifs <;> ring
  have e : (Ex fun x => cosh (s * lin v x)) = ∏ i, cosh (s * v i) := by
    have : ∀ x, cosh (s * lin v x) = 1 / 2 * exp (s * lin v x) + 1 / 2 * exp (-s * lin v x) := fun x => by rw [cosh_eq]; ring_nf
    rw [Ex_congr this, Ex_add, Ex_mul_left, Ex_mul_left, h, h]
    simp only [neg_mul, cosh_neg]; ring
  rw [e]
  refine (prod_le_prod₀ (fun i _ => (cosh_pos _).le) fun i _ => cosh_le_exp_half_sq (s * v i)).trans_eq ?_
  rw [← exp_sum]; congr 1
  simp only [mul_pow, mul_div_right_comm]; rw [← mul_sum, hv, mul_one]

theorem tail_five (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) : (Ex fun x => max 0 (|lin v x| ^ 3 - 125)) ≤ 6 * (5 + 1 / 5) * exp (-(25 / 2)) := by
  have hi : ∀ u : ℝ, IntegrableOn (fun s => 6 * (s ^ 2 * cosh (u * s) * exp (-(2 * s ^ 2 / 2)))) (Set.Ioi 5) := fun u =>
    ((Every.Need.ch_int two_pos u 2).mono_set (Set.Ioi_subset_Ioi (by norm_num))).const_mul 6
  have hp : ∀ u : ℝ, max 0 (|u| ^ 3 - 125) ≤ ∫ s in Set.Ioi (5 : ℝ), 6 * (s ^ 2 * cosh (u * s) * exp (-(2 * s ^ 2 / 2))) := fun u => by
    have n0 : ∀ s : ℝ, 0 ≤ 6 * (s ^ 2 * cosh (u * s) * exp (-(2 * s ^ 2 / 2))) := fun s => by have := cosh_pos (u * s); positivity
    refine max_le (setIntegral_nonneg measurableSet_Ioi fun s _ => n0 s) ?_
    rcases le_total |u| 5 with h | h
    · refine le_trans ?_ (setIntegral_nonneg measurableSet_Ioi fun s _ => n0 s)
      have := pow_le_pow_left₀ (abs_nonneg u) h 3; linarith
    · have e : |u| ^ 3 - 125 = ∫ s in Set.Ioc (5 : ℝ) |u|, 3 * s ^ 2 := by
        rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
      rw [e]
      refine le_trans ?_ (setIntegral_mono_set (s := Set.Ioc 5 |u|) (hi u) (ae_of_all _ n0) (ae_of_all _ fun _ h => Set.Ioc_subset_Ioi_self h))
      refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop)) ((hi u).mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs => ?_
      have s0 : 0 < s := by linarith [hs.1]
      have h1 : 1 ≤ exp (|u| * s) * exp (-(2 * s ^ 2 / 2)) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith [hs.2])
      have h2 : exp (|u| * s) ≤ 2 * cosh (u * s) := by
        rw [← cosh_abs, abs_mul, abs_of_pos s0, cosh_eq]; linarith [exp_pos (-(|u| * s))]
      have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-(2 * s ^ 2 / 2))).le
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans h3) (show 0 ≤ 3 * s ^ 2 by positivity)]
  have e1 : (Ex fun x => ∫ s in Set.Ioi (5 : ℝ), 6 * (s ^ 2 * cosh (lin v x * s) * exp (-(2 * s ^ 2 / 2)))) =
      ∫ s in Set.Ioi (5 : ℝ), Ex fun x => 6 * (s ^ 2 * cosh (lin v x * s) * exp (-(2 * s ^ 2 / 2))) := by
    simp only [Ex]; rw [integral_div, integral_finsetSum _ fun x _ => hi (lin v x)]
  refine (Ex_mono fun x => hp (lin v x)).trans ?_
  rw [e1]
  have hT := OP.TI_integrable 2 (c := 1 / 2) (L := 5) (by norm_num)
  have h4 : (∫ s in Set.Ioi (5 : ℝ), Ex fun x => 6 * (s ^ 2 * cosh (lin v x * s) * exp (-(2 * s ^ 2 / 2)))) ≤ ∫ s in Set.Ioi (5 : ℝ), 6 * (s ^ 2 * exp (-(1 / 2 * s ^ 2))) := by
    refine setIntegral_mono_on ?_ (hT.const_mul 6) measurableSet_Ioi fun s _ => ?_
    · simp only [Ex]; exact (integrable_finsetSum _ fun x _ => hi (lin v x)).div_const _
    · have h := Ex_cosh v hv s
      have e2 : ∀ x, 6 * (s ^ 2 * cosh (lin v x * s) * exp (-(2 * s ^ 2 / 2))) = 6 * s ^ 2 * exp (-(2 * s ^ 2 / 2)) * cosh (s * lin v x) := fun x => by rw [mul_comm s]; ring
      rw [Ex_congr e2, Ex_mul_left]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      rw [mul_assoc, mul_assoc, ← exp_add]; congr 3; ring
  refine h4.trans ?_
  rw [integral_const_mul]
  have h5 := OP.TI_step 0 (c := 1 / 2) (by norm_num) 5
  have h6 := OP.TI_succ 0 (c := 1 / 2) (L := 5) (by norm_num) (by norm_num)
  rw [OP.TI_one (by norm_num)] at h6
  norm_num at h5 h6
  change 6 * OP.TI 2 (1 / 2) 5 ≤ _
  norm_num
  linarith

end
end Every.Band
