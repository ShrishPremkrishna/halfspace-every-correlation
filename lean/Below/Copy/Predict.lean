import Below.Copy.Square
import Band.Dual.Norms.Coef
import Band.Dual.Norms.Mink
import Band.Fifteen.Factor3
import Band.Mask.Char

/-! # The truncated predictor `V⁰`, its tail, and the mean of the majorant -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual OP Wide MeasureTheory
open scoped Nat
noncomputable section
variable {n : ℕ} {m : ℝ → ℝ} {T : ℝ}

/-! ## `V⁰ = (1 + e) H` -/

theorem coeff_sinU (v : Fin n → ℝ) (S : Finset (Fin n)) (hS : Odd S.card) (t : ℝ) :
    coeff (fun x => sin (t * lin v x)) S = (-1) ^ ((S.card - 1) / 2) * ((∏ i ∈ S, sin (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i)) := by
  rw [Every.Need.coeff_sin, im_odd hS]; rfl

theorem V0_eq (m : ℝ → ℝ) (T R : ℝ) (v : Fin n → ℝ) {S : Finset (Fin n)} (hS : Odd S.card) : V0 m T R v S = Hr v S * Ev m T R v S := by
  have h4 : (((S.card - 2)‼ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have e : ∫ t in Set.Ioc (0 : ℝ) R, m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t) =
      ((-1) ^ ((S.card - 1) / 2) * ∏ i ∈ S, v i) * ∫ t in Set.Ioc (0 : ℝ) R, m (t / T) * (t ^ (S.card - 1) * ((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have t0 : t ≠ 0 := ht.1.ne'
    have h1 : ∏ i ∈ S, sin (t * v i) = t ^ S.card * (∏ i ∈ S, v i) * ∏ i ∈ S, sinc (t * v i) := by
      rw [← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => (mul_sinc _).symm
    have h2 : t ^ S.card = t ^ (S.card - 1) * t := by rw [← pow_succ]; congr 1; have := hS.pos; omega
    rw [coeff_sinU v S hS, h1, h2]; field_simp
  rw [V0, e, Hr, ite_eq_left hS, Ev, ← Every.k0_sq]; field_simp

theorem V0_even (m : ℝ → ℝ) (T R : ℝ) (v : Fin n → ℝ) {S : Finset (Fin n)} (hS : Even S.card) : V0 m T R v S = 0 ∧ VM m T v S = 0 := by
  have e : ∀ t : ℝ, coeff (fun x => sin (t * lin v x)) S = 0 := fun t =>
    coeff_odd (fun x => by rw [lin_opp, mul_neg, sin_neg]) hS
  constructor
  · rw [V0]; simp [e]
  · rw [VM]; simp [e]

theorem V0_all (m : ℝ → ℝ) (T R : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : V0 m T R v S = (1 + (Ev m T R v S - 1)) * Hr v S := by
  rcases Nat.even_or_odd S.card with h | h
  · rw [(V0_even m T R v h).1, Hr, ite_eq_right (Nat.not_odd_iff_even.2 h), mul_zero]
  · rw [V0_eq m T R v h]; ring

/-- The Gaussian form of the integrand: `∏ sinc ∏ cos = e^(-t²/2) C_S (t²)`. -/
theorem prod_gauss {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (S : Finset (Fin n)) (t : ℝ) :
    (∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i) = exp (-t ^ 2 / 2) * ((∏ i ∈ S, Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2)) := by
  have a1 : ∀ i, √(1 * (v i ^ 2 * t ^ 2)) = |t * v i| := fun i => by rw [one_mul, ← mul_pow, sqrt_sq_eq_abs, mul_comm]
  have a2 : ∀ i, sinc |t * v i| = sinc (t * v i) := fun i => by rcases abs_choice (t * v i) with h | h <;> rw [h]; exact sinc_neg _
  have b1 : ∏ i ∈ S, Tl 1 (v i ^ 2 * t ^ 2) = (∏ i ∈ S, exp (v i ^ 2 * t ^ 2 / 2)) * ∏ i ∈ S, sinc (t * v i) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by rw [Tl, a1, a2]
  have b2 : ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) = (∏ i ∈ univ \ S, exp (v i ^ 2 * t ^ 2 / 2)) * ∏ i ∈ univ \ S, cos (t * v i) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by rw [Fl, a1, cos_abs]; ring
  have b3 : (∏ i ∈ S, exp (v i ^ 2 * t ^ 2 / 2)) * ∏ i ∈ univ \ S, exp (v i ^ 2 * t ^ 2 / 2) = exp (t ^ 2 / 2) := by
    rw [mul_comm, prod_sdiff (subset_univ S), ← exp_sum]; congr 1; rw [← sum_div, ← sum_mul, hv, one_mul]
  have b4 : exp (-t ^ 2 / 2) * exp (t ^ 2 / 2) = 1 := by rw [← exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, exp_zero]
  rw [b1, b2]
  linear_combination -((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i)) * (exp (-t ^ 2 / 2) * b3 + b4)

/-! ## The tail `V - V⁰` in all the degrees -/

/-- The coefficients of `sin (t U)` with the weights `τ ^ |S|`. -/
theorem sin_energy {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (v : Fin n → ℝ) (t : ℝ) :
    ∑ S, τ ^ S.card * coeff (fun x => sin (t * lin v x)) S ^ 2 ≤ exp (-((1 - τ) * mus v t / 2)) ^ 2 := by
  have s2 : √τ ^ 2 = τ := sq_sqrt h0
  have s1 : |√τ| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_one.2 h1
  have h := stab_sq √τ (fun x => sin (t * lin v x))
  rw [s2, stab] at h
  rw [h]
  refine (Ex_mono fun x => ?_).trans (Ex_const _).le
  have c := char_le s1 v t x
  rw [s2] at c
  have c2 := pow_le_pow_left₀ (sqrt_nonneg _) c 2
  rw [sq_sqrt (by positivity)] at c2
  linarith [sq_nonneg (Noise.T √τ (fun y => cos (t * lin v y)) x)]

/-- The tail: `T_*² s²` of the paper is `τ⁻¹` times the right side at `τ = 1/2`. -/
theorem tail_norm (hm : Mult m) (hT : 0 < T) {R : ℝ} (hR : 0 < R) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (v : Fin n → ℝ) :
    ∑ S, τ ^ S.card * (VM m T v S - V0 m T R v S) ^ 2 ≤ (2 / π * ∫ t in Set.Ioi R, m (t / T) * (exp (-((1 - τ) * mus v t / 2)) / t)) ^ 2 := by
  have hc := hm.meas
  have sub : Set.Ioi R ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hR.le
  have e1 : ∀ S, VM m T v S - V0 m T R v S = 2 / π * ∫ t in Set.Ioi R, m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t) := fun S => by
    have hi := VM_int hm hT v S
    rw [VM, V0, ← Set.Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set sub)]; ring
  have hg : IntegrableOn (fun t => m (t / T) * (exp (-((1 - τ) * mus v t / 2)) / t)) (Set.Ioi R) := by
    have hcm := (gJ_cont τ v).measurable
    refine (((Jl_int hm hT τ v).mono_set sub).const_mul (1 / R)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    have ht : R < t := ht
    have t0 : 0 < t := hR.trans ht
    have g0 := hm.nn (t / T)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 1 / t ≤ 1 / R := one_div_le_one_div_of_le hR ht.le
    calc _ = 1 / t * (m (t / T) * exp (-((1 - τ) * mus v t / 2))) := by ring
      _ ≤ _ := by gcongr
  have k := Nrm.mink (μ := volume.restrict (Set.Ioi R)) univ (f := fun S t => √(τ ^ S.card) * (m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t)))
    (g := fun t => m (t / T) * (exp (-((1 - τ) * mus v t / 2)) / t)) (fun S _ => ((VM_int hm hT v S).mono_set sub).const_mul _) hg
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => mul_nonneg (hm.nn _) (div_nonneg (exp_pos _).le (hR.trans ht).le)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => by
      have h := mul_le_mul_of_nonneg_left (sin_energy h0 h1 v t) (sq_nonneg (m (t / T) / t))
      have e : ∀ S : Finset (Fin n), (√(τ ^ S.card) * (m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t))) ^ 2 = (m (t / T) / t) ^ 2 * (τ ^ S.card * coeff (fun x => sin (t * lin v x)) S ^ 2) := fun S => by
        rw [mul_pow, sq_sqrt (pow_nonneg h0 _)]; ring
      simp only [e]; rw [← mul_sum]; refine h.trans (le_of_eq (by ring))))
  have e2 : ∀ S : Finset (Fin n), τ ^ S.card * (VM m T v S - V0 m T R v S) ^ 2 = (2 / π) ^ 2 * (∫ t in Set.Ioi R, √(τ ^ S.card) * (m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t))) ^ 2 := fun S => by
    rw [e1, integral_const_mul, mul_pow, mul_pow, sq_sqrt (pow_nonneg h0 _)]; ring
  simp only [e2]; rw [← mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg _)

/-! ## The mean of the majorant -/

theorem exp_neg_four {w : ℝ} (hw : 0 ≤ w) : exp (-w) ≤ 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 := by
  have h := mono0 (f := fun w : ℝ => 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - exp (-w)) (f' := fun w => exp (-w) - (1 - w + w ^ 2 / 2 - w ^ 3 / 6)) (fun x => by
    refine ((((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_id x).neg.exp)).congr_deriv ?_
    simp only [Pi.neg_apply, id]; push_cast; ring) (by simp) (fun x hx => sub_nonneg.2 (exp_neg_low hx)) hw
  linarith

/-- One coordinate up to the first zero of the cosine. -/
theorem cos_low {x : ℝ} (hx : |x| ≤ π / 2) : exp (-x ^ 2 / 2) * (1 - (x ^ 4 / 12 + 0.035 * x ^ 6)) ≤ cos x := by
  have c0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hx).1], (abs_le.1 hx).2⟩
  have hc := cos_lower6 x
  have he := exp_neg_four (w := x ^ 2 / 2) (by positivity)
  rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring] at he
  obtain ⟨y, hy⟩ : ∃ y, y = x ^ 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have e4 : x ^ 4 = y ^ 2 := by rw [hy]; ring
  have e6 : x ^ 6 = y ^ 3 := by rw [hy]; ring
  rw [e4, e6, ← hy] at hc
  rw [← hy] at he
  rw [e4, e6, ← hy]
  rcases le_total (1 - (y ^ 2 / 12 + 0.035 * y ^ 3)) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h).trans c0
  · refine (mul_le_mul_of_nonneg_right he h).trans (le_trans ?_ hc)
    have q : 0 ≤ 7 / 76800 * (y ^ 2 - 59 / 21 * y + 8 / 25) ^ 2 + (0.00186 * (y - 2.5589) ^ 2 + 0.0005) := by positivity
    have := mul_nonneg (pow_nonneg y0 3) q
    have y3 := pow_nonneg y0 3
    norm_num at this ⊢; nlinarith only [this, y3, mul_nonneg y3 (sq_nonneg (y - 2))]

theorem prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ) (a0 : ∀ i ∈ s, 0 ≤ a i) (a1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h := ih (fun j hj => a0 j (mem_insert_of_mem hj)) fun j hj => a1 j (mem_insert_of_mem hj)
    have b0 := a0 i (mem_insert_self _ _)
    have b1 := a1 i (mem_insert_self _ _)
    have s0 : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj => a0 j (mem_insert_of_mem hj)
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 b1)
    nlinarith

theorem prod_low {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : ∀ i, |t * v i| ≤ π / 2) :
    exp (-t ^ 2 / 2) * (1 - (B4 v / 12 * t ^ 4 + 0.035 * (∑ i, v i ^ 6) * t ^ 6)) ≤ ∏ i, cos (t * v i) := by
  set a : Fin n → ℝ := fun i => (t * v i) ^ 4 / 12 + 0.035 * (t * v i) ^ 6 with ha
  have a0 : ∀ i, 0 ≤ a i := fun i => by rw [ha]; positivity
  have es : B4 v / 12 * t ^ 4 + 0.035 * (∑ i, v i ^ 6) * t ^ 6 = ∑ i, a i := by
    rw [ha, sum_add_distrib, B4, sum_div, sum_mul, mul_sum, sum_mul]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  have pr : 0 ≤ ∏ i, cos (t * v i) := prod_nonneg fun i _ => cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 (ht i)).1], (abs_le.1 (ht i)).2⟩
  rw [es]
  rcases le_total (1 - ∑ i, a i) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h).trans pr
  · have a1 : ∀ i, a i ≤ 1 := fun i => (single_le_sum (fun j _ => a0 j) (mem_univ i)).trans (by linarith)
    have eg : exp (-t ^ 2 / 2) = ∏ i, exp (-(t * v i) ^ 2 / 2) := by
      rw [← exp_sum]; congr 1
      have : ∀ i, -(t * v i) ^ 2 / 2 = -t ^ 2 / 2 * v i ^ 2 := fun i => by ring
      simp only [this]; rw [← mul_sum, hv, mul_one]
    calc _ ≤ exp (-t ^ 2 / 2) * ∏ i, (1 - a i) := mul_le_mul_of_nonneg_left (prod_one_sub univ a (fun i _ => a0 i) fun i _ => a1 i) (exp_pos _).le
      _ = ∏ i, exp (-(t * v i) ^ 2 / 2) * (1 - a i) := by rw [prod_mul_distrib, eg]
      _ ≤ _ := prod_le_prod₀ (fun i _ => mul_nonneg (exp_pos _).le (sub_nonneg.2 (a1 i))) fun i _ => cos_low (ht i)

theorem abs_prod_cos_le (v : Fin n → ℝ) (t : ℝ) : |∏ i, cos (t * v i)| ≤ exp (-(mus v t / 2)) := by
  refine abs_le_of_sq_le_sq ?_ (exp_pos _).le
  rw [← exp_natCast_mul, ← prod_pow]
  have e : ((2 : ℕ) : ℝ) * -(mus v t / 2) = ∑ i, -(sin (t * v i) ^ 2) := by rw [mus, sum_neg_distrib]; push_cast; ring
  rw [e, exp_sum]
  exact prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => by rw [cos_sq']; linarith [add_one_le_exp (-(sin (t * v i) ^ 2))]

/-- The mean: `m` any multiplier with `1 - m s ≤ c s²` (`c = π²/6` for `km`, that is `w²/24`), `L` with `|v_i| L ≤ π / 2`. -/
theorem EM_le (hm : Mult m) (hT : 0 < T) {c : ℝ} (hq : ∀ s, 0 < s → 1 - m s ≤ c * s ^ 2) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1)
    {L : ℝ} (hL : 0 < L) (hvL : ∀ i, |v i| * L ≤ π / 2) :
    EM m T v ≤ k0 * (1 + c / T ^ 2 + B4 v / 12 + 0.105 * ∑ i, v i ^ 6) + 2 / π * ∫ t in Set.Ioi L, m (t / T) * exp (-(mus v t / 2)) / t ^ 2 := by
  obtain ⟨g0, g2, g4⟩ := gauss_moments
  set D := ∑ i, v i ^ 6
  have hB : 0 ≤ B4 v := B4_nonneg v
  have hD : 0 ≤ D := sum_nonneg fun i _ => by positivity
  have hcm := hm.meas
  have i0 := EM_int hm hT v
  -- the Gaussian and the two corrections
  have i1 := gauss_ii 0
  have i2 := gauss_ii 2
  have i4 := gauss_ii 4
  have iG : IntegrableOn (fun t : ℝ => (1 - exp (-t ^ 2 / 2)) / t ^ 2) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul 2).integrableOn) (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    have ht : (0 : ℝ) < t := ht
    have t2 : 0 < t ^ 2 := by positivity
    have h1 : exp (-t ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h2 := add_one_le_exp (-t ^ 2 / 2)
    have h3 := exp_pos (-t ^ 2 / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) t2.le), ← div_eq_mul_inv, div_le_div_iff₀ t2 (by positivity)]
    nlinarith
  have eG : 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2 = k0 := k0_eq_int.symm
  have iT : IntegrableOn (fun t => m (t / T) * exp (-(mus v t / 2)) / t ^ 2) (Set.Ioi L) := by
    have hc := (mus_cont v).measurable
    have h := ((Jl_int hm hT 0 v).mono_set (Set.Ioi_subset_Ioi hL.le)).const_mul (1 / L ^ 2)
    refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    have ht : L < t := ht
    have t0 : 0 < t := hL.trans ht
    have g0 := hm.nn (t / T)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_zero, one_mul]
    have : 1 / t ^ 2 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (by positivity) (by gcongr)
    calc _ = 1 / t ^ 2 * (m (t / T) * exp (-(mus v t / 2))) := by ring
      _ ≤ _ := by gcongr
  set F : ℝ → ℝ := (Set.Ioi L).indicator fun t => m (t / T) * exp (-(mus v t / 2)) / t ^ 2 with hF
  have iF : IntegrableOn F (Set.Ioi 0) := by
    rw [hF, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hL.le)]; exact iT
  have eF : ∫ t in Set.Ioi (0 : ℝ), F t = ∫ t in Set.Ioi L, m (t / T) * exp (-(mus v t / 2)) / t ^ 2 := by
    rw [hF, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hL.le)]
  have key := setIntegral_mono_on i0 (((((iG.add (i1.const_mul (c / T ^ 2))).add (i2.const_mul (B4 v / 12))).add (i4.const_mul (0.035 * D)))).add iF) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have t2 : 0 < t ^ 2 := by positivity
    simp only [Pi.add_apply]
    set N := exp (-t ^ 2 / 2) with hN
    have N0 : 0 < N := exp_pos _
    set P := ∏ i, cos (t * v i) with hP
    have m0 := hm.nn (t / T)
    have m1 := hm.le (t / T)
    have q1 := hq (t / T) (by positivity)
    rw [div_pow, ← mul_div_assoc, mul_comm c, mul_div_assoc] at q1
    have F0 : 0 ≤ F t := Set.indicator_nonneg (fun t _ => by have := hm.nn (t / T); positivity) t
    set A := B4 v / 12 * t ^ 4 + 0.035 * D * t ^ 6 with hA
    have A0 : 0 ≤ A := by positivity
    have a1 : (1 - m (t / T)) * N ≤ t ^ 2 * (c / T ^ 2) * N := mul_le_mul_of_nonneg_right q1 N0.le
    -- `m (N - P) ≤ N A + t² F`
    have a2 : m (t / T) * (N - P) ≤ N * A + t ^ 2 * F t := by
      by_cases h : ∀ i, |t * v i| ≤ π / 2
      · have h1 := prod_low hv h
        have h2 : N - P ≤ N * A := by rw [hA]; linarith
        have h3 : m (t / T) * (N - P) ≤ m (t / T) * (N * A) := mul_le_mul_of_nonneg_left h2 m0
        have h4 : m (t / T) * (N * A) ≤ N * A := mul_le_of_le_one_left (by positivity) m1
        have : 0 ≤ t ^ 2 * F t := by positivity
        linarith
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have hLt : L < t := by
          by_contra h'; push Not at h'
          have h1 := hvL i
          rw [abs_mul, abs_of_pos ht] at hi
          have : t * |v i| ≤ L * |v i| := mul_le_mul_of_nonneg_right h' (abs_nonneg _)
          linarith
        have h1 : t ^ 2 * F t = m (t / T) * exp (-(mus v t / 2)) := by
          rw [hF, Set.indicator_of_mem (show t ∈ Set.Ioi L from hLt)]; field_simp
        have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs P).trans (abs_prod_cos_le v t)) m0
        have h3 : 1 ≤ A := by
          have x2 : (π / 2) ^ 2 ≤ (t * v i) ^ 2 := by rw [← sq_abs (t * v i)]; have := pi_pos; gcongr
          have x3 : 2.46 ≤ (t * v i) ^ 2 := le_trans (by nlinarith [pi_gt_d4]) x2
          have b4 : (t * v i) ^ 4 ≤ B4 v * t ^ 4 := by
            have := single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
            calc _ = v i ^ 4 * t ^ 4 := by ring
              _ ≤ _ := by rw [B4]; gcongr
          have b6 : (t * v i) ^ 6 ≤ D * t ^ 6 := by
            have := single_le_sum (f := fun i => v i ^ 6) (fun _ _ => by positivity) (mem_univ i)
            calc _ = v i ^ 6 * t ^ 6 := by ring
              _ ≤ _ := by gcongr
          have c4 : 2.46 ^ 2 ≤ (t * v i) ^ 4 := by rw [show (t * v i) ^ 4 = ((t * v i) ^ 2) ^ 2 by ring]; gcongr
          have c6 : 2.46 ^ 3 ≤ (t * v i) ^ 6 := by rw [show (t * v i) ^ 6 = ((t * v i) ^ 2) ^ 3 by ring]; gcongr
          rw [hA]; norm_num at c4 c6 ⊢; linarith
        have h4 : m (t / T) * N ≤ N * A := (mul_le_of_le_one_left N0.le m1).trans (le_mul_of_one_le_right N0.le h3)
        rw [h1]; linarith
    rw [div_le_iff₀ t2]
    have e : ((1 - N) / t ^ 2 + c / T ^ 2 * (t ^ 0 * N) + B4 v / 12 * (t ^ 2 * N) + 0.035 * D * (t ^ 4 * N) + F t) * t ^ 2 = (1 - N) + t ^ 2 * (c / T ^ 2) * N + N * A + t ^ 2 * F t := by
      rw [hA]; field_simp; ring
    rw [e]; linarith
  have e1 := integral_add ((((iG.add (i1.const_mul (c / T ^ 2))).add (i2.const_mul (B4 v / 12))).add (i4.const_mul (0.035 * D)))) iF
  have e2 := integral_add ((iG.add (i1.const_mul (c / T ^ 2))).add (i2.const_mul (B4 v / 12))) (i4.const_mul (0.035 * D))
  have e3 := integral_add (iG.add (i1.const_mul (c / T ^ 2))) (i2.const_mul (B4 v / 12))
  have e4 := integral_add iG (i1.const_mul (c / T ^ 2))
  simp only [Pi.add_apply] at key e1 e2 e3 e4
  rw [e1, e2, e3, e4, integral_const_mul, integral_const_mul, integral_const_mul, eF] at key
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  refine h8.trans (le_of_eq ?_)
  linear_combination eG + c / T ^ 2 * g0 + B4 v / 12 * g2 + 0.035 * D * g4

end
end Every.Band.Copy
