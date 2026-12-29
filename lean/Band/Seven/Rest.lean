import Wide.Signed.Taylor
import Wide.StarMom
import Cube.Moment

/-! # Taylor remainders divided by powers: `∫ (cos (tu) - its Taylor sum) / t^{2n}`, `∫ (e^{-t²/2} - its Taylor sum) / t^{2m}` -/
namespace Every.Band
open Real Finset MeasureTheory Filter Topology Every.Erasure
noncomputable section

theorem int_of_bounds {g : ℝ → ℝ} {C : ℝ} (hm : Measurable g) (h1 : ∀ t, 0 < t → |g t| ≤ C) (h2 : ∀ t, 0 < t → |g t| ≤ C / t ^ 2) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (2 * C)).integrableOn) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht : 0 < t := ht
  have a := h1 t ht
  have b := h2 t ht
  rw [le_div_iff₀ (by positivity)] at b
  rw [norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- One integration by parts. -/
theorem parts {h h' : ℝ → ℝ} {C : ℝ} {k : ℕ} (hk : 1 ≤ k) (hd : ∀ t, HasDerivAt h (h' t) t) (h0 : h 0 = 0) (b1 : ∀ t, 0 < t → |h t| ≤ C * t ^ (k + 1))
    (b2 : ∀ t, 0 < t → |h t| ≤ C * t ^ (k - 1)) (hi : IntegrableOn (fun t => h' t / t ^ k) (Set.Ioi 0)) :
    IntegrableOn (fun t => h t / t ^ (k + 1)) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, h t / t ^ (k + 1) = 1 / k * ∫ t in Set.Ioi 0, h' t / t ^ k := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have i1 : IntegrableOn (fun t => h t / t ^ (k + 1)) (Set.Ioi 0) := by
    refine int_of_bounds (C := C) (hc.measurable.div (measurable_id.pow_const _)) (fun t ht => ?_) fun t ht => ?_
    · rw [abs_div, abs_of_pos (show 0 < t ^ (k + 1) by positivity), div_le_iff₀ (by positivity)]; exact b1 t ht
    · rw [abs_div, abs_of_pos (show 0 < t ^ (k + 1) by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right (b2 t ht) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← pow_add, show k - 1 + 2 = k + 1 by omega]
  refine ⟨i1, ?_⟩
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => h t / t ^ k) (f' := fun t => h' t / t ^ k - k * (h t / t ^ (k + 1))) (a := 0) (m := 0) ?_ (fun t ht => ?_)
    (hi.sub (i1.const_mul k)) ?_
  · rw [integral_sub hi (i1.const_mul k), integral_const_mul, h0, zero_div, sub_zero] at key
    rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hk0]; linarith
  · rw [ContinuousWithinAt, h0, zero_div]
    refine squeeze_zero_norm' (a := fun t => C * t) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun t ht => ?_
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with e | e
      · simp [← e, h0]
      · rw [norm_eq_abs, abs_div, abs_of_pos (show 0 < t ^ k by positivity), div_le_iff₀ (by positivity)]
        exact (b1 t e).trans_eq (by ring)
    · have : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · have ht : t ≠ 0 := ne_of_gt ht
    refine ((hd t).div (hasDerivAt_pow k t) (pow_ne_zero _ ht)).congr_deriv ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]; field_simp; ring
  · refine squeeze_zero_norm' (a := fun t => C * t⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [norm_eq_abs, abs_div, abs_of_pos (show 0 < t ^ k by positivity), div_le_iff₀ (by positivity)]
      refine (b2 t ht).trans_eq ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]; field_simp; ring
    · simpa using tendsto_inv_atTop_zero.const_mul C

/-! ## The cosine -/

def RC (n : ℕ) (x : ℝ) : ℝ := (-1) ^ n * (cos x - Wide.Cp n x)
def RS (n : ℕ) (x : ℝ) : ℝ := (-1) ^ n * (sin x - Wide.Sp n x)

theorem RC_nonneg (n : ℕ) (x : ℝ) : 0 ≤ RC (n + 1) x := Wide.cos_taylor n x
theorem RC_succ (n : ℕ) (x : ℝ) : RC (n + 1) x = x ^ (2 * n) / (2 * n).factorial - RC n x := by
  have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  unfold RC; rw [Wide.Cp, sum_range_succ, ← Wide.Cp, pow_succ]
  linear_combination (x ^ (2 * n) / (2 * n).factorial) * this
theorem RC_le (n : ℕ) (x : ℝ) : RC (n + 1) x ≤ x ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
  have := RC_nonneg (n + 1) x; rw [RC_succ] at this; linarith
theorem RC_le' (n : ℕ) (x : ℝ) : RC (n + 2) x ≤ x ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
  rw [RC_succ]; linarith [RC_nonneg n x]
theorem RS_succ (n : ℕ) (x : ℝ) : RS (n + 1) x = x ^ (2 * n + 1) / (2 * n + 1).factorial - RS n x := by
  have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  unfold RS; rw [Wide.Sp, sum_range_succ, ← Wide.Sp, pow_succ]
  linear_combination (x ^ (2 * n + 1) / (2 * n + 1).factorial) * this
theorem RS_neg (n : ℕ) (x : ℝ) : RS n (-x) = -RS n x := by
  have : Wide.Sp n (-x) = -Wide.Sp n x := by
    unfold Wide.Sp; rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_; rw [Odd.neg_pow ⟨i, rfl⟩]; ring
  unfold RS; rw [this, sin_neg]; ring
theorem RS_abs (n : ℕ) (x : ℝ) : |RS n x| = |RS n (|x|)| := by
  rcases abs_choice x with h | h <;> rw [h]; rw [RS_neg, abs_neg]
theorem RS_nonneg (n : ℕ) {x : ℝ} (h : 0 ≤ x) : 0 ≤ RS (n + 1) x := (Wide.taylor n).2 x h
theorem RS_le (n : ℕ) (x : ℝ) : |RS (n + 1) x| ≤ |x| ^ (2 * n + 3) / (2 * n + 3).factorial := by
  rw [RS_abs, abs_of_nonneg (RS_nonneg n (abs_nonneg x))]
  have := RS_nonneg (n + 1) (abs_nonneg x); rw [RS_succ] at this; rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring]; linarith
theorem RS_le' (n : ℕ) (x : ℝ) : |RS (n + 1) x| ≤ 2 * (|x| ^ (2 * n + 1) / (2 * n + 1).factorial) := by
  rw [RS_abs, abs_of_nonneg (RS_nonneg n (abs_nonneg x)), RS_succ]
  rcases n with _ | n
  · have : -|x| ≤ RS 0 (|x|) := by
      simp only [RS, Wide.Sp, pow_zero, one_mul, range_zero, sum_empty, sub_zero]
      have := (abs_le.1 (abs_sin_le_abs (x := |x|))).1; rwa [abs_abs] at this
    simp; linarith
  · have := RS_nonneg n (abs_nonneg x)
    have : 0 ≤ |x| ^ (2 * (n + 1) + 1) / (2 * (n + 1) + 1).factorial := by positivity
    linarith

theorem deriv_RC (n : ℕ) (u t : ℝ) : HasDerivAt (fun t => RC (n + 1) (t * u)) (u * RS n (t * u)) t := by
  have h := (((hasDerivAt_cos (t * u)).sub (Wide.hasDeriv_Cp n (t * u))).const_mul ((-1) ^ (n + 1))).comp t ((hasDerivAt_id t).mul_const u)
  refine h.congr_deriv ?_
  unfold RS; rw [pow_succ]; ring
theorem deriv_RS (n : ℕ) (u t : ℝ) : HasDerivAt (fun t => RS n (t * u)) (u * RC n (t * u)) t := by
  have h := (((hasDerivAt_sin (t * u)).sub (Wide.hasDeriv_Sp n (t * u))).const_mul ((-1) ^ n)).comp t ((hasDerivAt_id t).mul_const u)
  refine h.congr_deriv ?_
  unfold RC; ring

theorem RC_int (u : ℝ) (n : ℕ) : IntegrableOn (fun t => RC (n + 1) (t * u) / t ^ (2 * n + 2)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, RC (n + 1) (t * u) / t ^ (2 * n + 2) = π / 2 * |u| ^ (2 * n + 1) / (2 * n + 1).factorial := by
  induction n with
  | zero =>
    have e : ∀ t, RC (0 + 1) (t * u) = 1 - cos (t * u) := fun t => by simp [RC, Wide.Cp]
    simp only [e]
    refine ⟨one_sub_cos_integrable u, ?_⟩
    have h : ∀ I : ℝ, |u| = 2 / π * I → I = π / 2 * |u| ^ (2 * 0 + 1) / (2 * 0 + 1).factorial := fun I h => by
      rw [h]; simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]; field_simp
    exact h _ (abs_eq_int u)
  | succ n ih =>
    have p1 := parts (h := fun t => RS (n + 1) (t * u)) (h' := fun t => u * RC (n + 1) (t * u)) (k := 2 * n + 2)
      (C := |u| ^ (2 * n + 3) / (2 * n + 3).factorial + 2 * (|u| ^ (2 * n + 1) / (2 * n + 1).factorial)) (by omega) (deriv_RS (n + 1) u) (by simp [RS, Wide.Sp]) (fun t ht => ?_) (fun t ht => ?_)
      (by simp only [mul_div_assoc]; exact ih.1.const_mul u)
    · have p2 := parts (h := fun t => RC (n + 1 + 1) (t * u)) (h' := fun t => u * RS (n + 1) (t * u)) (k := 2 * n + 3)
        (C := |u| ^ (2 * n + 4) / (2 * n + 4).factorial + |u| ^ (2 * n + 2) / (2 * n + 2).factorial) (by omega) (deriv_RC (n + 1) u) ?_ (fun t ht => ?_) (fun t ht => ?_)
        (by simp only [mul_div_assoc]; exact p1.1.const_mul u)
      · refine ⟨p2.1, p2.2.trans ?_⟩
        simp only [mul_div_assoc] at p1 ⊢
        rw [integral_const_mul, p1.2, integral_const_mul, ih.2]
        have e1 : ((2 * (n + 1) + 1).factorial : ℝ) = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have e2 : |u| ^ (2 * (n + 1) + 1) = u * u * |u| ^ (2 * n + 1) := by rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by ring, pow_add, sq_abs, sq]
        have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
        rw [e1, e2]; push_cast; field_simp
      · have := RC_le (n + 1) (0 * u); have h2 := RC_nonneg (n + 1) (0 * u)
        rw [zero_mul, zero_pow (by omega), zero_div] at this; rw [zero_mul] at h2 ⊢; exact le_antisymm this h2
      · rw [abs_of_nonneg (RC_nonneg _ _)]
        refine (RC_le (n + 1) (t * u)).trans ?_
        rw [← Even.pow_abs ⟨n + 1 + 1, by ring⟩ (t * u), abs_mul, abs_of_pos ht, mul_pow, show 2 * (n + 1 + 1) = 2 * n + 4 by ring, show 2 * n + 3 + 1 = 2 * n + 4 by ring]
        have : 0 ≤ |u| ^ (2 * n + 2) / (2 * n + 2).factorial * t ^ (2 * n + 4) := by positivity
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right this |>.trans_eq (add_mul _ _ _).symm); ring
      · rw [abs_of_nonneg (RC_nonneg _ _)]
        refine (RC_le' n (t * u)).trans ?_
        rw [← Even.pow_abs ⟨n + 1, by ring⟩ (t * u), abs_mul, abs_of_pos ht, mul_pow, show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 3 - 1 = 2 * n + 2 by omega]
        have : 0 ≤ |u| ^ (2 * n + 4) / (2 * n + 4).factorial * t ^ (2 * n + 2) := by positivity
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left this |>.trans_eq (add_mul _ _ _).symm); ring
    · refine (RS_le n (t * u)).trans ?_
      rw [abs_mul, abs_of_pos ht, mul_pow, show 2 * n + 2 + 1 = 2 * n + 3 by ring]
      have : 0 ≤ 2 * (|u| ^ (2 * n + 1) / (2 * n + 1).factorial) * t ^ (2 * n + 3) := by positivity
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right this |>.trans_eq (add_mul _ _ _).symm); ring
    · refine (RS_le' n (t * u)).trans ?_
      rw [abs_mul, abs_of_pos ht, mul_pow, show 2 * n + 2 - 1 = 2 * n + 1 by omega]
      have : 0 ≤ |u| ^ (2 * n + 3) / (2 * n + 3).factorial * t ^ (2 * n + 1) := by positivity
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left this |>.trans_eq (add_mul _ _ _).symm); ring

/-! ## The normal density -/

def GR (m : ℕ) (t : ℝ) : ℝ := (-1) ^ m * (exp (-(t ^ 2 / 2)) - ∑ i ∈ range m, (-(t ^ 2 / 2)) ^ i / i.factorial)

theorem GR_nonneg (m : ℕ) (t : ℝ) : 0 ≤ GR m t := Wide.exp_neg_alt m (by positivity)
theorem GR_succ (m : ℕ) (t : ℝ) : GR (m + 1) t = (t ^ 2 / 2) ^ m / m.factorial - GR m t := by
  have : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  unfold GR; rw [sum_range_succ, pow_succ, neg_pow (t ^ 2 / 2) m]
  linear_combination ((t ^ 2 / 2) ^ m / m.factorial) * this
theorem deriv_GR (m : ℕ) (t : ℝ) : HasDerivAt (GR (m + 1)) (t * GR m t) t := by
  have e : GR (m + 1) = fun t => (-1) ^ (m + 1) * (exp (-(t ^ 2 / 2)) - ((∑ i ∈ range m, (-(t ^ 2 / 2)) ^ (i + 1) / (i + 1).factorial) + 1)) := by
    funext t; rw [GR, sum_range_succ']; simp
  have hq : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
    refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_; push_cast; ring
  rw [e]
  refine ((hq.exp.sub ((HasDerivAt.fun_sum fun i _ => (hq.pow (i + 1)).div_const _).add_const 1)).const_mul _).congr_deriv ?_
  have h : ∀ i ∈ range m, ((i + 1 : ℕ) : ℝ) * (-(t ^ 2 / 2)) ^ (i + 1 - 1) * -t / (i + 1).factorial = -t * ((-(t ^ 2 / 2)) ^ i / i.factorial) := fun i _ => by
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
  rw [sum_congr rfl h, ← mul_sum, GR, pow_succ]; ring

/-- `(2m-1)!!` -/
def dbl : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2 * m + 1) * dbl m

theorem GR_int (m : ℕ) : IntegrableOn (fun t => GR m t / t ^ (2 * m)) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, GR m t / t ^ (2 * m) = √(π / 2) / dbl m := by
  induction m with
  | zero =>
    have e : ∀ t : ℝ, GR 0 t = exp (-t ^ 2 / 2) := fun t => by simp only [GR]; simp; ring_nf
    simp only [e, mul_zero, pow_zero, div_one, dbl]
    exact ⟨gauss_integrable.integrableOn, gauss_int_Ioi⟩
  | succ m ih =>
    have e : ∀ t ∈ Set.Ioi (0 : ℝ), GR m t / t ^ (2 * m) = t * GR m t / t ^ (2 * m + 1) := fun t ht => by
      have : t ≠ 0 := ne_of_gt ht
      rw [pow_succ]; field_simp
    have p := parts (h := GR (m + 1)) (h' := fun t => t * GR m t) (k := 2 * m + 1) (C := (1 / 2) ^ (m + 1) / (m + 1).factorial + (1 / 2) ^ m / m.factorial) (by omega)
      (deriv_GR m) ?_ (fun t ht => ?_) (fun t ht => ?_) (ih.1.congr_fun e measurableSet_Ioi)
    · refine ⟨p.1, p.2.trans ?_⟩
      rw [← setIntegral_congr_fun measurableSet_Ioi e, ih.2, dbl]; push_cast; field_simp
    · rw [GR, sum_range_succ']; simp
    · have := GR_nonneg (m + 1 + 1) t; rw [GR_succ] at this
      rw [abs_of_nonneg (GR_nonneg _ _), add_mul]
      have h2 : 0 ≤ (1 / 2 : ℝ) ^ m / m.factorial * t ^ (2 * m + 1 + 1) := by positivity
      have h3 : (t ^ 2 / 2) ^ (m + 1) / (m + 1).factorial = (1 / 2) ^ (m + 1) / (m + 1).factorial * t ^ (2 * m + 1 + 1) := by
        rw [show t ^ 2 / 2 = 1 / 2 * t ^ 2 by ring, mul_pow, ← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]; ring
      linarith
    · rw [abs_of_nonneg (GR_nonneg _ _), GR_succ, add_mul, Nat.add_sub_cancel]
      have h2 : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) / (m + 1).factorial * t ^ (2 * m) := by positivity
      have h3 : (t ^ 2 / 2) ^ m / m.factorial = (1 / 2) ^ m / m.factorial * t ^ (2 * m) := by
        rw [show t ^ 2 / 2 = 1 / 2 * t ^ 2 by ring, mul_pow, ← pow_mul]; ring
      linarith [GR_nonneg m t]

end
end Every.Band
