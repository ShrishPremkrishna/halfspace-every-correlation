import Below.Small.Meet
import Below.Copy.Damp

/-! # The damping in the small range: `mus ≥ .91 t²` up to `.5 / s`, `≥ .129 / s²` from there to `T` -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy MeasureTheory
open Every.Erasure.Wide (km km_nn km_le km_out)
open OP (TI TI_integrable TI_one TI_zero)
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem vsq_le (hs : 0 < s) (hB : B4 v = s ^ 2) (i : Fin n) : v i ^ 2 ≤ s := by
  have : v i ^ 4 ≤ B4 v := single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  rw [hB] at this
  exact le_of_sq_le_sq (by rw [← pow_mul]; exact this) hs.le

theorem Tw_pos (hs : 0 < s) : 0 < Tw s := by unfold Tw; positivity
theorem Rw_pos (hs : 0 < s) : 0 < Rw s := by unfold Rw; positivity
theorem Rw_sq (hs : 0 < s) : Rw s ^ 2 = 1 / s := by rw [Rw, div_pow, sq_sqrt hs.le, one_pow]
theorem Tw_le (hs : 0 < s) : Tw s ≤ 2.77 / s := by
  rw [Tw, div_le_div_iff₀ (by positivity) hs]; nlinarith [pi_lt_d4]

theorem sin_mid {z : ℝ} (h0 : 0.5 ≤ z) (h1 : z ≤ 2.7685) : 0.36 ≤ sin z := by
  have key : ∀ x : ℝ, 0.373 ≤ x → x ≤ π / 2 → 0.36 ≤ sin x := fun x hx hx' => by
    have a := sin_le_sin_of_le_of_le_pi_div_two (x := 0.373) (by linarith [pi_pos]) hx' hx
    have b := sin_gt_sub_cube (x := 0.373) (by norm_num)
    norm_num at b ⊢; linarith
  rcases le_total z (π / 2) with h | h
  · exact key z (by linarith) h
  · rw [← sin_pi_sub]; exact key _ (by linarith [pi_gt_d4]) (by linarith)

theorem mus_low (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (ht : 0 < t) (h : s * t ≤ 0.5) : 0.91 * t ^ 2 ≤ mus v t := by
  refine le_trans ?_ (mus_ge hv t)
  have z0 : 0 < s * t := by positivity
  rw [hB, ← mul_pow, Sc, ite_eq_left (pow_le_pow_left₀ z0.le (by linarith [pi_gt_three]) 2), sqrt_sq z0.le, sinc_of_ne_zero z0.ne', mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  have a : 1 - (s * t) ^ 2 / 6 ≤ sin (s * t) / (s * t) := by
    rw [le_div_iff₀ z0]; have := sin_ge_sub_cube z0.le; linarith
  have b : (s * t) ^ 2 ≤ 0.25 := by nlinarith
  have c : 0.958 ≤ sin (s * t) / (s * t) := by linarith
  nlinarith

theorem mus_mid (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {t : ℝ} (h : 0.5 ≤ s * t) (h1 : t < Tw s) : 0.129 / s ^ 2 ≤ mus v t := by
  refine le_trans ?_ (mus_ge hv t)
  have z0 : 0 < s * t := by linarith
  have t0 : 0 < t := pos_of_mul_pos_right z0 hs.le
  have z1 : s * t ≤ 2.7685 := by
    rw [Tw, lt_div_iff₀ (by positivity)] at h1; nlinarith [pi_lt_d4]
  have a := sin_mid h z1
  rw [hB, ← mul_pow, Sc, ite_eq_left (pow_le_pow_left₀ z0.le (by linarith [pi_gt_three]) 2), sqrt_sq z0.le, sinc_of_ne_zero z0.ne',
    show t ^ 2 * (sin (s * t) / (s * t)) ^ 2 = sin (s * t) ^ 2 / s ^ 2 by field_simp]
  gcongr; nlinarith

/-- The multiplier times the damping. -/
theorem dom (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    km (t / Tw s) * exp (-(c * mus v t)) ≤ exp (-(0.91 * c * t ^ 2)) + (Set.Ioc 0 (Tw s)).indicator (fun _ => exp (-(0.129 * c / s ^ 2))) t := by
  have i0 : 0 ≤ (Set.Ioc 0 (Tw s)).indicator (fun _ => exp (-(0.129 * c / s ^ 2))) t := Set.indicator_nonneg (fun _ _ => (exp_pos _).le) t
  rcases le_or_gt (Tw s) t with h | h
  · rw [km_out (by rwa [le_div_iff₀ (Tw_pos hs), one_mul]), zero_mul]; positivity
  refine (mul_le_of_le_one_left (exp_pos _).le (km_le _)).trans ?_
  rcases le_total (s * t) 0.5 with h1 | h1
  · have := mul_le_mul_of_nonneg_left (mus_low hs hB hv ht h1) hc
    exact (exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right i0)
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (Tw s) from ⟨ht, h.le⟩)]
    have := mul_le_mul_of_nonneg_left (mus_mid hs hB hv h1 h) hc
    exact (exp_le_exp.2 (by linarith [show c * (0.129 / s ^ 2) = 0.129 * c / s ^ 2 by ring])).trans (le_add_of_nonneg_left (exp_pos _).le)

/-- Integrated against `q` on `(a, ∞)`: `q ≤ C t^k` in the Gaussian part and `q ≤ C'` in the rest. -/
theorem dom_int (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {c a C C' : ℝ} (k : ℕ) (hc : 0 < c) (ha : 0 ≤ a) (hC' : 0 ≤ C') {q : ℝ → ℝ}
    (q0 : ∀ t, a < t → 0 ≤ q t) (q1 : ∀ t, a < t → q t ≤ C * t ^ k) (q2 : ∀ t, a < t → q t ≤ C') :
    ∫ t in Set.Ioi a, km (t / Tw s) * exp (-(c * mus v t)) * q t ≤ C * TI k (0.91 * c) a + 2.77 / s * (exp (-(0.129 * c / s ^ 2)) * C') := by
  set E := exp (-(0.129 * c / s ^ 2)) with hE
  have i1 : IntegrableOn (fun t => C * (t ^ k * exp (-(0.91 * c * t ^ 2)))) (Set.Ioi a) := (TI_integrable k (by positivity)).const_mul C
  have j : IntegrableOn ((Set.Ioc 0 (Tw s)).indicator fun _ => E * C') (Set.Ioi 0) := by
    refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Ioc]; exact integrableOn_const (by simp)
  have i2 := j.mono_set (Set.Ioi_subset_Ioi ha)
  have jv : ∫ t in Set.Ioi 0, (Set.Ioc 0 (Tw s)).indicator (fun _ => E * C') t = Tw s * (E * C') := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self), setIntegral_const]
    simp [(Tw_pos hs).le]
  have le1 : ∫ t in Set.Ioi a, km (t / Tw s) * exp (-(c * mus v t)) * q t ≤ ∫ t in Set.Ioi a, (C * (t ^ k * exp (-(0.91 * c * t ^ 2))) + (Set.Ioc 0 (Tw s)).indicator (fun _ => E * C') t) := by
    refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)) (i1.add i2)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
    · exact mul_nonneg (mul_nonneg (km_nn _) (exp_pos _).le) (q0 t ht)
    · have ht : a < t := ht
      have t0 : 0 < t := lt_of_le_of_lt ha ht
      refine (mul_le_mul_of_nonneg_right (dom hs hB hv hc.le t0) (q0 t ht)).trans ?_
      rw [add_mul]
      refine add_le_add ?_ ?_
      · calc _ ≤ exp (-(0.91 * c * t ^ 2)) * (C * t ^ k) := mul_le_mul_of_nonneg_left (q1 t ht) (exp_pos _).le
          _ = _ := by ring
      · by_cases h : t ∈ Set.Ioc 0 (Tw s)
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact mul_le_mul_of_nonneg_left (q2 t ht) (exp_pos _).le
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  refine le1.trans ?_
  rw [integral_add i1 i2, integral_const_mul]
  refine add_le_add le_rfl ?_
  have E0 : 0 ≤ E * C' := mul_nonneg (exp_pos _).le hC'
  calc _ ≤ ∫ t in Set.Ioi 0, (Set.Ioc 0 (Tw s)).indicator (fun _ => E * C') t :=
        setIntegral_mono_set j (Filter.Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => E0) t) (Filter.Eventually.of_forall fun t ht => Set.Ioi_subset_Ioi ha ht)
    _ = _ := jv
    _ ≤ _ := mul_le_mul_of_nonneg_right (Tw_le hs) E0

/-- `e^(-c/s²) ≤ m! (s²/c)^m`. -/
theorem exp_small (hs : 0 < s) {c : ℝ} (hc : 0 < c) (m : ℕ) : exp (-(c / s ^ 2)) ≤ (m ! : ℝ) / c ^ m * s ^ (2 * m) := by
  have h := Real.pow_div_factorial_le_exp (c / s ^ 2) (by positivity) m
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
  refine le_trans (le_of_eq ?_) h
  rw [div_pow, ← pow_mul]; field_simp

end
end Every.Band.Small
