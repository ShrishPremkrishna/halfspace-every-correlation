import Below.Grid.Interfaces
import Below.Copy.Damp
import Below.Copy.Predict

/-! # The three integrals with the lower bound `mu0` of the damping -/
namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small Wide MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s d H R T : ℝ}

theorem Sc_meas : Measurable Sc := by
  unfold Sc
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const
theorem mu0_meas (H s : ℝ) : Measurable (mu0 H s) := by
  unfold mu0
  have h1 := Sc_meas.comp (show Measurable fun t : ℝ => s ^ 2 * t ^ 2 by fun_prop)
  have h2 := Sc_meas.comp (show Measurable fun t : ℝ => H ^ 2 * s ^ 2 * t ^ 2 by fun_prop)
  simp only [Function.comp_def] at h1 h2
  exact (measurable_id.pow_const 2).mul (h1.max (h2.const_mul _))
theorem mu0_nn (H : ℝ) (t : ℝ) : 0 ≤ mu0 H s t := mul_nonneg (sq_nonneg _) (le_max_of_le_left (Sc_nn _))

theorem LH_pos (hs : 0 < s) (hH : 0 < H) : 0 < LH H s := by unfold LH; positivity

/-- The multiplier vanishes from `T` on, so everything bounded is integrable. -/
theorem km_int (hT : 0 < T) {a C : ℝ} {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ t, a < t → 0 ≤ g t) (h1 : ∀ t, a < t → g t ≤ C) :
    IntegrableOn (fun t => km (t / T) * g t) (Set.Ioi a) := by
  have hb : IntegrableOn ((Set.Ioc a T).indicator fun _ => C) (Set.Ioi a) := by
    refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  refine hb.mono' ((km_meas.comp (measurable_id.div_const T)).mul hg).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
  have ht : a < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (km_nn _) (h0 t ht))]
  by_cases h : t ≤ T
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a T from ⟨ht, h⟩)]
    calc _ ≤ 1 * g t := mul_le_mul_of_nonneg_right (km_le _) (h0 t ht)
      _ ≤ C := by rw [one_mul]; exact h1 t ht
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc a T from fun h' => h h'.2), km_out (by rw [le_div_iff₀ hT]; linarith), zero_mul]

theorem mu0_le (h : Dir v s d) (hH : (1 - d) / (1 - s) ≤ H ^ 2) (t : ℝ) : mu0 H s t ≤ mus v t := by
  rw [mu0, mul_max_of_nonneg _ _ (sq_nonneg t)]
  refine max_le ?_ ?_
  · have := mus_ge h.unit t; rwa [h.B] at this
  · have := mus_ge3 h.unit h.s0 (by linarith [h.s1]) h.B h.D hH t
    calc _ = (1 - s) * t ^ 2 * Sc (H ^ 2 * s ^ 2 * t ^ 2) := by ring
      _ ≤ _ := this

/-- One integral at a time: `mus` replaced by `mu0`. -/
theorem damp_mono (h : Dir v s d) (hT : 0 < T) (hH : (1 - d) / (1 - s) ≤ H ^ 2) {a c C : ℝ} (hc : 0 ≤ c) {q : ℝ → ℝ} (hq : Measurable q) (q0 : ∀ t, a < t → 0 ≤ q t) (q1 : ∀ t, a < t → q t ≤ C) :
    ∫ t in Set.Ioi a, km (t / T) * (exp (-(c * mus v t)) * q t) ≤ ∫ t in Set.Ioi a, km (t / T) * (exp (-(c * mu0 H s t)) * q t) := by
  have m0 : ∀ t, 0 ≤ mus v t := fun t => sum_nonneg fun i _ => sq_nonneg _
  have e : ∀ x : ℝ, 0 ≤ x → exp (-(c * x)) ≤ 1 := fun x hx => exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc hx))
  have hm := (mus_cont v).measurable
  have hm2 := mu0_meas H s
  refine setIntegral_mono_on (km_int hT (by fun_prop) (fun t ht => mul_nonneg (exp_pos _).le (q0 t ht)) (C := C) fun t ht => ?_)
    (km_int hT (by fun_prop) (fun t ht => mul_nonneg (exp_pos _).le (q0 t ht)) (C := C) fun t ht => ?_) measurableSet_Ioi fun t ht => ?_
  · exact (mul_le_of_le_one_left (q0 t ht) (e _ (m0 t))).trans (q1 t ht)
  · exact (mul_le_of_le_one_left (q0 t ht) (e _ (mu0_nn H t))).trans (q1 t ht)
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (q0 t ht)) (km_nn _)
    have := mul_le_mul_of_nonneg_left (mu0_le h hH t) hc
    linarith

theorem abs_v_le (h : Dir v s d) (i : Fin n) : |v i| ≤ √s := by
  have h1 : (v i ^ 2) ^ 2 ≤ s ^ 2 := by
    rw [← h.B, B4, ← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
  rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (le_of_sq_le_sq h1 h.s0.le)

theorem damped : Damped := by
  intro n v s d H R h hH _ hd hR
  have s0 := h.s0
  have hL := LH_pos s0 hH
  have p0 := pi_pos
  refine ⟨?_, ?_, fun N => ?_⟩
  · have a0 : 0 < π / (2 * √s) := div_pos p0 (mul_pos two_pos (sqrt_pos.2 s0))
    have h1 := EM_le kmult hL (c := π ^ 2 / 6) (fun s hs => km_quad hs) h.unit a0 fun i => by
      calc |v i| * (π / (2 * √s)) ≤ √s * (π / (2 * √s)) := mul_le_mul_of_nonneg_right (abs_v_le h i) a0.le
        _ = π / 2 := by have := (sqrt_pos.2 s0).ne'; field_simp
    have h2 := damp_mono (H := H) h hL hd (c := 1 / 2) (C := 1 / (π / (2 * √s)) ^ 2) (by norm_num) (q := fun t => 1 / t ^ 2) (by fun_prop) (fun t _ => by positivity)
      fun t ht => one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ a0.le ht.le 2)
    have e1 : ∀ f : ℝ → ℝ, ∫ t in Set.Ioi (π / (2 * √s)), km (t / LH H s) * (exp (-(1 / 2 * f t)) * (1 / t ^ 2)) = ∫ t in Set.Ioi (π / (2 * √s)), km (t / LH H s) * exp (-(f t / 2)) / t ^ 2 := fun f => by
      congr 1; funext t; rw [show -(1 / 2 * f t) = -(f t / 2) by ring]; ring
    rw [e1, e1] at h2
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / π by positivity)
    refine (add_le_add_right h3 _).trans (le_of_eq ?_)
    have e3 : ∑ i, v i ^ 6 = s ^ 3 * d := h.D
    rw [m0D, h.B, e3, LH]; field_simp; ring
  · have h2 := damp_mono (H := H) (a := 0) h hL hd (c := (1 - 0.91) / 2) (C := 1) (by norm_num) (q := fun _ => 1) (by fun_prop) (fun t _ => zero_le_one) fun t _ => le_rfl
    have e1 : ∀ f : ℝ → ℝ, ∫ t in Set.Ioi (0 : ℝ), km (t / LH H s) * (exp (-((1 - 0.91) / 2 * f t)) * 1) = ∫ t in Set.Ioi (0 : ℝ), km (t / LH H s) * exp (-((1 - 0.91) * f t / 2)) := fun f => by
      congr 1; funext t; rw [mul_one, show -((1 - 0.91) / 2 * f t) = -((1 - 0.91) * f t / 2) by ring]
    rw [e1, e1] at h2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · have h1 := tail_norm kmult hL hR (τ := 1 / 2) (by norm_num) (by norm_num) v
    have h2 := damp_mono (H := H) h hL hd (c := 1 / 4) (C := 1 / R) (by norm_num) (q := fun t => 1 / t) (by fun_prop) (fun t ht => by have : 0 < t := hR.trans ht; positivity)
      fun t ht => one_div_le_one_div_of_le hR ht.le
    have e1 : ∫ t in Set.Ioi R, km (t / LH H s) * (exp (-(1 / 4 * mus v t)) * (1 / t)) = ∫ t in Set.Ioi R, km (t / LH H s) * (exp (-((1 - 1 / 2) * mus v t / 2)) / t) := by
      congr 1; funext t; rw [show -(1 / 4 * mus v t) = -((1 - 1 / 2) * mus v t / 2) by ring]; ring
    have e2 : ∫ t in Set.Ioi R, km (t / LH H s) * (exp (-(1 / 4 * mu0 H s t)) * (1 / t)) = ∫ t in Set.Ioi R, km (t / LH H s) * exp (-(mu0 H s t / 4)) / t := by
      congr 1; funext t; rw [show -(1 / 4 * mu0 H s t) = -(mu0 H s t / 4) by ring]; ring
    rw [e1, e2] at h2
    have h0 : 0 ≤ ∫ t in Set.Ioi R, km (t / LH H s) * (exp (-((1 - 1 / 2) * mus v t / 2)) / t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (km_nn _) (div_nonneg (exp_pos _).le (hR.trans ht).le)
    have h3 : (2 / π * ∫ t in Set.Ioi R, km (t / LH H s) * (exp (-((1 - 1 / 2) * mus v t / 2)) / t)) ^ 2 ≤ (2 / π * ∫ t in Set.Ioi R, km (t / LH H s) * exp (-(mu0 H s t / 4)) / t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity)) 2
    calc _ ≤ 2 * ∑ S : Finset (Fin n), (1 / 2 : ℝ) ^ S.card * (VM km (LH H s) v S - V0 km (LH H s) R v S) ^ 2 := by
          rw [mul_sum]
          refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (Mid n (2 * N))) fun S _ _ => by positivity)
          have hc := (mem_filter.1 hS).2.1
          rw [← V0_all, ← mul_assoc]
          refine le_of_eq ?_
          congr 1
          obtain ⟨c, hc⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by omega⟩
          rw [hc, Nat.add_sub_cancel, pow_succ]; ring
      _ ≤ 2 * (2 / π * ∫ t in Set.Ioi R, km (t / LH H s) * exp (-(mu0 H s t / 4)) / t) ^ 2 := by linarith
      _ = _ := by
          have : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
          rw [TtD]
          generalize ∫ t in Set.Ioi R, km (t / LH H s) * exp (-(mu0 H s t / 4)) / t = I
          have e : (√2 * (2 / π) / s * I) ^ 2 * s ^ 2 = √2 ^ 2 * (2 / π * I) ^ 2 := by field_simp
          rw [e, this]

end
end Every.Band.Grid
