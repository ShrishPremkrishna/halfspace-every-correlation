import Band.Dual.Norms.Near

/-! # One degree of `Pure`, integrated: `U_j² ≤ 8 A² + 8 W / 7` -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C : ℝ} {v : Fin n → ℝ}

theorem Fl_cont (m : ℝ) (a : ℝ) : Continuous fun x : ℝ => Fl m (a * x ^ 2) := by unfold Fl; fun_prop
theorem Tl_cont (m : ℝ) (a : ℝ) : Continuous fun x : ℝ => Tl m (a * x ^ 2) := by
  unfold Tl; exact (by fun_prop : Continuous fun x : ℝ => exp (a * x ^ 2 / 2)).mul (continuous_sinc.comp (by fun_prop))
theorem GX_cont (m : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) : Continuous fun x => GX m v S T x := by
  unfold GX
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : i ∈ S
  · simp only [h, ite_true]; exact Tl_cont m _
  · by_cases h' : i ∈ T
    · simp only [h, h', ite_true, ite_false]; fun_prop
    · simp only [h, h', ite_false]; exact Fl_cont m _

/-- The near part of the error at `S`. -/
def nE (W : ℝ → ℝ) (R : Set ℝ) (m : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∫ x in R, Ko * ((∏ i ∈ S, v i) * (W x * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))))

theorem level_bd {W ψ : ℝ → ℝ} (hW : Continuous W) (hv : ∑ i, v i ^ 2 = 1) (l : ℕ) {A Q I1 I2 : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    {φ : Finset (Fin n) → ℝ → ℝ} (hφ : ∀ S x, 0 ≤ φ S x) (hψ : ∀ x, 0 ≤ ψ x) (cφ : ∀ S, Continuous (φ S))
    (i1 : IntegrableOn (fun x => x ^ (2 * l + 4) * |W x|) (Set.Ioi 0)) (b1 : Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * l + 4) * |W x|) ≤ I1)
    (i2 : IntegrableOn (fun x => x ^ (2 * l) * ψ x * |W x|) (Set.Ioi 0)) (b2 : Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * l) * ψ x * |W x|) ≤ I2)
    (h1 : ∀ S : Finset (Fin n), S.card = 2 * l + 1 → ∀ x ∈ Nr C (B4 v), |GX m v S ∅ x - 1| ≤ A * x ^ 4 + φ S x)
    (h2 : ∀ x ∈ Nr C (B4 v), ((2 * l + 1).factorial : ℝ) * lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * φ S x) ^ 2) ≤ Q * ψ x ^ 2) :
    (∀ S : Finset (Fin n), S.card = 2 * l + 1 → IntegrableOn (fun x => Ko * ((∏ i ∈ S, v i) * (W x * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))))) (Nr C (B4 v))) ∧
    lv (2 * l + 1) (fun S => nE W (Nr C (B4 v)) m v S ^ 2) ≤ (8 * (A * I1) ^ 2 + 8 / 7 * (Q * I2 ^ 2)) / ((2 * l + 1).factorial : ℝ) := by
  have K := Ko_pos
  set R := Nr C (B4 v) with hR
  have Rm : MeasurableSet R := Nr_meas _ _
  have Rs : R ⊆ Set.Ioi 0 := Nr_sub _ _
  have f0 : (0 : ℝ) < ((2 * l + 1).factorial : ℝ) := by positivity
  have j1 := i1.mono_set Rs
  have j2 := i2.mono_set Rs
  set N := √(Q / ((2 * l + 1).factorial : ℝ)) with hN
  have N2 : N ^ 2 = Q / ((2 * l + 1).factorial : ℝ) := sq_sqrt (by positivity)
  have N0 : 0 ≤ N := sqrt_nonneg _
  -- the squares of the second vector, at one point
  have s2 (x : ℝ) (hx : x ∈ R) : ∑ S ∈ powersetCard (2 * l + 1) univ, (|∏ i ∈ S, v i| * φ S x) ^ 2 ≤ (N * ψ x) ^ 2 := by
    have k := h2 x hx
    rw [mul_pow, N2, div_mul_eq_mul_div, le_div_iff₀ f0, mul_comm]
    refine le_trans (le_of_eq ?_) k
    congr 1; exact sum_congr rfl fun S _ => by beta_reduce; rw [mul_pow, sq_abs, mul_pow]
  have s1 (S : Finset (Fin n)) (hS : S.card = 2 * l + 1) (x : ℝ) (hx : x ∈ R) : |∏ i ∈ S, v i| * φ S x ≤ N * ψ x := by
    refine le_of_sq_le_sq ((single_le_sum (f := fun S => (|∏ i ∈ S, v i| * φ S x) ^ 2) (fun _ _ => sq_nonneg _) (mem_powersetCard.2 ⟨subset_univ S, hS⟩)).trans (s2 x hx)) (mul_nonneg N0 (hψ x))
  set c : Finset (Fin n) → ℝ → ℝ := fun S x => Ko * (x ^ (2 * l) * |W x| * (|∏ i ∈ S, v i| * φ S x)) with hc
  have ci (S : Finset (Fin n)) (hS : S.card = 2 * l + 1) : IntegrableOn (c S) R := by
    refine Integrable.mono' ((j2.const_mul (Ko * N))) ?_ ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => ?_))
    · have := cφ S
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · have x0 : 0 < x := hx.1
      rw [norm_of_nonneg (by have := hφ S x; positivity)]
      calc _ ≤ Ko * (x ^ (2 * l) * |W x| * (N * ψ x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s1 S hS x hx) (by positivity)) K.le
        _ = _ := by ring
  have pt (S : Finset (Fin n)) (hS : S.card = 2 * l + 1) (x : ℝ) (hx : x ∈ R) :
      ‖Ko * ((∏ i ∈ S, v i) * (W x * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))))‖ ≤ Ko * |∏ i ∈ S, v i| * A * (x ^ (2 * l + 4) * |W x|) + c S x := by
    have x0 : 0 < x := hx.1
    rw [hS, Nat.add_sub_cancel, norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos K, abs_of_pos (pow_pos x0 _)]
    calc _ ≤ Ko * (|∏ i ∈ S, v i| * (|W x| * (x ^ (2 * l) * (A * x ^ 4 + φ S x)))) := by gcongr; exact h1 S hS x hx
      _ = _ := by rw [hc]; ring
  have fi (S : Finset (Fin n)) (hS : S.card = 2 * l + 1) : IntegrableOn (fun x => Ko * ((∏ i ∈ S, v i) * (W x * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))))) R := by
    refine Integrable.mono' ((j1.const_mul (Ko * |∏ i ∈ S, v i| * A)).add (ci S hS)) ?_ ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => pt S hS x hx))
    have := GX_cont m v S ∅
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  refine ⟨fi, ?_⟩
  have I1' : Ko * (∫ x in R, x ^ (2 * l + 4) * |W x|) ≤ I1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set i1 ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)) (.of_forall Rs)) K.le) b1
    have : (0 : ℝ) < x := hx
    simp only [Pi.zero_apply]; positivity
  have I10 : 0 ≤ Ko * (∫ x in R, x ^ (2 * l + 4) * |W x|) := mul_nonneg K.le (setIntegral_nonneg Rm fun x hx => by have : (0 : ℝ) < x := hx.1; positivity)
  have I2' : Ko * (∫ x in R, x ^ (2 * l) * ψ x * |W x|) ≤ I2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set i2 ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)) (.of_forall Rs)) K.le) b2
    have : (0 : ℝ) < x := hx
    have := hψ x
    simp only [Pi.zero_apply]; positivity
  have I20 : 0 ≤ Ko * (∫ x in R, x ^ (2 * l) * ψ x * |W x|) := mul_nonneg K.le (setIntegral_nonneg Rm fun x hx => by have : (0 : ℝ) < x := hx.1; have := hψ x; positivity)
  have one (S : Finset (Fin n)) (hS : S.card = 2 * l + 1) : nE W R m v S ^ 2 ≤ 8 * (|∏ i ∈ S, v i| * (A * I1)) ^ 2 + 8 / 7 * (∫ x in R, c S x) ^ 2 := by
    have k : |nE W R m v S| ≤ |∏ i ∈ S, v i| * (A * I1) + ∫ x in R, c S x := by
      have := norm_integral_le_of_norm_le ((j1.const_mul (Ko * |∏ i ∈ S, v i| * A)).add (ci S hS)) ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => pt S hS x hx))
      simp only [Pi.add_apply] at this
      rw [integral_add (j1.const_mul _) (ci S hS), integral_const_mul (Ko * |∏ i ∈ S, v i| * A)] at this
      refine this.trans (add_le_add ?_ le_rfl)
      calc _ = |∏ i ∈ S, v i| * (A * (Ko * ∫ x in R, x ^ (2 * l + 4) * |W x|)) := by ring
        _ ≤ _ := by gcongr
    have k2 := pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [sq_abs] at k2
    nlinarith [sq_nonneg (7 * (|∏ i ∈ S, v i| * (A * I1)) - ∫ x in R, c S x)]
  have t1 : ∑ S ∈ powersetCard (2 * l + 1) univ, (|∏ i ∈ S, v i| * (A * I1)) ^ 2 ≤ (A * I1) ^ 2 / ((2 * l + 1).factorial : ℝ) := by
    have d := draw0 (c := fun i => v i ^ 2) (fun i => sq_nonneg _) (2 * l + 1)
    rw [hv, one_pow] at d
    rw [le_div_iff₀ f0]
    calc _ = (((2 * l + 1).factorial : ℝ) * lv (2 * l + 1) fun S => ∏ i ∈ S, v i ^ 2) * (A * I1) ^ 2 := by
          rw [lv, mul_sum, sum_mul, sum_mul]; exact sum_congr rfl fun S _ => by rw [mul_pow, sq_abs, prod_pow]; ring
      _ ≤ 1 * (A * I1) ^ 2 := mul_le_mul_of_nonneg_right d (sq_nonneg _)
      _ = _ := one_mul _
  have t2 : ∑ S ∈ powersetCard (2 * l + 1) univ, (∫ x in R, c S x) ^ 2 ≤ Q * I2 ^ 2 / ((2 * l + 1).factorial : ℝ) := by
    have k := mink (μ := volume.restrict R) (powersetCard (2 * l + 1) univ) (f := c) (g := fun x => Ko * N * (x ^ (2 * l) * ψ x * |W x|)) (fun S hS => ci S (mem_powersetCard.1 hS).2) (j2.const_mul _)
      ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => by have : (0 : ℝ) < x := hx.1; have := hψ x; positivity))
      ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => by
        have e : ∑ S ∈ powersetCard (2 * l + 1) univ, c S x ^ 2 = (Ko * (x ^ (2 * l) * |W x|)) ^ 2 * ∑ S ∈ powersetCard (2 * l + 1) univ, (|∏ i ∈ S, v i| * φ S x) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun S _ => by rw [hc]; ring
        rw [e]
        refine (mul_le_mul_of_nonneg_left (s2 x hx) (sq_nonneg _)).trans (le_of_eq (by ring))))
    refine k.trans ?_
    rw [integral_const_mul, show Ko * N * (∫ x in R, x ^ (2 * l) * ψ x * |W x|) = N * (Ko * ∫ x in R, x ^ (2 * l) * ψ x * |W x|) by ring, mul_pow, N2, div_mul_eq_mul_div]
    gcongr
  calc _ ≤ ∑ S ∈ powersetCard (2 * l + 1) univ, (8 * (|∏ i ∈ S, v i| * (A * I1)) ^ 2 + 8 / 7 * (∫ x in R, c S x) ^ 2) := sum_le_sum fun S hS => one S (mem_powersetCard.1 hS).2
    _ = 8 * ∑ S ∈ powersetCard (2 * l + 1) univ, (|∏ i ∈ S, v i| * (A * I1)) ^ 2 + 8 / 7 * ∑ S ∈ powersetCard (2 * l + 1) univ, (∫ x in R, c S x) ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 8 * ((A * I1) ^ 2 / ((2 * l + 1).factorial : ℝ)) + 8 / 7 * (Q * I2 ^ 2 / ((2 * l + 1).factorial : ℝ)) := by gcongr
    _ = _ := by ring

end
end Every.Band.Dual.Nrm
