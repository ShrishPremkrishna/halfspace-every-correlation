import Band.Chi.Main

/-! # The integral of the majorant, and `ChiBound` from the numbers of one cap -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Erasure.Wide Every.Erasure.OP Every.Analytic MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C q R T V a r i e1 e2 e3 X : ℝ}
open Every.Need (gam)

theorem farb_sum (hB : B4 v ≤ C) (hq : ∀ i, v i ^ 2 ≤ q) (q0 : 0 < q) :
    IntegrableOn (fun t => ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) ≤ √(π / 2) * (1 / 3 * (1 + 5 * q / 9.869)) * C := by
  have hF (i : Fin n) : IntegrableOn (fun t => v i ^ 2 * (farb |v i| t / t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 2) ≤ √(π / 2) * (1 / 3 * (1 + 5 * q / 9.869)) * v i ^ 4 := by
    by_cases h0 : v i = 0
    · simp [h0]
    · have := farb_int' (abs_pos.2 h0)
      refine ⟨this.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left this.2 (sq_nonneg _)).trans ?_
      rw [sq_abs]
      calc _ = √(π / 2) * (1 / 3 * (1 + 5 * v i ^ 2 / π ^ 2)) * v i ^ 4 := by ring
        _ ≤ _ := by gcongr; exacts [hq i, pi_sq_lo]
  refine ⟨integrable_finsetSum _ fun i _ => (hF i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hF i).1]
  refine (sum_le_sum fun i _ => (hF i).2).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem TI_six_half : TI 6 (1 / 2) 0 = 15 * √(π / 2) := by
  have r0 : TI 0 (1 / 2) 0 = √(π / 2) := by
    rw [TI_zero, show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]; ring
  have r2 := TI_step0 0 (c := 1 / 2) (by norm_num)
  have r4 := TI_step0 2 (c := 1 / 2) (by norm_num)
  have r6 := TI_step0 4 (c := 1 / 2) (by norm_num)
  norm_num at r2 r4 r6
  norm_num at r0
  norm_num
  rw [r6, r4, r2, r0]; ring

/-- The bound on `Ξ` with `π` in it. -/
def Xr (C q R T V a i e1 e2 e3 : ℝ) : ℝ :=
  0.035 * q * i + C / 864 * (15 * √(π / 2)) + 0.8 * a ^ 2 * ((2 / π) ^ 4 * (e1 / 0.66 / R + e2 / 0.312 / T) + C / 16 * (e3 / V)
    + √(π / 2) / 12 * C * (1 + 5 * q / 9.869))

/-- Steps 2 and 3. -/
theorem maj_int (h0 : 0 < r) (h1 : r < 1) (H : Cut C q R T V) (hs : 1.5 * sig r ≤ a) (hi : ∫ t in Set.Ioi 0, mid a t ≤ i)
    (h1' : exp (-(0.33 * R ^ 2)) ≤ e1) (h2' : exp (-(0.156 * T ^ 2)) ≤ e2) (h3' : exp (-(1 / 2 * V ^ 2)) ≤ e3) (hB : B4 v ≤ C) :
    IntegrableOn (majM v C q R T V a (ell r)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, majM v C q R T V a (ell r) t ≤ √(π / 2) * (r ^ 2 * (2 * r ^ 2 - 1)) / 12 + Xr C q R T V a i e1 e2 e3 := by
  obtain ⟨hl, -⟩ := ell_eq h0 h1
  have a0 : 0 < a := by linarith [sig_pos h0 h1]
  have q0 := H.q0
  have C0 := H.C0
  have g2 : HI (fun t => t ^ 2 * exp (-(t ^ 2 / 2)) * gam (√(ell r) * t)) _ :=
    ⟨Integrable.mul_bdd (c := 1) (Every.Need.gi 2) (by fun_prop : Continuous fun t => gam (√(ell r) * t)).aestronglyMeasurable (.of_forall fun t => Every.Need.gam_one _), Every.Need.gam_two hl⟩
  have m2 : HI (mid a) _ := ⟨(mid_int a0 0).1, rfl⟩
  have f2 := farb_sum hB (sq_le_cut H hB) q0
  have f3 : HI (fun t => ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) _ := ⟨f2.1, rfl⟩
  have t1 := HI_tp 0 (c := 0.33) (L := R) (by norm_num) H.R0.le
  have t2 := HI_tp 0 (c := 0.156) (L := T) (by norm_num) H.T0.le
  have t3 := HI_tp 0 (c := 1 / 2) (L := V) (by norm_num) H.V0.le
  have t6 := HI_tp 6 (c := 1 / 2) (L := 0) (by norm_num) le_rfl
  have A := (((g2.mul (1 / 12)).add (m2.mul (0.035 * q))).add (t6.mul (C / 864))).add
    (((((t1.add t2).mul ((2 / π) ^ 4)).add (t3.mul (C / 16))).add (f3.mul (1 / 4))).mul (0.8 * a ^ 2))
  refine ⟨A.1, A.2.trans_le ?_⟩
  have b1 := TI0_tail (c := 0.33) (by norm_num) H.R0 h1'
  have b2 := TI0_tail (c := 0.156) (by norm_num) H.T0 h2'
  have b3 := TI0_tail (c := 1 / 2) (by norm_num) H.V0 h3'
  rw [show (2 : ℝ) * 0.33 = 0.66 by norm_num] at b1
  rw [show (2 : ℝ) * 0.156 = 0.312 by norm_num] at b2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one] at b3
  have er : 1 / (1 + ell r) = r ^ 2 := by rw [ell]; field_simp; ring
  rw [er, TI_six_half, Xr]
  have k1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 0.035 * q by positivity)
  have k2 : (2 / π) ^ 4 * (TI 0 0.33 R + TI 0 0.156 T) + C / 16 * TI 0 (1 / 2) V + 1 / 4 * ∫ t in Set.Ioi 0, ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) ≤
      (2 / π) ^ 4 * (e1 / 0.66 / R + e2 / 0.312 / T) + C / 16 * (e3 / V) + √(π / 2) / 12 * C * (1 + 5 * q / 9.869) := by
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity)) (mul_le_mul_of_nonneg_left b3 (by positivity))) ?_
    linarith [f2.2]
  have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 0.8 * a ^ 2 by positivity)
  linarith

/-- The mean of `χ` from the numbers. -/
theorem chi_of (h0 : 0 < r) (h1 : r < 1) (H : Cut C q R T V) (hs : 1.5 * sig r ≤ a) (haR : a ≤ R) (hi : ∫ t in Set.Ioi 0, mid a t ≤ i)
    (h1' : exp (-(0.33 * R ^ 2)) ≤ e1) (h2' : exp (-(0.156 * T ^ 2)) ≤ e2) (h3' : exp (-(1 / 2 * V ^ 2)) ≤ e3)
    (hX : 2 / π * Xr C q R T V a i e1 e2 e3 ≤ X) : ChiBound r C X := by
  intro n v hv hB
  have B0 : 0 < B4 v := (B4_nonneg v).lt_of_ne fun h => by have := B4_pos hv; rw [← h] at this; norm_num at this
  have s0 := sig_pos h0 h1
  obtain ⟨hl, -⟩ := ell_eq h0 h1
  obtain ⟨m1, m2⟩ := maj_int (v := v) h0 h1 H hs hi h1' h2' h3' hB
  have key := setIntegral_mono_on (diff_int (ell r) v hl) (m1.const_mul (B4 v)) measurableSet_Ioi fun t ht => maj_point h0 h1 H hs haR hv hB B0 ht
  rw [integral_const_mul] at key
  have k := (chi_mean h0 h1 v).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left m2 B0.le)) (by positivity)) (mul_nonneg k0_pos.le s0.le))
  have e : k0 * sig r * (2 / π * (B4 v * (√(π / 2) * (r ^ 2 * (2 * r ^ 2 - 1)) / 12 + Xr C q R T V a i e1 e2 e3))) =
      B4 v * (k0 * (2 / π * √(π / 2)) * sig r * (r ^ 2 * (2 * r ^ 2 - 1)) / 12 + k0 * sig r * (2 / π * Xr C q R T V a i e1 e2 e3)) := by ring
  rw [e, K_root, ← sq, k0_sq] at k
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (mul_nonneg k0_pos.le s0.le)) B0.le
  rw [JJ]; linarith

end
end Every.Band
