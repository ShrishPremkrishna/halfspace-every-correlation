import Band.Dual.Norms.Moment

/-! # (11.4): the bounds of the absolute moments grow at most by `(k+4) Z/A` from `k = 14` on -/
namespace Every.Band.Dual.Nrm
open Real Finset
noncomputable section
variable {z p q L h D r : ℝ}

/-- (11.4) for the bounds `ab`, `k = 2i`. -/
def Rec (M : Mo) (q : ℝ) : Prop := ∀ i : ℕ, 7 ≤ i → 0 ≤ M.ab q i ∧ M.ab q (i + 1) ≤ (2 * i + 4) * (M.Z / (1 - q * M.Z)) * M.ab q i

theorem gz_nonneg (hq : q * z ^ 2 < 1) (i : ℕ) : 0 ≤ gz z q i := by
  have : 0 < 1 - q * z ^ 2 := by linarith
  have : 0 ≤ k0 := sqrt_nonneg _
  rw [gz]; positivity

theorem recO (hq : q * z ^ 2 < 1) : Rec (oneM z) q := fun i _ => by
  have a (i : ℕ) : (oneM z).ab q i = gz z q i := by simp only [Mo.ab, oneM, gz]; ring
  have g := gz_nonneg hq i
  have : 0 < 1 - q * z ^ 2 := by linarith
  rw [a, a, gz_step]
  refine ⟨g, ?_⟩
  change _ ≤ (2 * (i : ℝ) + 4) * (z ^ 2 / (1 - q * z ^ 2)) * gz z q i
  gcongr; linarith

theorem recP (P : Par z p L h D) (hX : XP z p L h ≤ 0.51) (hz : 1 / 4 ≤ z ^ 2) (hL1 : 0.85 ≤ L) (hL2 : 1 - L ≤ 0.181 * (h * D / p)) (q0 : 0 ≤ q) (hq : q * z ^ 2 < 1) :
    Rec (pairM z p L h D) q := fun i hi => by
  have hE := P.qp q0 hq
  have z0 := P.z0; have L0 := P.L0; have D0 := P.D0; have p1 := P.p1; have p0 := P.p0; have h0 := P.h0
  have A0 : 0 < 1 - q * z ^ 2 := by linarith
  have A1 : 1 - q * z ^ 2 ≤ 1 := by have := mul_nonneg q0 (sq_nonneg z); linarith
  have E0 : 0 < 1 - q * p := by linarith
  have i7 : (7 : ℝ) ≤ i := by exact_mod_cast hi
  have sp := sq_sqrt p0.le
  have hz' : z ^ 2 = p + h * D := by linarith [P.hh]
  set A := 1 - q * z ^ 2 with hA
  set E := 1 - q * p with hEE
  have EA : A ≤ E := by rw [hA, hEE]; have := mul_le_mul_of_nonneg_left P.lt.le q0; linarith
  set gd := gz √p q i with hgd
  have gd0 : 0 ≤ gd := gz_nonneg (by rw [sp]; exact hE) i
  set θ := h * D / (p * A) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : h * D / p ≤ θ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  -- the two Gaussian moments
  have cmp : gd * (1 + i * θ) ≤ gz z q i := by
    have e0 : p * A + h * D = z ^ 2 * E := by rw [hA, hEE]; linear_combination -P.hh
    have e1 : p / E * (1 + θ) = z ^ 2 / A := by
      have : p / E * (1 + θ) = (p * A + h * D) / (E * A) := by rw [hθ]; field_simp
      rw [this, e0]; field_simp
    have b := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ θ) i
    have k0' : 0 ≤ k0 := sqrt_nonneg _
    rw [hgd, gz, gz, sp, ← e1, mul_pow]
    have s : k0 / √E ≤ k0 / √A := div_le_div_of_nonneg_left k0' (sqrt_pos.2 A0) (sqrt_le_sqrt EA)
    calc _ ≤ k0 / √E * (p / E) ^ i * ((2 * i - 1).doubleFactorial : ℕ) * (1 + θ) ^ i := mul_le_mul_of_nonneg_left b (by positivity)
      _ ≤ k0 / √A * (p / E) ^ i * ((2 * i - 1).doubleFactorial : ℕ) * (1 + θ) ^ i := by gcongr
      _ = _ := by ring
  have sg : sgP z p L h q i = (L * gz z q i - gd) / D := sgP_eq P q0 hq i
  have low : gd * (0.8 * i * (h / (p * A))) ≤ sgP z p L h q i := by
    rw [sg, le_div_iff₀ D0]
    have a := mul_le_mul_of_nonneg_left cmp L0.le
    have b : 0.8 * i * θ ≤ L * (1 + i * θ) - 1 := by nlinarith [mul_pos (by linarith : (0 : ℝ) < i) θ0, mul_le_mul_of_nonneg_right hL1 (by positivity : 0 ≤ i * θ), mul_le_mul_of_nonneg_right i7 θ0.le]
    have c := mul_le_mul_of_nonneg_left b gd0
    have e : gd * (0.8 * i * (h / (p * A))) * D = gd * (0.8 * i * θ) := by rw [hθ]; ring
    rw [e]; linarith
  have s0 : 0 ≤ sgP z p L h q i := le_trans (by positivity) low
  have H0 := P.HP0
  have X0 := P.XP0
  have K := Ko_pos
  have n0 : 0 ≤ ngP z p L h q i := by rw [ngP]; positivity
  have ZA : 1 / 4 ≤ z ^ 2 / A := by rw [le_div_iff₀ A0]; nlinarith
  have hs : sgP z p L h q (i + 1) ≤ (2 * i + 4) * (z ^ 2 / A) * sgP z p L h q i := by
    have e : sgP z p L h q (i + 1) = (2 * i + 1) * (z ^ 2 / A) * sgP z p L h q i + (2 * i + 1) * gd * (h / (A * E)) := by
      rw [sgP, df_odd, hgd, gz, sp]; push_cast; ring
    have k : (2 * i + 1) * gd * (h / (A * E)) ≤ 3 * (z ^ 2 / A) * sgP z p L h q i := by
      have r1 : p / E ≤ z ^ 2 / A := by
        rw [div_le_div_iff₀ E0 A0]; nlinarith [mul_le_mul P.lt.le EA A0.le (sq_nonneg z)]
      calc (2 * i + 1) * gd * (h / (A * E)) = (2 * i + 1) / (0.8 * i) * (p / E) * (gd * (0.8 * i * (h / (p * A)))) := by field_simp
        _ ≤ 3 * (z ^ 2 / A) * sgP z p L h q i := by
          have r2 : (2 * i + 1) / (0.8 * i) ≤ (3 : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
          gcongr
    rw [e]; linarith
  have hn : ngP z p L h q (i + 1) ≤ (2 * i + 4) * (z ^ 2 / A) * ngP z p L h q i := by
    have e : ngP z p L h q (i + 1) ≤ XP z p L h * ngP z p L h q i := by
      rw [ngP, ngP, pow_succ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have c : 0 ≤ 2 * Ko * HP z p L h * √(XP z p L h) * XP z p L h ^ i * XP z p L h := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show ((2 * i + 1) * (2 * i + 3) : ℝ) ≤ (2 * (i + 1) + 1) * (2 * (i + 1) + 3) by nlinarith) c]
    refine e.trans (mul_le_mul_of_nonneg_right ?_ n0)
    have : (18 : ℝ) * (1 / 4) ≤ (2 * i + 4) * (z ^ 2 / A) := mul_le_mul (by linarith) ZA (by norm_num) (by linarith)
    linarith
  change 0 ≤ sgP z p L h q i + 2 * ngP z p L h q i ∧ sgP z p L h q (i + 1) + 2 * ngP z p L h q (i + 1) ≤ (2 * i + 4) * (z ^ 2 / A) * (sgP z p L h q i + 2 * ngP z p L h q i)
  exact ⟨by linarith, by linarith⟩

theorem recA (h1 : 1 / 2 < r) (h2 : r ≤ 0.635) (q0 : 0 ≤ q) (hq : q * r ^ 2 < 1) : Rec (pA r) q := by
  have h2' : r ≤ 9 / 10 := by linarith
  have P := parA h1 h2'
  obtain ⟨a, b⟩ := pp_facts h1 h2'
  have hL := P.hL
  have L0 := P.L0
  have e : (2 * dd r) ^ 2 = 1 - Dl r := by rw [mul_pow, dd_sq h2', pp, Dl]; ring
  have D0 : 0 < Dl r := P.D0
  have D1 : Dl r ≤ 0.27 := by rw [Dl]; linarith
  have L1 : 0.854 ≤ 2 * dd r := by nlinarith
  refine recP P (XA h1 h2) (by nlinarith) (by linarith) ?_ q0 hq
  have k : 1 - 2 * dd r ≤ Dl r / 1.854 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have k2 : 3 * Dl r ≤ (1 + r) / 2 * Dl r / pp r := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have k3 := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 0.181)
  refine le_trans ?_ k3
  rw [le_div_iff₀ (by norm_num)] at k; linarith

theorem recT (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) (q0 : 0 ≤ q) (hq : q * (1 / 2) ^ 2 < 1) : Rec (pT r) q := by
  have P := parT h1 h2
  obtain ⟨a, b⟩ := pp_facts h1 h2
  have hL := P.hL
  have L0 := P.L0
  have D0 : 0 < Dl r := P.D0
  have e : pp r = 1 / 4 - Dl r / 4 := by rw [pp, Dl]; ring
  have P0 : 0 < 1 - pp r := by linarith
  rw [eq_div_iff P0.ne'] at hL
  have L1 : 0.888 ≤ 2 * be r := by nlinarith
  have L2 : 2 * be r ≤ 1 := by nlinarith
  refine recP P (XT h1 h2) (by norm_num) (by linarith) ?_ q0 hq
  have k2 : Dl r ≤ 1 / 4 * Dl r / pp r := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have k : 1 - 2 * be r ≤ 0.181 * Dl r := by
    have : (1 - 2 * be r) * (1 + 2 * be r) * (1 - pp r) = Dl r / 4 := by rw [e] at hL ⊢; linear_combination -hL
    have : (1 - 2 * be r) * (1.888 * (3 / 4)) ≤ (1 - 2 * be r) * ((1 + 2 * be r) * (1 - pp r)) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    linarith
  linarith

end
end Every.Band.Dual.Nrm
