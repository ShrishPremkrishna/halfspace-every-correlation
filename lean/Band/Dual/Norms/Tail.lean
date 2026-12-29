import Band.Dual.Norms.Mink

/-! # `𝒯(q)` of `Pure`: the integral of `x |W| e^(q x²/2)` from `U_0 = 15/4` -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Filter Topology
noncomputable section
variable {A z p q L h D s : ℝ}

theorem tail_one (hA : 0 < A) : IntegrableOn (fun x => x * exp (-(A * x ^ 2 / 2))) (Set.Ioi (15 / 4)) ∧
    ∫ x in Set.Ioi (15 / 4 : ℝ), x * exp (-(A * x ^ 2 / 2)) = exp (-A * Yo / 2) / A := by
  have i := (Every.Need.pow_int hA 1).mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 15 / 4))
  simp only [pow_one] at i
  refine ⟨i, ?_⟩
  have hd (x : ℝ) : HasDerivAt (fun x => -(exp (-(A * x ^ 2 / 2)) / A)) (x * exp (-(A * x ^ 2 / 2))) x :=
    ((Every.Need.dgauss A x).div_const A).neg.congr_deriv (by field_simp)
  have i0 : IntegrableOn (fun x => -(exp (-(A * x ^ 2 / 2)) / A)) (Set.Ioi (15 / 4)) := by
    have : IntegrableOn (_ : ℝ → ℝ) _ volume := (Every.Need.pow_int hA 0).mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 15 / 4))
    exact IntegrableOn.congr_fun (this.const_mul (-1 / A)) (fun x _ => by ring) measurableSet_Ioi
  have k := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 15 / 4) (fun x _ => hd x) i
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 15 / 4) (fun x _ => hd x) i i0)
  rw [k, Yo]; simp only [zero_sub, neg_neg]; congr 2; ring

theorem tail_three (hA : 0 < A) : IntegrableOn (fun x => x ^ 3 * exp (-(A * x ^ 2 / 2))) (Set.Ioi (15 / 4)) ∧
    ∫ x in Set.Ioi (15 / 4 : ℝ), x ^ 3 * exp (-(A * x ^ 2 / 2)) = exp (-A * Yo / 2) / A * (Yo + 2 / A) := by
  have sub : Set.Ioi (15 / 4 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by norm_num)
  have i := (Every.Need.pow_int hA 3).mono_set sub
  refine ⟨i, ?_⟩
  have hd (x : ℝ) : HasDerivAt (fun x => -((x ^ 2 + 2 / A) * exp (-(A * x ^ 2 / 2)) / A)) (x ^ 3 * exp (-(A * x ^ 2 / 2))) x :=
    ((((hasDerivAt_pow 2 x).add_const (2 / A)).mul (Every.Need.dgauss A x)).div_const A).neg.congr_deriv (by push_cast; field_simp; ring)
  have i0 : IntegrableOn (fun x => -((x ^ 2 + 2 / A) * exp (-(A * x ^ 2 / 2)) / A)) (Set.Ioi (15 / 4)) := by
    have a : IntegrableOn (_ : ℝ → ℝ) _ volume := (Every.Need.pow_int hA 2).mono_set sub
    have b : IntegrableOn (_ : ℝ → ℝ) _ volume := (Every.Need.pow_int hA 0).mono_set sub
    refine IntegrableOn.congr_fun ((a.const_mul (-1 / A)).add (b.const_mul (-2 / A ^ 2))) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; field_simp; ring
  have k := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 15 / 4) (fun x _ => hd x) i
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 15 / 4) (fun x _ => hd x) i i0)
  rw [k, Yo]; simp only [zero_sub, neg_neg]
  rw [show -(A * (15 / 4 : ℝ) ^ 2 / 2) = -A * (15 / 4) ^ 2 / 2 by ring]; ring

/-- What `Pure` uses of the tail. -/
def TailB (M : Mo) (q : ℝ) : Prop := IntegrableOn (fun x => x * |M.W x| * exp (q * x ^ 2 / 2)) (Set.Ioi (15 / 4)) ∧
  ∀ s, 0 < s → 2 * Ko / (Yo * s) * (∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp (q * x ^ 2 / 2)) ≤ M.tl q s

theorem exp_join (hz : 0 < z) (x : ℝ) : exp (-x ^ 2 / (2 * z ^ 2)) * exp (q * x ^ 2 / 2) = exp (-((1 / z ^ 2 - q) * x ^ 2 / 2)) := by
  rw [← exp_add]; congr 1; field_simp; ring

theorem tailO (hz : 0 < z) (hq : q * z ^ 2 < 1) : TailB (oneM z) q := by
  have hA : 0 < 1 / z ^ 2 - q := by rw [sub_pos, lt_div_iff₀ (by positivity)]; exact hq
  obtain ⟨i, v⟩ := tail_one hA
  have e (x : ℝ) : x * |(oneM z).W x| * exp (q * x ^ 2 / 2) = 1 / z * (x * exp (-((1 / z ^ 2 - q) * x ^ 2 / 2))) := by
    rw [abs_of_nonneg (oneW hz x), ← exp_join hz]; simp only [oneM]; ring
  refine ⟨by simp only [e]; exact i.const_mul _, fun s hs => le_of_eq ?_⟩
  simp only [e]; rw [integral_const_mul, v]; simp only [oneM]; ring

theorem W_up (P : Par z p L h D) {x : ℝ} : (pairM z p L h D).W x ≤ L / z * exp (-x ^ 2 / (2 * z ^ 2)) / D ∧
    (pairM z p L h D).W x ≤ L / z * exp (-x ^ 2 / (2 * z ^ 2)) * (h * x ^ 2 / (2 * p * z ^ 2)) := by
  have z0 := P.z0; have L0 := P.L0; have D0 := P.D0; have p1 := P.p1; have p0 := P.p0; have h0 := P.h0
  have d0 := sqrt_pos.2 p0
  have e' := exp_pos (-x ^ 2 / (2 * z ^ 2))
  constructor
  · simp only [pairM]
    refine div_le_div_of_nonneg_right ?_ D0.le
    have : 0 ≤ 1 / √p * exp (-x ^ 2 / (2 * p)) := by positivity
    linarith
  · have e1 : exp (-x ^ 2 / (2 * p)) = exp (-x ^ 2 / (2 * z ^ 2)) * exp (-(x ^ 2 * (h * D) / (2 * p * z ^ 2))) := by
      rw [← exp_add, ← P.hh]; congr 1; field_simp; ring
    have e2 := add_one_le_exp (-(x ^ 2 * (h * D) / (2 * p * z ^ 2)))
    have k : L / z ≤ 1 / √p := by
      rw [div_le_div_iff₀ z0 d0, one_mul]
      refine le_of_sq_le_sq ?_ z0.le
      rw [mul_pow, sq_sqrt p0.le, P.hL, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [P.lt]
    simp only [pairM]
    rw [e1, div_le_iff₀ D0]
    have k2 : L / z * (exp (-x ^ 2 / (2 * z ^ 2)) * (1 - x ^ 2 * (h * D) / (2 * p * z ^ 2))) ≤ 1 / √p * (exp (-x ^ 2 / (2 * z ^ 2)) * exp (-(x ^ 2 * (h * D) / (2 * p * z ^ 2)))) := by
      calc _ ≤ L / z * (exp (-x ^ 2 / (2 * z ^ 2)) * exp (-(x ^ 2 * (h * D) / (2 * p * z ^ 2)))) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have e3 : L / z * exp (-x ^ 2 / (2 * z ^ 2)) * (h * x ^ 2 / (2 * p * z ^ 2)) * D = L / z * (exp (-x ^ 2 / (2 * z ^ 2)) * (x ^ 2 * (h * D) / (2 * p * z ^ 2))) := by ring
    rw [e3]; linarith

theorem tailP (P : Par z p L h D) (hX : XP z p L h ≤ 0.51) (hq : q * z ^ 2 < 1) : TailB (pairM z p L h D) q := by
  have z0 := P.z0; have L0 := P.L0; have D0 := P.D0; have p1 := P.p1; have p0 := P.p0; have h0 := P.h0
  have hA : 0 < 1 / z ^ 2 - q := by rw [sub_pos, lt_div_iff₀ (by positivity)]; exact hq
  obtain ⟨i1, v1⟩ := tail_one hA
  obtain ⟨i3, v3⟩ := tail_three hA
  have x0 (x : ℝ) (hx : x ∈ Set.Ioi (15 / 4 : ℝ)) : 0 < x ∧ 0 ≤ (pairM z p L h D).W x := by
    have : (15 / 4 : ℝ) < x := hx
    exact ⟨by linarith, W_pos P (hX.trans (by nlinarith))⟩
  have b1 (x : ℝ) (hx : x ∈ Set.Ioi (15 / 4 : ℝ)) : x * |(pairM z p L h D).W x| * exp (q * x ^ 2 / 2) ≤ L / z / D * (x * exp (-((1 / z ^ 2 - q) * x ^ 2 / 2))) := by
    obtain ⟨a, b⟩ := x0 x hx
    rw [abs_of_nonneg b, ← exp_join z0]
    calc _ ≤ x * (L / z * exp (-x ^ 2 / (2 * z ^ 2)) / D) * exp (q * x ^ 2 / 2) := by gcongr; exact (W_up P).1
      _ = _ := by ring
  have b3 (x : ℝ) (hx : x ∈ Set.Ioi (15 / 4 : ℝ)) : x * |(pairM z p L h D).W x| * exp (q * x ^ 2 / 2) ≤ L / z * (h / (2 * p * z ^ 2)) * (x ^ 3 * exp (-((1 / z ^ 2 - q) * x ^ 2 / 2))) := by
    obtain ⟨a, b⟩ := x0 x hx
    rw [abs_of_nonneg b, ← exp_join z0]
    calc _ ≤ x * (L / z * exp (-x ^ 2 / (2 * z ^ 2)) * (h * x ^ 2 / (2 * p * z ^ 2))) * exp (q * x ^ 2 / 2) := by gcongr; exact (W_up P).2
      _ = _ := by ring
  have i : IntegrableOn (fun x => x * |(pairM z p L h D).W x| * exp (q * x ^ 2 / 2)) (Set.Ioi (15 / 4)) := by
    refine Integrable.mono' (i1.const_mul (L / z / D)) ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
    · have := W_cont z p L h D
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [norm_of_nonneg (by have := (x0 x hx).1; positivity)]; exact b1 x hx
  refine ⟨i, fun s hs => ?_⟩
  have c1 := setIntegral_mono_on i (i1.const_mul (L / z / D)) measurableSet_Ioi b1
  have c3 := setIntegral_mono_on i (i3.const_mul (L / z * (h / (2 * p * z ^ 2)))) measurableSet_Ioi b3
  rw [integral_const_mul, v1] at c1
  rw [integral_const_mul, v3] at c3
  have Y := Yo_pos
  have K := Ko_pos
  change _ ≤ tlP z p L h D q s
  rw [tlP]
  have c := le_min c3 c1
  calc _ ≤ 2 * Ko / (Yo * s) * min (L / z * (h / (2 * p * z ^ 2)) * (exp (-(1 / z ^ 2 - q) * Yo / 2) / (1 / z ^ 2 - q) * (Yo + 2 / (1 / z ^ 2 - q)))) (L / z / D * (exp (-(1 / z ^ 2 - q) * Yo / 2) / (1 / z ^ 2 - q))) :=
        mul_le_mul_of_nonneg_left c (by positivity)
    _ = _ := by
      simp only
      rw [div_mul_eq_mul_div]
      congr 3
      · ring
      · ring

end
end Every.Band.Dual.Nrm
