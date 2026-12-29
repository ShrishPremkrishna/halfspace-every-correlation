import Band.Dual.Norms.Mixed2

/-! # `Mixed` for the sparse pair -/
namespace Every.Band.Dual.Nrm
open Real Finset Noise MeasureTheory Every.Erasure OP
noncomputable section
variable {n : ℕ} {m C z r p : ℝ} {v : Fin n → ℝ}

theorem mu_abs (hm : 1 ≤ m) (w : ℝ) : |mu m w| ≤ exp (w / 2) := by
  have m0 : 0 < m := by linarith
  have h : √(1 / m * (1 - 1 / m)) ≤ 1 / 2 := by
    rw [sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg (1 / m - 1 / 2)]
  have a := cos_le_one √(m * w)
  have b := neg_one_le_cos √(m * w)
  rw [mu, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith)), mul_assoc]
  exact mul_le_of_le_one_right (exp_pos _).le (by nlinarith [sqrt_nonneg (1 / m * (1 - 1 / m))])

theorem GXT_abs (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) (S T : Finset (Fin n)) (x : ℝ) : |GX m v S T x| ≤ exp (1 * x ^ 2 / 2) := by
  have e : exp (1 * x ^ 2 / 2) = ∏ i, exp (v i ^ 2 * x ^ 2 / 2) := by rw [← exp_sum, ← sum_div, ← sum_mul, hv]
  rw [GX, abs_prod, e]
  refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · exact Tl_abs _ _
  · exact mu_abs hm _
  · exact Fl_abs hm _

theorem cof_mix (hz : 0 < z) (hz1 : z < 1) (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) {S T : Finset (Fin n)} {l : ℕ} (hS : S.card = 2 * l + 1) :
    IntegrableOn (xI (oneM z).W m v (S, T)) (Set.Ioi 0) ∧ cof m z v S T = (-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), xI (oneM z).W m v (S, T) x := by
  have z2 : z ^ 2 < 1 := by nlinarith
  obtain ⟨a, -⟩ := one_mom hz (by linarith : 1 * z ^ 2 < 1) l
  have cg := GX_cont m v S T
  have cw := oneW_cont z
  have i : IntegrableOn (fun x => (oneM z).W x * x ^ (S.card - 1) * GX m v S T x) (Set.Ioi 0) := by
    rw [hS, Nat.add_sub_cancel]
    refine Integrable.mono' a (by fun_prop : Continuous _).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
    have x0 : (0 : ℝ) < x := hx
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (oneW hz x), abs_of_nonneg (by positivity : 0 ≤ x ^ (2 * l))]
    calc _ ≤ (oneM z).W x * x ^ (2 * l) * exp (1 * x ^ 2 / 2) := mul_le_mul_of_nonneg_left (GXT_abs hm hv S T x) (mul_nonneg (oneW hz x) (by positivity))
      _ = _ := by ring
  have e (x : ℝ) : xI (oneM z).W m v (S, T) x = Ko * (∏ i ∈ S, v i) * ((oneM z).W x * x ^ (S.card - 1) * GX m v S T x) := by rw [xI]; ring
  constructor
  · rw [show xI (oneM z).W m v (S, T) = _ from funext e]; exact i.const_mul _
  · simp only [e]; rw [integral_const_mul, cof, show (S.card - 1) / 2 = l by omega]; simp only [oneM]; ring

theorem cq_pair (p : ℝ) (z : ℝ) (L : ℝ) (d : ℝ) (v : Fin n → ℝ) (S T : Finset (Fin n)) :
    cq p (fun I x => hs p d v I x - L * hs p z v I x) S T = cq p (hs p d v) S T - L * cq p (hs p z v) S T := by
  have e : cq p (hs p d v) S T - L * cq p (hs p z v) S T = cq p (hs p d v) S T + -L * cq p (hs p z v) S T := by ring
  rw [e, cq, cq, cq, ← EQ_mul_left, ← EQ_add]
  exact EQ_congr fun I x => by ring

theorem ex_odd (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) (hv : ∑ i, v i ^ 2 = 1) {S T : Finset (Fin n)} (hS : Odd S.card) (hST : Disjoint S T) :
    ex r v S T ^ 2 = Dl r ^ 2 * (∫ x in Set.Ioi (0 : ℝ), xI (pT r).W (mm r) v (S, T) x) ^ 2 := by
  obtain ⟨l, hl⟩ := hS
  obtain ⟨a, b⟩ := pp_facts h1 h2
  obtain ⟨d0, d1⟩ := dd_box h1 h2
  obtain ⟨m4, -⟩ := mm_box h1 h2
  have m1 : 1 ≤ mm r := by linarith
  have D0 := (parT h1 h2).D0
  have p0 : 0 < pp r := by linarith
  obtain ⟨i1, e1⟩ := cof_mix d0 d1 m1 hv (T := T) hl
  obtain ⟨i2, e2⟩ := cof_mix (z := 1 / 2) (by norm_num) (by norm_num) m1 hv (T := T) hl
  have k1 := (coef n v (dd r) S T hv d0 d1 ⟨l, hl⟩ hST).2 (pp r) p0 (by linarith)
  have k2 := (coef n v (1 / 2) S T hv (by norm_num) (by norm_num) ⟨l, hl⟩ hST).2 (pp r) p0 (by linarith)
  have j : (∫ x in Set.Ioi (0 : ℝ), xI (oneM (dd r)).W (mm r) v (S, T) x) - 2 * be r * ∫ x in Set.Ioi (0 : ℝ), xI (oneM (1 / 2)).W (mm r) v (S, T) x = -Dl r * ∫ x in Set.Ioi (0 : ℝ), xI (pT r).W (mm r) v (S, T) x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : -Dl r * (pT r).W x = (oneM (dd r)).W x - 2 * be r * (oneM (1 / 2)).W x := by
      simp only [pT, pairM, oneM]; rw [dd_sq h2, dd]; field_simp; ring
    simp only [xI]
    linear_combination (-1) * (Ko * (∏ i ∈ S, v i) * (x ^ (S.card - 1) * GX (mm r) v S T x)) * e
  have e : ex r v S T = (-1) ^ l * (-Dl r * ∫ x in Set.Ioi (0 : ℝ), xI (pT r).W (mm r) v (S, T) x) := by
    rw [ex, cq_pair, k1, k2]
    change cof (mm r) _ _ _ _ - 2 * be r * cof (mm r) _ _ _ _ = _
    rw [e1, e2, ← j]; ring
  rw [e, mul_pow, ← pow_mul, mul_comm l, pow_mul]; norm_num; ring

theorem ex_even (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) {S T : Finset (Fin n)} (hS : ¬Odd S.card) (hST : Disjoint S T) : ex r v S T = 0 := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  obtain ⟨d0, d1⟩ := dd_box h1 h2
  rw [ex, cq_pair, cq_even (by linarith) d0 d1 hS hST, cq_even (by linarith) (by norm_num) (by norm_num) hS hST]; ring

/-! ## The terms -/

theorem qX_le (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) (hC : C ≤ 0.005) : 0 ≤ qX r C ∧ qX r C ≤ 0.024 := by
  have s := sC hC
  have s0 := sqrt_nonneg C
  obtain ⟨m4, -⟩ := mm_box h1 h2
  have k : max 0 (1 / 2 - mm r / 12) ≤ 1 / 6 := max_le (by norm_num) (by linarith)
  have k0 : 0 ≤ max 0 (1 / 2 - mm r / 12) := le_max_left _ _
  rw [qX]; exact ⟨by positivity, by nlinarith⟩

/-- The bracket of `Mixed`. -/
def bX (r C : ℝ) (l : ℕ) : ℝ := (pT r).ab (qX r C) (l + 1) + eX r C * (pT r).ab (qX r C) (l + 3) + 1.6 * eX r C ^ 2 * (pT r).ab (qX r C) (l + 5)
theorem tX_eq (r C : ℝ) (l : ℕ) : tX r C l = bX r C l ^ 2 * 2 ^ (2 * l) / ((2 * l + 1).factorial : ℝ) := rfl
theorem tX_nonneg (r C : ℝ) (l : ℕ) : 0 ≤ tX r C l := by rw [tX_eq]; positivity

theorem ratX (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) (hC : C ≤ 0.005) (he : 0 ≤ eX r C) {l : ℕ} (hl : 9 ≤ l) : tX r C (l + 1) ≤ 3 / 4 * tX r C l := by
  obtain ⟨q0, q1⟩ := qX_le h1 h2 hC
  have l0 : (9 : ℝ) ≤ l := by exact_mod_cast hl
  have R := recT (q := qX r C) h1 h2 q0 (by linarith)
  set q := qX r C with hq
  have ζ : (pT r).Z / (1 - q * (pT r).Z) ≤ 0.26 := by
    change (1 / 2 : ℝ) ^ 2 / (1 - q * (1 / 2) ^ 2) ≤ 0.26
    rw [div_le_iff₀ (by linarith)]; linarith
  have st (i : ℕ) (h7 : 7 ≤ i) (hi : i ≤ l + 5) : 0 ≤ (pT r).ab q i ∧ (pT r).ab q (i + 1) ≤ 0.26 * (2 * l + 14) * (pT r).ab q i := by
    obtain ⟨a, b⟩ := R i h7
    refine ⟨a, b.trans (mul_le_mul_of_nonneg_right ?_ a)⟩
    have hi' : (i : ℝ) ≤ l + 5 := by exact_mod_cast hi
    calc _ ≤ (2 * (i : ℝ) + 4) * 0.26 := mul_le_mul_of_nonneg_left ζ (by positivity)
      _ ≤ _ := by linarith
  obtain ⟨a1, b1⟩ := st (l + 1) (by omega) (by omega)
  obtain ⟨a3, b3⟩ := st (l + 3) (by omega) (by omega)
  obtain ⟨a5, b5⟩ := st (l + 5) (by omega) (by omega)
  have a1' := (R (l + 1 + 1) (by omega)).1
  have a3' := (R (l + 3 + 1) (by omega)).1
  have a5' := (R (l + 5 + 1) (by omega)).1
  have B : bX r C (l + 1) ≤ 0.26 * (2 * l + 14) * bX r C l := by
    rw [bX, bX, ← hq, show l + 1 + 3 = l + 3 + 1 by ring, show l + 1 + 5 = l + 5 + 1 by ring]
    have := mul_le_mul_of_nonneg_left b3 he
    have := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ 1.6 * eX r C ^ 2)
    linarith
  have B0 : 0 ≤ bX r C (l + 1) := by
    rw [bX, ← hq, show l + 1 + 3 = l + 3 + 1 by ring, show l + 1 + 5 = l + 5 + 1 by ring]; positivity
  have f0 : (0 : ℝ) < ((2 * l + 1).factorial : ℝ) := by positivity
  rw [tX_eq, tX_eq, fac_step, div_le_iff₀ (by positivity)]
  have k := pow_le_pow_left₀ B0 B 2
  have e : 3 / 4 * (bX r C l ^ 2 * 2 ^ (2 * l) / ((2 * l + 1).factorial : ℝ)) * ((2 * l + 3) * (2 * l + 2) * ((2 * l + 1).factorial : ℝ)) = 2 ^ (2 * l) * (3 / 4 * ((2 * l + 3) * (2 * l + 2)) * bX r C l ^ 2) := by field_simp
  rw [e, show 2 * (l + 1) = 2 * l + 2 by ring, pow_add, show bX r C (l + 1) ^ 2 * (2 ^ (2 * l) * 2 ^ 2) = 2 ^ (2 * l) * (4 * bX r C (l + 1) ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have n : 4 * (0.26 * (2 * (l : ℝ) + 14)) ^ 2 ≤ 3 / 4 * ((2 * l + 3) * (2 * l + 2)) := by nlinarith
  have := mul_le_mul_of_nonneg_right n (sq_nonneg (bX r C l))
  nlinarith

/-- The moments of the marked vector. -/
theorem mψ_int (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) (hC : C ≤ 0.005) (he : 0 ≤ eX r C) (κ : ℝ) (l : ℕ) :
    IntegrableOn (fun x => x ^ (2 * l) * mψ (mm r) κ (qX r C) (eX r C) x * |(pT r).W x|) (Set.Ioi 0) ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * l) * mψ (mm r) κ (qX r C) (eX r C) x * |(pT r).W x|) ≤ √((mm r - 1) * κ) / 2 * bX r C l := by
  obtain ⟨q0, q1⟩ := qX_le h1 h2 hC
  have G : Good (pT r) := (useT (C := C) h1 h2).g
  have hz : qX r C * (pT r).Z < 1 := by change qX r C * (1 / 2) ^ 2 < 1; linarith
  obtain ⟨i1, b1⟩ := abs_mom G q0 hz (l + 1)
  obtain ⟨i3, b3⟩ := abs_mom G q0 hz (l + 3)
  obtain ⟨i5, b5⟩ := abs_mom G q0 hz (l + 5)
  set a := √((mm r - 1) * κ) / 2 with ha
  have a0 : 0 ≤ a := by positivity
  set e := eX r C with he'
  have E (x : ℝ) : x ^ (2 * l) * mψ (mm r) κ (qX r C) e x * |(pT r).W x| = a * (x ^ (2 * (l + 1)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x| + e * (x ^ (2 * (l + 3)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x|) + 1.6 * e ^ 2 * (x ^ (2 * (l + 5)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x|)) := by
    rw [mψ, ← ha]; ring
  have j3 := i3.const_mul e
  have j5 := i5.const_mul (1.6 * e ^ 2)
  have j13 := i1.add j3
  simp only [E]
  refine ⟨(j13.add j5).const_mul a, ?_⟩
  have s : ∫ x in Set.Ioi (0 : ℝ), (x ^ (2 * (l + 1)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x| + e * (x ^ (2 * (l + 3)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x|) + 1.6 * e ^ 2 * (x ^ (2 * (l + 5)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x|)) =
      (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (l + 1)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x|) + e * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (l + 3)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x|) + 1.6 * e ^ 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (l + 5)) * exp (qX r C * x ^ 2 / 2) * |(pT r).W x| := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 j3]; exact integral_add j13 j5
  rw [integral_const_mul, s, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ a0
  have := mul_le_mul_of_nonneg_left b3 he
  have := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ 1.6 * e ^ 2)
  rw [bX]; linarith

theorem half_sqrt (X : ℝ) : √X / 2 = √(X / 2 ^ 2) := by rw [sqrt_div' X (by norm_num), sqrt_sq (by norm_num)]

theorem mixed : Mixed := by
  intro n v r C hD hv
  have h1 := hD.lo
  have h2 := hD.hi
  obtain ⟨a, b⟩ := pp_facts h1 h2
  obtain ⟨m4, m20⟩ := mm_box h1 h2
  have b0 := B4_pos hv.1
  have m1 : 1 ≤ mm r := by linarith
  have et0 : 0 < et r := by rw [et]; exact div_pos (by linarith) (by linarith)
  set κ := 1 / et r with hκ
  have κ0 : 0 < κ := by positivity
  have im : 1 / mm r = pp r := by rw [mm, one_div_one_div]
  have c1 : (1 - 1 / mm r) * (κ - 1) = (1 - pp r) / r := by
    have : κ - 1 = 1 / r := by rw [hκ, et, one_div_div, div_sub_one (by linarith)]; congr 1; rw [pp]; ring
    rw [im, this]; ring
  have c2 : 1 ≤ (1 - pp r) / r := by rw [le_div_iff₀ (by linarith), pp]; linarith
  have c3 : (1 - pp r) / r ≤ 1.5 := by rw [div_le_iff₀ (by linarith), pp]; linarith
  have he : eX r C = C * (mm r / 24 + (1 + (mm r - 1) * κ) / 8) := by rw [eX, hκ]; ring
  have he0 : 0 ≤ eX r C := by
    rw [he]; have := mul_nonneg (by linarith : 0 ≤ mm r - 1) κ0.le; have := hD.pos; positivity
  have he2 : eX r C * Yo ^ 2 ≤ 2.46 := hD.mix
  have P := parT h1 h2
  have near (l : ℕ) := mix_lvl (M := pT r) (C := C) (m := mm r) (κ := κ) (q := qX r C) (e := eX r C) (W_cont _ _ _ _ _) κ0 he0 hv.1 l
    (fun x hx => mix_near m4 m20 κ0.le hv.1 hv.2 hD.far he rfl he2 hx l) (mψ_int h1 h2 hD.cap he0 κ l).1 (mψ_int h1 h2 hD.cap he0 κ l).2
  have mk : 0 ≤ (mm r - 1) * κ := mul_nonneg (by linarith) κ0.le
  have k := mix_assemble (M := pT r) (C := C) (m := mm r) (κ := κ) (c := (1 - pp r) / r) (W_cont _ _ _ _ _) (tailP P (XT h1 h2) (by linarith)) m1 κ0 c1 c2 hv.1 hv.2
    (t := fun l => (mm r - 1) * κ / 4 * tX r C l) (fun l => mul_nonneg (by positivity) (tX_nonneg r C l)) (fun l => (near l).1)
    (fun l => by
      refine (mul_le_mul_of_nonneg_left (near l).2 (by positivity)).trans (le_of_eq ?_)
      rw [tX_eq, mul_pow, div_pow, sq_sqrt mk]; ring)
  have lhs : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, 2 ^ (S.card - 1) * κ ^ T.card * ex r v S T ^ 2 =
      Dl r ^ 2 * ∑ P ∈ Px n, 2 ^ (P.1.card - 1) * (κ ^ P.2.card * (∫ x in Set.Ioi (0 : ℝ), xI (pT r).W (mm r) v P x) ^ 2) := by
    rw [mul_sum, Px, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : T.Nonempty ∧ Disjoint S T
    · by_cases hS : Odd S.card
      · rw [ite_eq_left hT, ite_eq_left ⟨hS, hT⟩, ex_odd h1 h2 hv.1 hS hT.2]; ring
      · rw [ite_eq_left hT, ite_eq_right fun h => hS h.1, ex_even h1 h2 hS hT.2]; ring
    · rw [ite_eq_right hT, ite_eq_right fun h => hT h.2]
  rw [lhs]
  have U := useT (C := C) h1 h2
  have tl0 : 0 ≤ (pT r).tl (1 + (1 - pp r) / r) √C := tl_nonneg (tailP P (XT h1 h2) (by linarith)) (sqrt_pos.2 hD.pos)
  have g := geom (t := tX r C) (ρ := 3 / 4) (c := 4) 9 (tX_nonneg r C) (fun l hl => ratX h1 h2 hD.cap he0 hl) (by norm_num) (by norm_num) (n + 1)
  have fin : √(∑ l ∈ range (n + 1), (mm r - 1) * κ / 4 * tX r C l) ≤ √((∑ l ∈ range 9, tX r C l + 4 * tX r C 9) * (mm r - 1) / et r) / 2 := by
    rw [← mul_sum, half_sqrt]
    refine sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (mm r - 1) * κ / 4)
    refine this.trans (le_of_eq ?_)
    rw [hκ]; ring
  have k2 := k.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add fin le_rfl) 2) b0.le)
  calc _ ≤ Dl r ^ 2 * (nX r C ^ 2 * B4 v) := mul_le_mul_of_nonneg_left k2 (sq_nonneg _)
    _ = _ := by ring

end
end Every.Band.Dual.Nrm
