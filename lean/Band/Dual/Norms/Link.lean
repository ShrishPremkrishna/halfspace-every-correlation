import Band.Dual.Norms.Coef
import Band.Dual.Norms.Assemble

/-! # From `Coef` to the errors: `eo`, `es` as one integral, zero at even sets -/
namespace Every.Band.Dual.Nrm
open Real Finset Noise MeasureTheory Every.Erasure OP
noncomputable section
variable {n : ℕ} {m p z : ℝ} {v : Fin n → ℝ}

theorem Fl_abs (hm : 1 ≤ m) (w : ℝ) : |Fl m w| ≤ exp (w / 2) := by
  have m0 : 0 < m := by linarith
  have a := cos_le_one √(m * w)
  have b := neg_one_le_cos √(m * w)
  have c0 : 0 ≤ (1 - cos √(m * w)) / m := div_nonneg (by linarith) m0.le
  have c1 : (1 - cos √(m * w)) / m ≤ 2 := by rw [div_le_iff₀ m0]; linarith
  rw [Fl, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_le.2 ⟨by linarith, by linarith⟩)
theorem Tl_abs (m w : ℝ) : |Tl m w| ≤ exp (w / 2) := by
  rw [Tl, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_le.2 ⟨neg_one_le_sinc _, sinc_le_one _⟩)

theorem GX_abs (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) (S : Finset (Fin n)) (x : ℝ) : |GX m v S ∅ x| ≤ exp (1 * x ^ 2 / 2) := by
  have e : exp (1 * x ^ 2 / 2) = ∏ i, exp (v i ^ 2 * x ^ 2 / 2) := by rw [← exp_sum, ← sum_div, ← sum_mul, hv]
  rw [GX_empty, abs_prod, e]
  refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · exact Tl_abs _ _
  · exact Fl_abs hm _

theorem oneW_cont (z : ℝ) : Continuous (oneM z).W := by simp only [oneM]; fun_prop

/-- The two halves of the error integrand are integrable. -/
theorem pieces (hz : 0 < z) (hz1 : z < 1) (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} {l : ℕ} (hS : S.card = 2 * l + 1) :
    IntegrableOn (fun x => (oneM z).W x * x ^ (S.card - 1) * GX m v S ∅ x) (Set.Ioi 0) ∧
    IntegrableOn (fun x => (oneM z).W x * x ^ (S.card - 1)) (Set.Ioi 0) ∧
    Ko * (∫ x in Set.Ioi (0 : ℝ), (oneM z).W x * x ^ (S.card - 1)) = gz z 0 l := by
  have z2 : z ^ 2 < 1 := by nlinarith
  obtain ⟨a, -⟩ := one_mom hz (by linarith : 1 * z ^ 2 < 1) l
  have b := one_mom hz (q := 0) (by linarith) l
  have cg := GX_cont m v S ∅
  have cw := oneW_cont z
  have e (x : ℝ) : x ^ (2 * l) * exp (0 * x ^ 2 / 2) * (oneM z).W x = (oneM z).W x * x ^ (2 * l) := by rw [zero_mul, zero_div, exp_zero]; ring
  simp only [e] at b
  rw [hS, Nat.add_sub_cancel]
  refine ⟨?_, b.1, ?_⟩
  · refine Integrable.mono' a (by fun_prop : Continuous _).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
    have x0 : (0 : ℝ) < x := hx
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (oneW hz x), abs_of_nonneg (by positivity : 0 ≤ x ^ (2 * l))]
    calc _ ≤ (oneM z).W x * x ^ (2 * l) * exp (1 * x ^ 2 / 2) := mul_le_mul_of_nonneg_left (GX_abs hm hv S x) (mul_nonneg (oneW hz x) (by positivity))
      _ = _ := by ring
  · rw [b.2, mul_div_cancel₀ _ Ko_pos.ne']; rfl

/-- `Coef` less its reference. -/
theorem cof_err (hz : 0 < z) (hz1 : z < 1) (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} {l : ℕ} (hS : S.card = 2 * l + 1) :
    IntegrableOn (eI (oneM z).W m v S) (Set.Ioi 0) ∧ cof m z v S ∅ - z ^ (S.card - 1) * Hr v S = (-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), eI (oneM z).W m v S x := by
  obtain ⟨a, b, c⟩ := pieces hz hz1 hm hv hS
  have e (x : ℝ) : eI (oneM z).W m v S x = Ko * (∏ i ∈ S, v i) * ((oneM z).W x * x ^ (S.card - 1) * GX m v S ∅ x - (oneM z).W x * x ^ (S.card - 1)) := by rw [eI]; ring
  have o : Odd S.card := ⟨l, hS⟩
  have j : (S.card - 1) / 2 = l := by omega
  constructor
  · rw [show eI (oneM z).W m v S = _ from funext e]; exact (a.sub b).const_mul _
  · simp only [e]
    rw [integral_const_mul, integral_sub a b, cof, Hr, ite_eq_left o, j]
    have g : z ^ (S.card - 1) * (k0 * (-1) ^ l * ((S.card - 2).doubleFactorial : ℕ) * ∏ i ∈ S, v i) = (-1) ^ l * (∏ i ∈ S, v i) * gz z 0 l := by
      rw [gz, hS, Nat.add_sub_cancel, show 2 * l + 1 - 2 = 2 * l - 1 by omega, zero_mul, sub_zero, sqrt_one, div_one, div_one, ← pow_mul]; ring
    rw [g, ← c]; simp only [oneM]; ring

theorem im_even {k : ℕ} (h : ¬Odd k) : (Complex.I ^ k).im = 0 := by
  obtain ⟨l, rfl⟩ := Nat.not_odd_iff_even.1 h
  rw [← two_mul, pow_mul, Complex.I_sq, show ((-1 : ℂ)) ^ l = (((-1) ^ l : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem cq_even (hp : 0 < p) (hz : 0 < z) (hz1 : z < 1) {S T : Finset (Fin n)} (hS : ¬Odd S.card) (hST : Disjoint S T) : cq p (hs p z v) S T = 0 := by
  have hl : 0 < ell z := by
    rw [ell, one_div, inv_pow, sub_pos, one_lt_inv₀ (by positivity)]; nlinarith
  have hi (I : Finset (Fin n)) (x : Cube n) := ((Every.Need.psi_int hl (zq p v I x)).const_mul (YS p S I x * ZS p T I * (Ko / z)))
  have k := (EQ_integral (p := p) hi).2
  have a : cq p (hs p z v) S T = EQ p fun I x => ∫ t in Set.Ioi (0 : ℝ), YS p S I x * ZS p T I * (Ko / z) * (exp (-(ell z * t ^ 2 / 2)) * (sin (t * zq p v I x) / t)) :=
    EQ_congr fun I x => by rw [integral_const_mul, hs, Every.Band.Dual.hz, psi, Ko]; ring
  rw [a, ← k]
  refine (integral_congr_ae (.of_forall fun t => ?_)).trans (integral_zero _ _)
  have b : (EQ p fun I x => YS p S I x * ZS p T I * (Ko / z) * (exp (-(ell z * t ^ 2 / 2)) * (sin (t * zq p v I x) / t))) =
      Ko / z * exp (-(ell z * t ^ 2 / 2)) / t * EQ p fun I x => sin (t * zq p v I x) * (YS p S I x * ZS p T I) := by
    rw [← EQ_mul_left]; exact EQ_congr fun I x => by ring
  rw [b, mean_sin hp t v hST, im_even hS, zero_mul, mul_zero]

/-- The ordinary cube is the sparse one at `p = 1`. -/
theorem ho_cq (z : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : coeff (ho z v) S = cq 1 (hs 1 z v) S ∅ := by
  rw [cq, EQ, EI_one_eq, coeff]
  refine Ex_congr fun x => ?_
  have a : zq 1 v univ x = lin v x := by rw [zq, sqrt_one, div_one]; congr 1; funext i; simp [restr]
  have b : YS 1 S univ x = walsh S x := by simp [YS, Yv, walsh]
  rw [ho, hs, a, b, ZS, prod_empty, mul_one]

theorem eo_odd (hz : 0 < z) (hz1 : z < 1) (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} {l : ℕ} (hS : S.card = 2 * l + 1) :
    eo z v S = (-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), eI (oneM z).W 1 v S x := by
  rw [eo, (coef n v z S ∅ hv hz hz1 ⟨l, hS⟩ (disjoint_empty_right S)).1]; exact (cof_err hz hz1 le_rfl hv hS).2
theorem eo_even (hz : 0 < z) (hz1 : z < 1) {S : Finset (Fin n)} (hS : ¬Odd S.card) : eo z v S = 0 := by
  rw [eo, Hr, ite_eq_right hS, mul_zero, sub_zero, ho_cq, cq_even one_pos hz hz1 hS (disjoint_empty_right S)]
theorem es_odd (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z) (hz1 : z < 1) (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} {l : ℕ} (hS : S.card = 2 * l + 1) :
    es p z v S = (-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), eI (oneM z).W (1 / p) v S x := by
  rw [es, (coef n v z S ∅ hv hz hz1 ⟨l, hS⟩ (disjoint_empty_right S)).2 p hp hp1]
  exact (cof_err hz hz1 (by rw [le_div_iff₀ hp]; linarith) hv hS).2
theorem es_even (hp : 0 < p) (hz : 0 < z) (hz1 : z < 1) {S : Finset (Fin n)} (hS : ¬Odd S.card) : es p z v S = 0 := by
  rw [es, Hr, ite_eq_right hS, mul_zero, sub_zero, cq_even hp hz hz1 hS (disjoint_empty_right S)]

/-- A pair: `d` less `L` times `z` is `-Δ` times the pair weight. -/
theorem pair_err {L h D : ℝ} (hD : D ≠ 0) (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z) (hz1 : z < 1) (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} {l : ℕ} (hS : S.card = 2 * l + 1) :
    (∫ x in Set.Ioi (0 : ℝ), eI (oneM √p).W m v S x) - L * ∫ x in Set.Ioi (0 : ℝ), eI (oneM z).W m v S x = -D * ∫ x in Set.Ioi (0 : ℝ), eI (pairM z p L h D).W m v S x := by
  have s0 := sqrt_pos.2 hp
  have s1 : √p < 1 := by rw [sqrt_lt' one_pos]; linarith
  have a := (cof_err s0 s1 hm hv hS).1
  have b := (cof_err hz hz1 hm hv hS).1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub a (b.const_mul L)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : -D * (pairM z p L h D).W x = (oneM √p).W x - L * (oneM z).W x := by
    simp only [pairM, oneM]; rw [sq_sqrt hp.le]; field_simp; ring
  simp only [eI]
  linear_combination (-1) * (Ko * (∏ i ∈ S, v i) * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))) * e

end
end Every.Band.Dual.Nrm
