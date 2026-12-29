import Band.Dual.Signed.Kernel
import Band.Dual.Signed.Collide
import Band.Last
import Band.Need.ChiZero
import Erasure.Scalar.Sparse

/-! # The scalar terms as integrals, and the main terms with an abstract bound for the rest -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure OP MeasureTheory
noncomputable section
open Every.Need (gam)
open Every.Need (ray)
open Every.Need (clip)
variable {n : ℕ} {z : ℝ}

/-- `χ` of one number. -/
theorem chi_int (h0 : 0 < z) (h1 : z < 1) (y : ℝ) :
    chi z y = k0 * sig z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * y)) / t ^ 2 * gam (√(ell z) * t)) := by
  obtain ⟨hl, hs⟩ := ell_eq h0 h1
  have e : √(2 / π) / √(ell z) = k0 * sig z := by rw [hs, k0]; simp
  have k : 0 ≤ k0 * sig z := by rw [← e]; positivity
  rw [← chi_eq h0 h1, ← e, psi_eq, Every.Need.miss_diff hl, abs_mul, abs_of_nonneg (e ▸ k), ← Every.Need.miss_total]
  congr 1
  have c (w : ℝ) (hw : 0 ≤ w) : 0 ≤ (y - clip y w) * SignType.sign y ∧ (y - clip y w) * SignType.sign y = |y - clip y w| := by
    have : 0 ≤ (y - clip y w) * SignType.sign y := by
      unfold Every.Need.clip
      rcases lt_trichotomy y 0 with h | rfl | h
      · rw [sign_neg h]; simp only [SignType.coe_neg_one]
        rcases abs_cases (y + w) with h|h <;> rcases abs_cases (y - w) with k|k <;> linarith
      · simp
      · rw [sign_pos h]; simp only [SignType.coe_one]
        rcases abs_cases (y + w) with h|h <;> rcases abs_cases (y - w) with k|k <;> linarith
    refine ⟨this, ?_⟩
    rcases lt_trichotomy y 0 with h | rfl | h
    · rw [sign_neg h, SignType.coe_neg_one] at this ⊢; rw [abs_of_nonpos (by linarith)]; ring
    · simp [Every.Need.clip]
    · rw [sign_pos h, SignType.coe_one] at this ⊢; rw [abs_of_nonneg (by linarith)]; ring
  have q : ∫ u in Set.Ioi (0 : ℝ), ray u * |y - clip y (√(ell z) * u)| = (∫ u in Set.Ioi (0 : ℝ), ray u * (y - clip y (√(ell z) * u))) * SignType.sign y := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have := (c (√(ell z) * u) (mul_nonneg (sqrt_nonneg _) (le_of_lt hu))).2
    rw [← this]; ring
  have p : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), ray u * |y - clip y (√(ell z) * u)| :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (Every.Need.ray_nonneg hu) (abs_nonneg _)
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [sign_neg h] at q; simp only [SignType.coe_neg_one] at q; rw [abs_of_nonpos (by linarith)]; linarith
  · simp [Every.Need.clip]
  · rw [sign_pos h] at q; simp only [SignType.coe_one] at q; rw [abs_of_nonneg (by linarith)]; linarith

/-- The mean over the cube. -/
theorem chi_mean (h0 : 0 < z) (h1 : z < 1) (v : Fin n → ℝ) :
    IntegrableOn (fun t => (1 - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0) ∧
    Ex (fun x => chi z (lin v x)) = k0 * sig z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell z) * t)) := by
  refine ⟨(Every.Need.miss_mean (ell_eq h0 h1).1 v).1, ?_⟩
  have e (t : ℝ) : (1 - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell z) * t) = (∑ x : Cube n, (1 - cos (t * lin v x)) / t ^ 2 * gam (√(ell z) * t)) / 2 ^ n := by
    have h : Ex (fun x => 1 - cos (t * lin v x)) = 1 - ∏ i, cos (t * v i) := by
      have h0 := Ex_cos (fun i => t * v i) 0
      have h1 (x : Cube n) : lin (fun i => t * v i) x = t * lin v x := by simp only [lin, mul_sum, mul_assoc]
      simp only [add_zero, cos_zero, one_mul, h1] at h0
      rw [Ex_sub, Ex_const, h0]
    rw [← h, Ex, ← sum_mul, ← sum_div]; ring
  simp only [e, chi_int h0 h1]
  rw [Ex_mul_left, Ex_mul_left, integral_div, integral_finsetSum univ fun (x : Cube n) _ => Every.Need.miss_int (lin v x) (ell z)]; rfl

/-- The mean over the sparse cube. -/
theorem chi_meanS (h0 : 0 < z) (h1 : z < 1) (p : ℝ) (v : Fin n → ℝ) :
    IntegrableOn (fun t => (1 - Scalar.Pi v p t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0) ∧
    EQ p (fun I x => chi z (zq p v I x)) = k0 * sig z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - Scalar.Pi v p t) / t ^ 2 * gam (√(ell z) * t)) := by
  let a := fun I : Finset (Fin n) => fun i => restr v I i / √p
  have e : ∀ I x, zq p v I x = lin (a I) x := fun I x => by
    simp only [zq, lin, a, sum_div]; exact sum_congr rfl fun i _ => by ring
  have h2 (t : ℝ) : (1 - Scalar.Pi v p t) / t ^ 2 * gam (√(ell z) * t) = ∑ I, mu p I * ((1 - ∏ i, cos (t * a I i)) / t ^ 2 * gam (√(ell z) * t)) := by
    have h3 := EI_prod p (fun i => cos (t * (v i / √p))) fun _ => 1
    have h4 : Scalar.Pi v p t = EI p fun I => ∏ i, cos (t * a I i) := by
      rw [Scalar.Pi, prod_congr rfl fun i _ => show 1 - p * (1 - cos (t * (v i / √p))) = p * cos (t * (v i / √p)) + (1 - p) * 1 by ring, ← h3]
      refine EI_congr fun I => prod_congr rfl fun i _ => ?_
      simp only [a, restr]; split_ifs <;> simp
    have h5 : 1 - Scalar.Pi v p t = EI p fun I => 1 - ∏ i, cos (t * a I i) := by rw [EI_sub, EI_const, h4]
    rw [h5, EI, sum_div, sum_mul]; exact sum_congr rfl fun I _ => by ring
  have i (I : Finset (Fin n)) := (chi_mean h0 h1 (a I)).1.const_mul (mu p I)
  simp only [h2]
  refine ⟨integrable_finsetSum _ fun I _ => i I, ?_⟩
  rw [integral_finsetSum _ fun I _ => i I]
  simp only [EQ, EI, e, (chi_mean h0 h1 (a _)).2, integral_const_mul, mul_sum]
  exact sum_congr rfl fun I _ => by ring

theorem k0_half : k0 * √(π / 2) = 1 := by
  rw [k0, ← sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, sqrt_one]

theorem chiN_int (h0 : 0 < z) (h1 : z < 1) :
    chiN z = k0 * sig z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-(t ^ 2 / 2))) / t ^ 2 * gam (√(ell z) * t)) := by
  obtain ⟨hl, hs⟩ := ell_eq h0 h1
  have hz : 0 < 1 - z ^ 2 := by nlinarith
  have s0 : sig z ≠ 0 := (div_pos h0 (sqrt_pos.2 hz)).ne'
  rw [Every.Need.gam_base hl, hs, one_div_one_div, chiN, G, arcsin_eq_arctan ⟨by linarith, h1⟩]
  change _ - 2 / π * arctan (sig z) = _
  have := k0_half
  field_simp
  linear_combination (-(sig z - arctan (sig z))) * this

/-! ## Main term and rest -/

/-- The scalar term for a characteristic function `P`. -/
def RA (z : ℝ) (P : ℝ → ℝ) : ℝ := k0 * uz z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t))

theorem RA_of (h0 : 0 < z) (h1 : z < 1) {P : ℝ → ℝ} {E : ℝ}
    (hP : IntegrableOn (fun t => (1 - P t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0))
    (hE : E = k0 * sig z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - P t) / t ^ 2 * gam (√(ell z) * t))) :
    IntegrableOn (fun t => (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0) ∧ (E - chiN z) / z = RA z P := by
  have i := hP.sub (Every.Need.base_int (ell z))
  have e (t : ℝ) : (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t) =
      (1 - P t) / t ^ 2 * gam (√(ell z) * t) - (1 - exp (-(t ^ 2 / 2))) / t ^ 2 * gam (√(ell z) * t) := by ring
  refine ⟨i.congr (.of_forall fun t => (e t).symm), ?_⟩
  simp only [RA, e]
  rw [integral_sub hP (Every.Need.base_int (ell z)), hE, chiN_int h0 h1]
  have : sig z / z = uz z := by rw [sig, uz]; field_simp
  rw [← this]; ring

theorem xo_RA (h0 : 0 < z) (h1 : z < 1) (v : Fin n → ℝ) :
    IntegrableOn (fun t => (exp (-(t ^ 2 / 2)) - ∏ i, cos (t * v i)) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0) ∧ xo z v = RA z fun t => ∏ i, cos (t * v i) :=
  RA_of h0 h1 (chi_mean h0 h1 v).1 (chi_mean h0 h1 v).2

theorem xs_RA (h0 : 0 < z) (h1 : z < 1) (p : ℝ) (v : Fin n → ℝ) :
    IntegrableOn (fun t => (exp (-(t ^ 2 / 2)) - Scalar.Pi v p t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0) ∧ xs p z v = RA z (Scalar.Pi v p) :=
  RA_of h0 h1 (chi_meanS h0 h1 p v).1 (chi_meanS h0 h1 p v).2

/-- The rest after the term `L t⁴ N` is taken out. -/
def rst (P : ℝ → ℝ) (L t : ℝ) : ℝ := exp (-(t ^ 2 / 2)) - P t - L * t ^ 4 * exp (-(t ^ 2 / 2))

theorem RA_main (h0 : 0 < z) (h1 : z < 1) {P : ℝ → ℝ} (L : ℝ)
    (hi : IntegrableOn (fun t => (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0)) :
    IntegrableOn (fun t => rst P L t / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0) ∧
    RA z P = -L * nz z + k0 * uz z * (2 / π * ∫ t in Set.Ioi (0 : ℝ), rst P L t / t ^ 2 * gam (√(ell z) * t)) := by
  obtain ⟨hl, -⟩ := ell_eq h0 h1
  have j : IntegrableOn (fun t => L * (t ^ 2 * exp (-(t ^ 2 / 2)) * gam (√(ell z) * t))) (Set.Ioi 0) :=
    (Integrable.mul_bdd (c := 1) (Every.Need.gi 2) (by fun_prop : Continuous fun t => gam (√(ell z) * t)).aestronglyMeasurable (.of_forall fun t => Every.Need.gam_one _)).const_mul L
  have e : ∀ t ∈ Set.Ioi (0 : ℝ), rst P L t / t ^ 2 * gam (√(ell z) * t) =
      (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t) - L * (t ^ 2 * exp (-(t ^ 2 / 2)) * gam (√(ell z) * t)) := fun t ht => by
    have : t ≠ 0 := (show 0 < t from ht).ne'
    rw [rst]; field_simp
  refine ⟨(hi.sub j).congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub hi j, integral_const_mul, Every.Need.gam_two hl, RA, nz, Ko]
  have hc : 1 / (1 + ell z) = z ^ 2 := by rw [ell]; field_simp; ring
  rw [hc]
  linear_combination (uz z * (2 / π) * L * (z ^ 2 * (2 * z ^ 2 - 1))) * k0_half

theorem inv_ell (h0 : 0 < z) (h1 : z < 1) : 1 / ell z = z ^ 2 / (1 - z ^ 2) := by
  have : 1 - z ^ 2 ≠ 0 := by nlinarith
  have e : ell z = (1 - z ^ 2) / z ^ 2 := by rw [ell]; field_simp
  rw [e, one_div_div]

/-- One scale: the bound `|g| ≤ 2.25/v²`. -/
theorem RA_one (h0 : 0 < z) (h1 : z < 1) {P M : ℝ → ℝ} {L J : ℝ}
    (hi : IntegrableOn (fun t => (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0))
    (hM : IntegrableOn M (Set.Ioi 0)) (hJ : ∫ t in Set.Ioi 0, M t ≤ J) (hb : ∀ t, 0 < t → |rst P L t| ≤ t ^ 4 * M t) :
    -RA z P ≤ L * nz z + k0 * uz z * (2 / π * (2.25 * (z ^ 2 / (1 - z ^ 2)) * J)) := by
  obtain ⟨hl, -⟩ := ell_eq h0 h1
  obtain ⟨i, e⟩ := RA_main h0 h1 L hi
  have hz : 0 < 1 - z ^ 2 := by nlinarith
  have u0 : 0 ≤ uz z := by unfold uz; positivity
  have k : -(∫ t in Set.Ioi (0 : ℝ), rst P L t / t ^ 2 * gam (√(ell z) * t)) ≤ 2.25 * (z ^ 2 / (1 - z ^ 2)) * J := by
    rw [← integral_neg]
    refine (setIntegral_mono_on i.neg (hM.const_mul (2.25 * (z ^ 2 / (1 - z ^ 2)))) measurableSet_Ioi fun t ht => ?_).trans ?_
    · have ht : 0 < t := ht
      have g := gam_sq (v := √(ell z) * t) (by positivity)
      rw [mul_pow, sq_sqrt hl.le] at g
      have h := mul_le_mul (hb t ht) g (abs_nonneg _) ((abs_nonneg _).trans (hb t ht))
      rw [← abs_mul] at h
      have h2 := (neg_abs_le (rst P L t * gam (√(ell z) * t))).trans' (neg_le_neg h)
      rw [← inv_ell h0 h1]
      have e2 : t ^ 4 * M t * (2.25 / (ell z * t ^ 2)) = t ^ 2 * (2.25 * (1 / ell z) * M t) := by field_simp
      have e3 : -(rst P L t / t ^ 2 * gam (√(ell z) * t)) = -(rst P L t * gam (√(ell z) * t)) / t ^ 2 := by ring
      rw [e2] at h2
      change -(rst P L t / t ^ 2 * gam (√(ell z) * t)) ≤ _
      rw [e3, div_le_iff₀ (by positivity)]; linarith
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJ (by positivity)
  rw [e]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (show 0 ≤ 2 / π by positivity)) (mul_nonneg k0_pos.le u0)
  linarith

/-- Two scales `z > d`, the bound `gam_dif`. -/
theorem RA_two {d c : ℝ} (d0 : 0 < d) (hd : d ≤ z) (h1 : z < 1) (hc : c * uz z = uz d) {P M : ℝ → ℝ} {L J : ℝ}
    (hi : ∀ z, 0 < z → z < 1 → IntegrableOn (fun t => (exp (-(t ^ 2 / 2)) - P t) / t ^ 2 * gam (√(ell z) * t)) (Set.Ioi 0))
    (hM : IntegrableOn M (Set.Ioi 0)) (hJ : ∫ t in Set.Ioi 0, M t ≤ J) (hb : ∀ t, 0 < t → |rst P L t| ≤ t ^ 4 * M t) :
    -RA d P + c * RA z P ≤ L * (nz d - c * nz z) + k0 * uz d * (2 / π * (2.25 * (z ^ 2 / (1 - z ^ 2) - d ^ 2 / (1 - d ^ 2)) * J)) := by
  have h0 : 0 < z := d0.trans_le hd
  have d1 : d < 1 := hd.trans_lt h1
  obtain ⟨hl, -⟩ := ell_eq h0 h1
  obtain ⟨hl', -⟩ := ell_eq d0 d1
  have hll : ell z ≤ ell d := by unfold ell; gcongr
  obtain ⟨i, e⟩ := RA_main h0 h1 L (hi z h0 h1)
  obtain ⟨i', e'⟩ := RA_main d0 d1 L (hi d d0 d1)
  have u0 : 0 ≤ uz d := by unfold uz; positivity
  have w0 : 0 ≤ z ^ 2 / (1 - z ^ 2) - d ^ 2 / (1 - d ^ 2) := by
    rw [← inv_ell h0 h1, ← inv_ell d0 d1, sub_nonneg]; exact one_div_le_one_div_of_le hl hll
  have k : (∫ t in Set.Ioi (0 : ℝ), rst P L t / t ^ 2 * gam (√(ell z) * t)) - (∫ t in Set.Ioi (0 : ℝ), rst P L t / t ^ 2 * gam (√(ell d) * t)) ≤
      2.25 * (z ^ 2 / (1 - z ^ 2) - d ^ 2 / (1 - d ^ 2)) * J := by
    rw [← integral_sub i i']
    refine (setIntegral_mono_on (i.sub i') (hM.const_mul (2.25 * (z ^ 2 / (1 - z ^ 2) - d ^ 2 / (1 - d ^ 2)))) measurableSet_Ioi fun t ht => ?_).trans ?_
    · have ht : 0 < t := ht
      have g := gam_dif (u := √(ell z) * t) (w := √(ell d) * t) (by positivity) (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hll) ht.le)
      rw [mul_pow, mul_pow, sq_sqrt hl.le, sq_sqrt hl'.le] at g
      have h := mul_le_mul (hb t ht) g (abs_nonneg _) ((abs_nonneg _).trans (hb t ht))
      rw [← abs_mul] at h
      have h2 := (le_abs_self _).trans h
      rw [← inv_ell h0 h1, ← inv_ell d0 d1]
      have e2 : t ^ 4 * M t * (2.25 * (1 / (ell z * t ^ 2) - 1 / (ell d * t ^ 2))) = t ^ 2 * (2.25 * (1 / ell z - 1 / ell d) * M t) := by field_simp
      have e3 : rst P L t / t ^ 2 * gam (√(ell z) * t) - rst P L t / t ^ 2 * gam (√(ell d) * t) = rst P L t * (gam (√(ell z) * t) - gam (√(ell d) * t)) / t ^ 2 := by ring
      rw [e2] at h2
      change rst P L t / t ^ 2 * gam (√(ell z) * t) - rst P L t / t ^ 2 * gam (√(ell d) * t) ≤ _
      rw [e3, div_le_iff₀ (by positivity)]; linarith
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hJ (mul_nonneg (by norm_num) w0)
  rw [e, e']
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (show 0 ≤ 2 / π by positivity)) (mul_nonneg k0_pos.le u0)
  linear_combination this + k0 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), rst P L t / t ^ 2 * gam (√(ell z) * t)) * hc

end
end Every.Band.Dual.Sig
