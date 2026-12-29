import Band.Fifteen.Factor3

/-! # The error of degree three: `‖r⁻³ ψ(U)_3 - H_3‖ ≤ e_3 √B` -/
namespace Every.Band
open Real Finset Noise Every.Erasure MeasureTheory
open Every.Need (hm hm_zero hm_step hm_one pow_int CA coeff_psi coeff_sin half)
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {r : ℝ}

/-- `r^(-3) ψ(U)_A - H(v)_A` -/
def dif (r : ℝ) (v : Fin n → ℝ) (A : Finset (Fin n)) : ℝ := (1 / r) ^ 3 * coeff (fun x => psi (ell r) (lin v x)) A - Hc v A

/-- The Gaussian moments at `c = r^(-2)`. -/
theorem hm_two {c : ℝ} (hc : 0 < c) : hm c 2 = √(π / 2) / (c * √c) ∧ hm c 6 = 15 * √(π / 2) / (c ^ 3 * √c) := by
  have h0 := hm_zero hc
  have h2 := hm_step hc 0
  have h4 := hm_step hc 2
  have h6 := hm_step hc 4
  have hs := sqrt_pos.2 hc
  norm_num at h2 h4 h6
  have e2 : hm c 2 = √(π / 2) / (c * √c) := by rw [eq_div_iff (by positivity)]; rw [h0] at h2; field_simp at h2; linarith
  refine ⟨e2, ?_⟩
  have e4 : hm c 4 = 3 * hm c 2 / c := by rw [eq_div_iff hc.ne']; linarith
  have e6 : hm c 6 = 5 * hm c 4 / c := by rw [eq_div_iff hc.ne']; linarith
  rw [e6, e4, e2]; field_simp; norm_num

theorem ell_add (r : ℝ) : ell r = 1 / r ^ 2 - 1 := by rw [ell, div_pow, one_pow]
theorem root_c (h0 : 0 < r) : √(1 / r ^ 2) = 1 / r := by rw [show 1 / r ^ 2 = (1 / r) ^ 2 by rw [div_pow, one_pow], sqrt_sq (by positivity)]

theorem mu_ae : ∀ᵐ t ∂half, (0 : ℝ) < t := (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun _ h => h)

/-- The difference as one integral. -/
theorem dif_eq (h0 : 0 < r) (h1 : r < 1) (v : Fin n → ℝ) {A : Finset (Fin n)} (hA : A.card = 3) :
    Integrable (fun t => (∏ i ∈ A, v i) * (t ^ 2 * exp (-(1 / r ^ 2 * t ^ 2 / 2))) - exp (-(ell r * t ^ 2 / 2)) / t * CA v A t) half ∧
    dif r v A = 2 / π * (1 / r) ^ 3 * ∫ t, (∏ i ∈ A, v i) * (t ^ 2 * exp (-(1 / r ^ 2 * t ^ 2 / 2))) - exp (-(ell r * t ^ 2 / 2)) / t * CA v A t ∂half := by
  have hl := (ell_eq h0 h1).1
  have hc : 0 < 1 / r ^ 2 := by positivity
  obtain ⟨i1, e1⟩ := coeff_psi hl v A
  have c3 : ∀ t, coeff (fun x => sin (t * lin v x)) A = -CA v A t := fun t => by
    rw [coeff_sin, hA, Complex.I_pow_three]; simp
  simp only [c3, mul_neg] at i1 e1
  have i2 : Integrable (fun t : ℝ => t ^ 2 * exp (-(1 / r ^ 2 * t ^ 2 / 2))) half := pow_int hc 2
  have i1' : Integrable (fun t => exp (-(ell r * t ^ 2 / 2)) / t * CA v A t) half := by simpa using i1.neg
  refine ⟨(i2.const_mul _).sub i1', ?_⟩
  rw [integral_sub (i2.const_mul _) i1', integral_const_mul]
  have e2 : ∫ t, t ^ 2 * exp (-(1 / r ^ 2 * t ^ 2 / 2)) ∂half = √(π / 2) * r ^ 3 := by
    change hm (1 / r ^ 2) 2 = _
    rw [(hm_two hc).1, root_c h0]; field_simp
  rw [integral_neg] at e1
  rw [dif, Hc, hA, e2, show (fun x => psi (ell r) (lin v x)) = fun x => Every.Need.psi (ell r) (lin v x) from rfl, e1]
  simp only [gam]
  have k : k0 = 2 / π * √(π / 2) := by rw [← Every.Erasure.Wide.K_root]
  rw [k]; push_cast; field_simp; ring

/-- The two parts of the integral over `(R, ∞)`. -/
theorem tails {c R : ℝ} (hc : 0 < c) (hR : 0 < R) : (∫ t in Set.Ioi R, t ^ 2 * exp (-(c * t ^ 2 / 2))) ≤ (R / c + 1 / (c ^ 2 * R)) * exp (-(c * R ^ 2 / 2)) ∧
    (∫ t in Set.Ioi R, exp (-(c * t ^ 2 / 2)) / t) ≤ exp (-(c * R ^ 2 / 2)) / (c * R ^ 2) := by
  have e : ∀ t : ℝ, exp (-(c * t ^ 2 / 2)) = exp (-(c / 2 * t ^ 2)) := fun t => by congr 1; ring
  have c2 : 0 < c / 2 := by positivity
  have t2 := OP.TI_step 0 c2 R
  have t0 := OP.TI_succ 0 c2 hR
  have t1 := OP.TI_one c2 R
  have hE := exp_pos (-(c / 2 * R ^ 2))
  simp only [e]
  constructor
  · change OP.TI 2 (c / 2) R ≤ _
    norm_num at t2 t0
    rw [t2]
    rw [t1] at t0
    rw [show 2 * (c / 2) = c by ring] at *
    have : 1 / c * OP.TI 0 (c / 2) R ≤ 1 / c * (exp (-(c / 2 * R ^ 2)) / c / R) := mul_le_mul_of_nonneg_left t0 (by positivity)
    refine (add_le_add le_rfl (by simpa using this)).trans_eq ?_
    field_simp
  · have i1 := OP.TI_integrable 1 c2 (L := R)
    have h : (∫ t in Set.Ioi R, exp (-(c / 2 * t ^ 2)) / t) ≤ ∫ t in Set.Ioi R, 1 / R ^ 2 * (t ^ 1 * exp (-(c / 2 * t ^ 2))) := by
      refine setIntegral_mono_on ?_ (i1.const_mul _) measurableSet_Ioi fun t ht => ?_
      · refine Integrable.mono' (i1.const_mul (1 / R ^ 2)) (by fun_prop : Measurable fun t : ℝ => exp (-(c / 2 * t ^ 2)) / t).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
        have t0 : 0 < t := hR.trans ht
        rw [norm_of_nonneg (by positivity), div_le_iff₀ t0]
        have : 1 ≤ 1 / R ^ 2 * (t ^ 1 * t) := by rw [one_div_mul_eq_div, one_le_div (by positivity)]; have := (show R < t from ht).le; nlinarith
        nlinarith [exp_pos (-(c / 2 * t ^ 2))]
      · have t0 : 0 < t := hR.trans ht
        rw [div_le_iff₀ t0]
        have : 1 ≤ 1 / R ^ 2 * (t ^ 1 * t) := by rw [one_div_mul_eq_div, one_le_div (by positivity)]; have := (show R < t from ht).le; nlinarith
        nlinarith [exp_pos (-(c / 2 * t ^ 2))]
    refine h.trans_eq ?_
    rw [integral_const_mul]
    change 1 / R ^ 2 * OP.TI 1 (c / 2) R = _
    rw [t1]; field_simp

/-- One coefficient: the part near zero, the reference far away, and the rest. -/
theorem dif_le (h0 : 0 < r) (h1 : r < 1) (hv : ∑ i, v i ^ 2 = 1) {m : ℝ} (hm0 : 0 < m) (hbd : ∀ i, |v i| ≤ m) (hr : 2 * r ^ 2 * m ^ 2 < 1)
    {A : Finset (Fin n)} (hA : A.card = 3) :
    |dif r v A| ≤ |∏ i ∈ A, v i| * (∑ i ∈ A, v i ^ 2) * (k0 * (1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1) / (3 * m ^ 2)) +
      |∏ i ∈ A, v i| * (2.55 * k0 * r ^ 4 * B4 v + 2 / π * (π / (2 * m * r) + 1 / (π / (2 * m * r))) * exp (-((π / (2 * m * r)) ^ 2 / 2))) +
      2 / π * (1 / r) ^ 3 * |∫ t in Set.Ioi (π / (2 * m)), exp (-(ell r * t ^ 2 / 2)) / t * CA v A t| := by
  obtain ⟨hi, he⟩ := dif_eq h0 h1 v hA
  have hc : 0 < 1 / r ^ 2 := by positivity
  have hl := (ell_eq h0 h1).1
  set c := 1 / r ^ 2 with hcdef
  set R := π / (2 * m) with hR
  set V := ∏ i ∈ A, v i
  set q := ∑ i ∈ A, v i ^ 2
  have R0 : 0 < R := by positivity
  have q0 : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg _
  have M0 : 0 < m ^ 2 := by positivity
  have q1 : q ≤ 3 * m ^ 2 := by
    have : q ≤ ∑ i ∈ A, m ^ 2 := sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd i) 2
    rw [sum_const, hA] at this; simpa using this
  have hB := B4_nonneg v
  have rm : 0 < c - 2 * m ^ 2 := by rw [hcdef, sub_pos, lt_div_iff₀ (by positivity)]; linarith
  -- split the half line
  have hi' : IntegrableOn (fun t : ℝ => V * (t ^ 2 * exp (-(c * t ^ 2 / 2))) - exp (-(ell r * t ^ 2 / 2)) / t * CA v A t) (Set.Ioi (0 : ℝ)) volume := hi
  have un : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi R0.le).symm
  have iA := hi'.mono_set (show Set.Ioc 0 R ⊆ Set.Ioi 0 from fun _ h => h.1)
  have iB := hi'.mono_set (Set.Ioi_subset_Ioi R0.le)
  have i2 : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-(c * t ^ 2 / 2))) (Set.Ioi 0) := pow_int hc 2
  have i6 : IntegrableOn (fun t : ℝ => t ^ 6 * exp (-(c * t ^ 2 / 2))) (Set.Ioi 0) := pow_int hc 6
  have i2' : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-((c - 2 * m ^ 2) * t ^ 2 / 2))) (Set.Ioi 0) := pow_int rm 2
  have split : (∫ t, V * (t ^ 2 * exp (-(c * t ^ 2 / 2))) - exp (-(ell r * t ^ 2 / 2)) / t * CA v A t ∂half) =
      (∫ t in Set.Ioc 0 R, V * (t ^ 2 * exp (-(c * t ^ 2 / 2))) - exp (-(ell r * t ^ 2 / 2)) / t * CA v A t) +
      (V * (∫ t in Set.Ioi R, t ^ 2 * exp (-(c * t ^ 2 / 2))) - ∫ t in Set.Ioi R, exp (-(ell r * t ^ 2 / 2)) / t * CA v A t) := by
    have h2 := i2.mono_set (Set.Ioi_subset_Ioi R0.le)
    have h3 : IntegrableOn (fun t => exp (-(ell r * t ^ 2 / 2)) / t * CA v A t) (Set.Ioi R) := by
      have := (h2.const_mul V).sub iB
      refine this.congr (ae_of_all _ fun t => ?_)
      simp only [Pi.sub_apply]; ring
    rw [← integral_const_mul, ← integral_sub (h2.const_mul V) h3]
    change ∫ t in Set.Ioi 0, _ = _
    rw [un, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi iA iB]
  -- near zero
  set bd : ℝ → ℝ := fun t => |V| * (q / (3 * m ^ 2)) * (t ^ 2 * exp (-((c - 2 * m ^ 2) * t ^ 2 / 2)) - t ^ 2 * exp (-(c * t ^ 2 / 2))) + |V| * (0.17 * B4 v) * (t ^ 6 * exp (-(c * t ^ 2 / 2)))
  have ib : IntegrableOn bd (Set.Ioi 0) := ((i2'.sub i2).const_mul _).add (i6.const_mul _)
  have b0 : ∀ t : ℝ, 0 ≤ bd t := fun t => by
    have : exp (-(c * t ^ 2 / 2)) ≤ exp (-((c - 2 * m ^ 2) * t ^ 2 / 2)) := exp_le_exp.2 (by nlinarith [mul_nonneg M0.le (sq_nonneg t)])
    have := mul_le_mul_of_nonneg_left this (sq_nonneg t)
    have h5 : 0 ≤ t ^ 6 := by positivity
    have := sub_nonneg.2 this
    simp only [bd]; positivity
  have near : |∫ t in Set.Ioc 0 R, V * (t ^ 2 * exp (-(c * t ^ 2 / 2))) - exp (-(ell r * t ^ 2 / 2)) / t * CA v A t| ≤ ∫ t in Set.Ioi 0, bd t := by
    refine (abs_integral_le_integral_abs.trans (setIntegral_mono_on iA.abs (ib.mono_set fun _ h => h.1) measurableSet_Ioc fun t ht => ?_)).trans
      (setIntegral_mono_set (s := Set.Ioc 0 R) ib (ae_of_all _ b0) (ae_of_all _ fun _ h => h.1))
    have t0 := ht.1
    have hs : ∀ i, |t * v i| ≤ π / 2 := fun i => by
      rw [abs_mul, abs_of_pos t0]
      calc _ ≤ R * m := mul_le_mul ht.2 (hbd i) (abs_nonneg _) R0.le
        _ = _ := by rw [hR]; field_simp
    have h2 := (prod_three hv A hs).trans (add_le_add (exp_chord (t := t) M0 q0 q1) le_rfl)
    have e1 : exp (-(ell r * t ^ 2 / 2)) = exp (-(c * t ^ 2 / 2)) * exp (t ^ 2 / 2) := by rw [← exp_add]; congr 1; rw [ell_add r]; ring
    have e2 : exp (-((c - 2 * m ^ 2) * t ^ 2 / 2)) = exp (-(c * t ^ 2 / 2)) * exp (t ^ 2 * m ^ 2) := by rw [← exp_add]; congr 1; ring
    rw [CA_eq, hA, e1]
    have e3 : V * (t ^ 2 * exp (-(c * t ^ 2 / 2))) - exp (-(c * t ^ 2 / 2)) * exp (t ^ 2 / 2) / t * (t ^ 3 * V * ((∏ i ∈ A, sinc (t * v i)) * ∏ i ∈ univ \ A, cos (t * v i))) =
        V * (t ^ 2 * exp (-(c * t ^ 2 / 2))) * (1 - exp (t ^ 2 / 2) * ((∏ i ∈ A, sinc (t * v i)) * ∏ i ∈ univ \ A, cos (t * v i))) := by field_simp
    have w0 : 0 ≤ t ^ 2 * exp (-(c * t ^ 2 / 2)) := by positivity
    rw [e3, abs_mul, abs_mul, abs_of_nonneg w0]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    simp only [bd]; rw [e2]; ring
  have bi : ∫ t in Set.Ioi 0, bd t = |V| * (q / (3 * m ^ 2)) * (hm (c - 2 * m ^ 2) 2 - hm c 2) + |V| * (0.17 * B4 v) * hm c 6 := by
    simp only [bd]
    have i3 : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-((c - 2 * m ^ 2) * t ^ 2 / 2)) - t ^ 2 * exp (-(c * t ^ 2 / 2))) (Set.Ioi 0) := i2'.sub i2
    rw [integral_add (i3.const_mul _) (i6.const_mul _), integral_const_mul, integral_const_mul, integral_sub i2' i2]; rfl
  have far := (tails hc R0).1
  have fnn : 0 ≤ ∫ t in Set.Ioi R, t ^ 2 * exp (-(c * t ^ 2 / 2)) := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  rw [he, split, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (near.trans_eq bi) (abs_sub _ _))) (by positivity)).trans ?_
  rw [abs_mul, abs_of_nonneg fnn]
  have V0 := abs_nonneg V
  have far' := mul_le_mul_of_nonneg_left far V0
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add far' le_rfl)) (by positivity)).trans_eq ?_
  -- the closed forms
  have k : k0 = 2 / π * √(π / 2) := by rw [← Every.Erasure.Wide.K_root]
  have rc : √c = 1 / r := root_c h0
  have p1 : 0 < 1 - 2 * r ^ 2 * m ^ 2 := by linarith
  have e4 : c - 2 * m ^ 2 = (1 - 2 * r ^ 2 * m ^ 2) * (1 / r) ^ 2 := by rw [hcdef]; field_simp
  have e5 : √(c - 2 * m ^ 2) = √(1 - 2 * r ^ 2 * m ^ 2) * (1 / r) := by rw [e4, sqrt_mul p1.le, sqrt_sq (by positivity)]
  have s1 := sqrt_pos.2 p1
  rw [(hm_two rm).1, (hm_two hc).1, (hm_two hc).2, e5, e4, rc]
  have e6 : c * R ^ 2 / 2 = (π / (2 * m * r)) ^ 2 / 2 := by rw [hcdef, hR]; field_simp
  rw [e6, k, hcdef, hR]
  field_simp
  ring

end
end Every.Band
