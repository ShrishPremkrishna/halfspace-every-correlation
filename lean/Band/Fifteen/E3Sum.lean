import Band.Fifteen.E3

/-! # The error of degree three, summed over the triples -/
namespace Every.Band
open Real Finset Noise Every.Erasure MeasureTheory
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {r h : ℝ}

theorem mink {ι : Type*} (s : Finset ι) {x y : ι → ℝ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h1 : ∑ i ∈ s, x i ^ 2 ≤ X ^ 2) (h2 : ∑ i ∈ s, y i ^ 2 ≤ Y ^ 2) :
    ∑ i ∈ s, (x i + y i) ^ 2 ≤ (X + Y) ^ 2 := by
  have c := sum_mul_sq_le_sq_mul_sq s x y
  have c2 : (∑ i ∈ s, x i * y i) ^ 2 ≤ (X * Y) ^ 2 := by
    rw [mul_pow]; exact c.trans (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have c3 := (abs_le_of_sq_le_sq' c2 (mul_nonneg hX hY)).2
  have e : ∑ i ∈ s, (x i + y i) ^ 2 = ∑ i ∈ s, x i ^ 2 + 2 * ∑ i ∈ s, x i * y i + ∑ i ∈ s, y i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]; nlinarith

/-- The first term of `e_3` increases. -/
theorem first_mono (r0 : 0 < r) {m : ℝ} (hm : 0 < m) (h1 : m ≤ h) (hh : 2 * r ^ 2 * h ^ 2 < 1) :
    0 ≤ 1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1 ∧
    (1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1) / m ≤ (1 / ((1 - 2 * r ^ 2 * h ^ 2) * √(1 - 2 * r ^ 2 * h ^ 2)) - 1) / h := by
  have h0 := hm.trans_le h1
  have hmh : m ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hm.le h1 2
  have hmh' : 2 * r ^ 2 * m ^ 2 ≤ 2 * r ^ 2 * h ^ 2 := by gcongr
  have form : ∀ m : ℝ, 0 < m → 2 * r ^ 2 * m ^ 2 < 1 → 1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1 =
      2 * r ^ 2 * m ^ 2 * (1 / √(1 - 2 * r ^ 2 * m ^ 2) ^ 3 + 1 / (√(1 - 2 * r ^ 2 * m ^ 2) * (1 + √(1 - 2 * r ^ 2 * m ^ 2)))) := fun m hm h => by
    have p : 0 < 1 - 2 * r ^ 2 * m ^ 2 := by linarith
    have hy := sqrt_pos.2 p
    have hy2 := sq_sqrt p.le
    set y := √(1 - 2 * r ^ 2 * m ^ 2)
    rw [show 2 * r ^ 2 * m ^ 2 = 1 - y ^ 2 by linarith, show 1 - (1 - y ^ 2) = y ^ 2 by ring]
    field_simp; ring
  have yh := sqrt_pos.2 (show 0 < 1 - 2 * r ^ 2 * h ^ 2 by linarith)
  have yy : √(1 - 2 * r ^ 2 * h ^ 2) ≤ √(1 - 2 * r ^ 2 * m ^ 2) := sqrt_le_sqrt (by linarith)
  have ym := yh.trans_le yy
  rw [form m hm (by linarith), form h h0 hh]
  refine ⟨by positivity, ?_⟩
  rw [show ∀ z, 2 * r ^ 2 * m ^ 2 * z / m = 2 * r ^ 2 * m * z from fun z => by field_simp, show ∀ z, 2 * r ^ 2 * h ^ 2 * z / h = 2 * r ^ 2 * h * z from fun z => by field_simp]
  gcongr

/-- The reference far away decreases with `L`. -/
theorem ref_mono {a L : ℝ} (ha : 2 ≤ a) (h : a ≤ L) : (L ^ 3 + L) * exp (-(L ^ 2 / 2)) ≤ (a ^ 3 + a) * exp (-(a ^ 2 / 2)) := by
  have a0 : 0 < a := by linarith
  have L0 : 0 < L := by linarith
  have h1 : L / a ≤ exp (L / a - 1) := by have := add_one_le_exp (L / a - 1); linarith
  have h2 : (L / a) ^ 3 ≤ exp (3 * (L / a - 1)) := by
    refine (pow_le_pow_left₀ (by positivity) h1 3).trans_eq ?_
    rw [← exp_natCast_mul]; norm_num
  have h3 : L ^ 3 + L ≤ (a ^ 3 + a) * (L / a) ^ 3 := by
    rw [show (a ^ 3 + a) * (L / a) ^ 3 = L ^ 3 + L * (L / a) ^ 2 by field_simp]
    have : 1 ≤ (L / a) ^ 2 := one_le_pow₀ ((one_le_div a0).2 h)
    nlinarith
  have h4 : 3 * (L / a - 1) ≤ L ^ 2 / 2 - a ^ 2 / 2 := by
    rw [show L / a - 1 = (L - a) / a by field_simp, ← mul_div_assoc, div_le_iff₀ a0]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)) a0.le, mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha)) a0.le]
  calc _ ≤ (a ^ 3 + a) * exp (L ^ 2 / 2 - a ^ 2 / 2) * exp (-(L ^ 2 / 2)) := by
        gcongr; exact h3.trans (mul_le_mul_of_nonneg_left (h2.trans (exp_le_exp.2 h4)) (by positivity))
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

set_option maxHeartbeats 1000000 in
-- one long proof with three parts
/-- The bound `e_3`. -/
theorem e3_bound (r0 : 3 / 5 ≤ r) (r1 : r ≤ 9 / 10) (hv : ∑ i, v i ^ 2 = 1) (h0 : 0 < h) (h1 : h < 0.416) (hB : B4 v ≤ h ^ 4)
    (cut : 2 / π * (π / (2 * h * r) + 1 / (π / (2 * h * r))) * exp (-((π / (2 * h * r)) ^ 2 / 2)) / (√6 * h ^ 2) ≤ 0.002) :
    ∑ A : Finset (Fin n) with A.card = 3, dif r v A ^ 2 ≤ e3 r h ^ 2 * B4 v := by
  have rp : 0 < r := by linarith
  have r1' : r < 1 := by linarith
  -- the largest coordinate
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, |v i| ≤ |v j| := by
    have : (univ : Finset (Fin n)).Nonempty := by
      rw [univ_nonempty_iff]; by_contra h; rw [not_nonempty_iff] at h; simp at hv
    obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |v i|) this
    exact ⟨j, fun i => hj i (mem_univ i)⟩
  set m := |v j| with hm
  have m0 : 0 < m := by
    refine (abs_nonneg _).lt_of_ne fun h => ?_
    have : ∀ i, v i = 0 := fun i => abs_nonpos_iff.1 (h ▸ hj i)
    simp [this] at hv
  have m4 : m ^ 4 ≤ B4 v := by
    rw [hm, Even.pow_abs (by decide)]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ j)
  have mh : m ≤ h := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) h0.le (m4.trans hB)
  have B0 : 0 < B4 v := (pow_pos m0 4).trans_le m4
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 < s ∧ s ^ 2 = B4 v := ⟨√(B4 v), sqrt_pos.2 B0, sq_sqrt B0.le⟩
  have ms : m ^ 2 ≤ s := by refine le_of_pow_le_pow_left₀ two_ne_zero s0.le ?_; rw [hs, ← pow_mul]; exact m4
  have sh : s ≤ h ^ 2 := by refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_; rw [hs, ← pow_mul]; exact hB
  have hh : 2 * r ^ 2 * h ^ 2 < 1 := by
    have a1 : r ^ 2 ≤ 0.81 := by nlinarith only [r0, r1]
    have a2 : h ^ 2 ≤ 0.1731 := by nlinarith only [h0, h1]
    nlinarith only [mul_le_mul a1 a2 (sq_nonneg h) (by norm_num)]
  have hm2 : 2 * r ^ 2 * m ^ 2 < 1 := lt_of_le_of_lt (by gcongr) hh
  have q6 : 0 < √6 := by positivity
  have q62 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have kp : 0 < k0 := k0_pos
  set F := univ.filter fun A : Finset (Fin n) => A.card = 3
  set V : Finset (Fin n) → ℝ := fun A => ∏ i ∈ A, v i
  set q : Finset (Fin n) → ℝ := fun A => ∑ i ∈ A, v i ^ 2
  set X1 := k0 * (1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1) / (3 * m ^ 2) with hX1
  set P := 2 / π * (π / (2 * m * r) + 1 / (π / (2 * m * r))) * exp (-((π / (2 * m * r)) ^ 2 / 2)) with hP
  set Y1 := 2.55 * k0 * r ^ 4 * B4 v + P with hY1
  set R := π / (2 * m) with hR
  have R0 : 0 < R := by positivity
  set z : Finset (Fin n) → ℝ := fun A => 2 / π * (1 / r) ^ 3 * |∫ t in Set.Ioi R, exp (-(ell r * t ^ 2 / 2)) / t * Every.Need.CA v A t|
  obtain ⟨f0, f1⟩ := first_mono rp m0 mh hh
  have P0 : 0 < P := by positivity
  have hl := (ell_eq rp r1').1
  have gp := sig_pos rp r1'
  -- first part
  have V2 : ∀ A, V A ^ 2 = 1 * ∏ i ∈ A, v i ^ 2 := fun A => by rw [one_mul, prod_pow]
  have sq0 : ∀ i, 0 ≤ v i ^ 2 := fun i => sq_nonneg _
  have w3 : ∑ A ∈ F, V A ^ 2 * q A ≤ s ^ 2 / 2 := by
    have := (es_weight (fun i => v i ^ 2) sq0 univ).2.2
    rw [← es_univ, hv] at this
    have e : ∑ i, (v i ^ 2) ^ 2 = s ^ 2 := by rw [hs]; exact sum_congr rfl fun i _ => by ring
    rw [e] at this
    have e2 : ∑ A ∈ F, V A ^ 2 * q A = ∑ A ∈ F, q A * ∏ i ∈ A, v i ^ 2 := sum_congr rfl fun A _ => by rw [V2]; ring
    rw [e2]; linarith
  have q3 : ∀ A ∈ F, q A ≤ 3 * m ^ 2 := fun A hA => by
    have : q A ≤ ∑ i ∈ A, m ^ 2 := sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hj i) 2
    rw [sum_const, (mem_filter.1 hA).2] at this; simpa using this
  have q0 : ∀ A, 0 ≤ q A := fun A => sum_nonneg fun i _ => sq_nonneg _
  have X0 : 0 ≤ X1 := by positivity
  have pX : ∑ A ∈ F, (|V A| * q A * X1) ^ 2 ≤ (k0 / √6 * ((1 / ((1 - 2 * r ^ 2 * h ^ 2) * √(1 - 2 * r ^ 2 * h ^ 2)) - 1) / h) * s) ^ 2 := by
    have a1 : ∑ A ∈ F, (|V A| * q A * X1) ^ 2 ≤ 3 * m ^ 2 * (s ^ 2 / 2) * X1 ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w3 (by positivity)) (sq_nonneg X1))
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun A hA => ?_
      rw [mul_pow, mul_pow, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (V A)) (q0 A)) (sub_nonneg.2 (q3 A hA))]
    refine a1.trans ?_
    have a2 : 3 * m ^ 2 * (s ^ 2 / 2) * X1 ^ 2 = (k0 / √6 * ((1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1) / m) * s) ^ 2 := by
      rw [hX1]; generalize 1 / ((1 - 2 * r ^ 2 * m ^ 2) * √(1 - 2 * r ^ 2 * m ^ 2)) - 1 = u
      rw [show (k0 / √6 * (u / m) * s) ^ 2 = k0 ^ 2 / √6 ^ 2 * (u / m) ^ 2 * s ^ 2 by ring, q62]; field_simp; norm_num; ring
    rw [a2]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    gcongr
  -- second part
  have s6 : ∑ A ∈ F, V A ^ 2 ≤ 1 / 6 := by
    have := (newton (fun i => v i ^ 2) univ).2.2
    rw [← es_univ, hv] at this
    have e : ∑ i, (v i ^ 2) ^ 2 = B4 v := sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, (v i ^ 2) ^ 3 ≤ B4 v := sum_le_sum fun i _ => by
      have : v i ^ 2 ≤ 1 := by rw [← hv]; exact single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      nlinarith [mul_nonneg (pow_nonneg (sq0 i) 2) (sub_nonneg.2 this)]
    rw [e] at this
    rw [sum_congr rfl fun A _ => V2 A]; linarith
  have Pm : P / √6 ≤ 0.002 * s := by
    have a0 : 2 ≤ π / (2 * h * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith [pi_gt_three]
    have a1 : π / (2 * h * r) ≤ π / (2 * m * r) := by gcongr
    have a2 := ref_mono a0 a1
    have e : ∀ m : ℝ, 0 < m → 2 / π * (π / (2 * m * r) + 1 / (π / (2 * m * r))) * exp (-((π / (2 * m * r)) ^ 2 / 2)) =
        2 / π * (4 * r ^ 2 / π ^ 2) * m ^ 2 * (((π / (2 * m * r)) ^ 3 + π / (2 * m * r)) * exp (-((π / (2 * m * r)) ^ 2 / 2))) := fun m hm => by
      generalize exp (-((π / (2 * m * r)) ^ 2 / 2)) = w
      field_simp
      ring
    rw [e h h0] at cut
    have a3 : P ≤ 0.002 * √6 * m ^ 2 := by
      rw [hP, e m m0]
      rw [div_le_iff₀ (by positivity)] at cut
      have c1 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 / π * (4 * r ^ 2 / π ^ 2) by positivity)
      have c2 : 2 / π * (4 * r ^ 2 / π ^ 2) * (((π / (2 * h * r)) ^ 3 + π / (2 * h * r)) * exp (-((π / (2 * h * r)) ^ 2 / 2))) ≤ 0.002 * √6 := by
        refine le_of_mul_le_mul_right ?_ (show 0 < h ^ 2 by positivity)
        linarith
      have c3 := mul_le_mul_of_nonneg_right (c1.trans c2) (show 0 ≤ m ^ 2 by positivity)
      linarith
    rw [div_le_iff₀ q6]
    have := mul_le_mul_of_nonneg_left ms (show 0 ≤ 0.002 * √6 by positivity)
    linarith
  have pY : ∑ A ∈ F, (|V A| * Y1) ^ 2 ≤ ((k0 / √6 * (2.55 * h * r ^ 4) + 0.002) * s) ^ 2 := by
    have a1 : ∑ A ∈ F, (|V A| * Y1) ^ 2 ≤ (Y1 / √6) ^ 2 := by
      have : ∑ A ∈ F, (|V A| * Y1) ^ 2 = (∑ A ∈ F, V A ^ 2) * Y1 ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun A _ => by rw [mul_pow, sq_abs]
      rw [this, div_pow, q62]; nlinarith [mul_le_mul_of_nonneg_right s6 (sq_nonneg Y1)]
    refine a1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [hY1, add_div, add_mul]
    refine add_le_add ?_ Pm
    have a2 : B4 v ≤ h * s := by rw [← hs]; nlinarith
    calc _ = k0 / √6 * (2.55 * r ^ 4) * B4 v := by ring
      _ ≤ k0 / √6 * (2.55 * r ^ 4) * (h * s) := by gcongr
      _ = _ := by ring
  -- third part
  have pZ : ∑ A ∈ F, z A ^ 2 ≤ (2 / π * sig r ^ 2 * exp (-(π ^ 2 / (8 * h ^ 2 * sig r ^ 2))) / (r ^ 3 * (π / 2) ^ 2) * s) ^ 2 := by
    have gi : IntegrableOn (fun t => exp (-(ell r * t ^ 2 / 2)) / t) (Set.Ioi R) := by
      refine Integrable.mono' (((Every.Need.pow_int hl 0).mono_set (Set.Ioi_subset_Ioi R0.le)).const_mul (1 / R)) (by fun_prop : Measurable fun t : ℝ => exp (-(ell r * t ^ 2 / 2)) / t).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
      have t0 : 0 < t := R0.trans ht
      rw [norm_of_nonneg (by positivity), pow_zero, one_mul, div_eq_mul_one_div, mul_comm]
      gcongr; exact (show R < t from ht).le
    have h5 := sq_sum_int F (φ := fun A t => Every.Need.CA v A t) gi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => by have : 0 < t := R0.trans ht; positivity)) (fun A _ => by
      refine Integrable.mul_bdd (c := 1) gi (by unfold Every.Need.CA; fun_prop) (ae_of_all _ fun t => ?_)
      rw [norm_eq_abs, Every.Need.CA, abs_mul, abs_prod, abs_prod]
      exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_sin_le_one _)).trans (prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _)) (CA_sq v)
    have h6 := (tails hl R0).2
    have g0 : 0 ≤ ∫ t in Set.Ioi R, exp (-(ell r * t ^ 2 / 2)) / t := setIntegral_nonneg measurableSet_Ioi fun t ht => by have : 0 < t := R0.trans ht; positivity
    have a1 : ∑ A ∈ F, z A ^ 2 = (2 / π * (1 / r) ^ 3) ^ 2 * ∑ A ∈ F, (∫ t in Set.Ioi R, exp (-(ell r * t ^ 2 / 2)) / t * Every.Need.CA v A t) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun A _ => by simp only [z]; rw [mul_pow, sq_abs]
    rw [a1]
    refine (mul_le_mul_of_nonneg_left (h5.trans (pow_le_pow_left₀ g0 h6 2)) (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have el : ell r = 1 / sig r ^ 2 := by
      have := (ell_eq rp r1').2
      rw [← sq_sqrt hl.le, this, div_pow, one_pow]
    have e1 : ell r * R ^ 2 / 2 = π ^ 2 / (8 * m ^ 2 * sig r ^ 2) := by rw [el, hR]; field_simp; norm_num
    rw [e1]
    have e2 : exp (-(π ^ 2 / (8 * m ^ 2 * sig r ^ 2))) ≤ exp (-(π ^ 2 / (8 * h ^ 2 * sig r ^ 2))) := by
      refine exp_le_exp.2 (neg_le_neg ?_); gcongr
    have e3 : ell r * R ^ 2 = (π / 2) ^ 2 / (sig r ^ 2 * m ^ 2) := by rw [el, hR]; field_simp
    rw [e3]
    calc _ = 2 / π * sig r ^ 2 / (r ^ 3 * (π / 2) ^ 2) * (exp (-(π ^ 2 / (8 * m ^ 2 * sig r ^ 2))) * m ^ 2) := by
          generalize exp (-(π ^ 2 / (8 * m ^ 2 * sig r ^ 2))) = w; field_simp
      _ ≤ 2 / π * sig r ^ 2 / (r ^ 3 * (π / 2) ^ 2) * (exp (-(π ^ 2 / (8 * h ^ 2 * sig r ^ 2))) * s) := by gcongr
      _ = _ := by ring
  -- together
  have z0 : ∀ A, 0 ≤ z A := fun A => by positivity
  have Y0 : 0 ≤ Y1 := by positivity
  have fh : 0 ≤ (1 / ((1 - 2 * r ^ 2 * h ^ 2) * √(1 - 2 * r ^ 2 * h ^ 2)) - 1) / h := (div_nonneg f0 m0.le).trans f1
  have T := mink F (by positivity) (by positivity) (mink F (by positivity) (by positivity) pX pY) pZ
  refine le_trans (sum_le_sum fun A hA => ?_) (T.trans_eq ?_)
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (dif_le rp r1' hv m0 hj hm2 (mem_filter.1 hA).2) 2
  · rw [← hs, e3]; ring

end
end Every.Band
