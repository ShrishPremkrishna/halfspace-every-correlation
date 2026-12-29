import Band.Dual.Norms.MixPt
import Band.Dual.Norms.Pure

/-! # `Mixed`: the two ranges, for any weight -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C e κ q c : ℝ} {v : Fin n → ℝ} {M : Mo}

/-- The integrand of a mixed coefficient. -/
def xI (W : ℝ → ℝ) (m : ℝ) (v : Fin n → ℝ) (P : Finset (Fin n) × Finset (Fin n)) (x : ℝ) : ℝ :=
  Ko * ((∏ i ∈ P.1, v i) * (W x * (x ^ (P.1.card - 1) * GX m v P.1 P.2 x)))
theorem xI_cont {W : ℝ → ℝ} (hW : Continuous W) (m : ℝ) (v : Fin n → ℝ) (P : Finset (Fin n) × Finset (Fin n)) : Continuous (xI W m v P) := by
  have := GX_cont m v P.1 P.2
  unfold xI; fun_prop

/-- The pairs of one degree. -/
def Pl (n k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) := univ.filter fun P => P.1.card = k ∧ P.2.Nonempty ∧ Disjoint P.1 P.2

theorem sum_Pl (k : ℕ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ P ∈ Pl n k, f P.1 P.2 = lv k fun S => ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, f S T := by
  have e : powersetCard k (univ : Finset (Fin n)) = univ.filter fun S => S.card = k := by ext S; simp [mem_powersetCard]
  rw [Pl, lv, e, sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [sum_filter]; exact sum_congr rfl fun T _ => by simp [h]
  · exact sum_eq_zero fun T _ => by simp [h]

/-- The size of the marked vector at one frequency. -/
def mψ (m κ q e x : ℝ) : ℝ := √((m - 1) * κ) / 2 * (x ^ 2 * exp (q * x ^ 2 / 2) * (1 + e * x ^ 4 + 1.6 * e ^ 2 * x ^ 8))

theorem mix_near (h4 : 4 ≤ m) (h20 : m ≤ 20) (hκ : 0 ≤ κ) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (hf : m * √C * Yo ≤ 9.8)
    (he : e = C * (m / 24 + (1 + (m - 1) * κ) / 8)) (hq : q = 2 * √C * max 0 (1 / 2 - m / 12)) (he2 : e * Yo ^ 2 ≤ 2.46) {x : ℝ} (hx : x ∈ Nr C (B4 v)) (l : ℕ) :
    ((2 * l + 1).factorial : ℝ) * ∑ P ∈ Pl n (2 * l + 1), κ ^ P.2.card * ((∏ i ∈ P.1, v i) * GX m v P.1 P.2 x) ^ 2 ≤ B4 v * mψ m κ q e x ^ 2 := by
  have b0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have m1 : 1 ≤ m := by linarith
  have w0 (i : Fin n) : 0 ≤ v i ^ 2 * x ^ 2 := by positivity
  have mw (i : Fin n) : m * (v i ^ 2 * x ^ 2) ≤ 9.8 := by have := mul_le_mul_of_nonneg_left (near_w hx i) (by linarith : 0 ≤ m); linarith
  set g := m / 12 + (1 + (m - 1) * κ) / 4 with hg
  have g0 : 0 ≤ g := by have := mul_nonneg (by linarith : 0 ≤ m - 1) hκ; positivity
  set E := exp (q * x ^ 2 / 2) with hE
  have mk (i : Fin n) : κ * mu m (v i ^ 2 * x ^ 2) ^ 2 ≤ κ * ((m - 1) / 4 * E ^ 2) * (v i ^ 2 * x ^ 2) ^ 2 := by
    have k := mask_sq m1 (w0 i) (mw i) (u := √C * x ^ 2) (mul_le_mul_of_nonneg_right ((v_le v i).trans (sqrt_le_sqrt hB)) (sq_nonneg x))
    rw [show max 0 (1 / 2 - m / 12) * (√C * x ^ 2) = q * x ^ 2 / 2 by rw [hq]; ring] at k
    have := mul_le_mul_of_nonneg_left k hκ; linarith
  -- the unmarked product
  set t := g * (B4 v * x ^ 4) / 2 with ht
  have t0 : 0 ≤ t := by positivity
  have bx : B4 v * x ^ 4 ≤ C * Yo ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hx.2 2
    rwa [mul_pow, mul_pow, sq_sqrt b0.le, sq_sqrt C0.le, ← pow_mul, mul_comm, mul_comm (Yo ^ 2)] at this
  have eg : e = C * g / 2 := by rw [he, hg]; ring
  have t1 : t ≤ 2.46 := by
    refine le_trans ?_ he2
    rw [eg, ht]; have := mul_le_mul_of_nonneg_left bx g0; linarith
  have t2 : t ≤ e * x ^ 4 := by
    rw [eg, ht]; have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ x ^ 4)) g0; linarith
  have pA : ∏ i, exp (g * (v i ^ 2 * x ^ 2) ^ 2) = exp t ^ 2 := by rw [← exp_sum, sum_B, ← exp_natCast_mul]; congr 1; rw [ht]; push_cast; ring
  have et : exp t ≤ 1 + e * x ^ 4 + 1.6 * e ^ 2 * x ^ 8 := by
    refine (exp_quad t0 t1).trans ?_
    have := pow_le_pow_left₀ t0 t2 2
    linarith [show (e * x ^ 4) ^ 2 = e ^ 2 * x ^ 8 by ring]
  have one (S : Finset (Fin n)) : ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, κ ^ T.card * ((∏ i ∈ S, v i) * GX m v S T x) ^ 2 ≤ (∏ i ∈ S, v i ^ 2) * (B4 v * mψ m κ q e x ^ 2) := by
    have e1 : ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, κ ^ T.card * ((∏ i ∈ S, v i) * GX m v S T x) ^ 2 = (∏ i ∈ S, v i ^ 2) * ∑ T : Finset (Fin n) with T.Nonempty ∧ Disjoint S T, κ ^ T.card * GX m v S T x ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun T _ => by rw [prod_pow]; ring
    rw [e1, sum_T]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => sq_nonneg _)
    have k := marked (univ \ S) (a := fun i => Fl m (v i ^ 2 * x ^ 2) ^ 2) (b := fun i => κ * mu m (v i ^ 2 * x ^ 2) ^ 2) (A := fun i => exp (g * (v i ^ 2 * x ^ 2) ^ 2))
      (fun i => sq_nonneg _) (fun i => by positivity) (fun i => one_le_exp (by positivity)) (fun i => unmarked m1 hκ (w0 i))
    have p1 : ∏ i ∈ univ \ S, exp (g * (v i ^ 2 * x ^ 2) ^ 2) ≤ exp t ^ 2 := by
      rw [← pA, ← prod_sdiff (subset_univ S)]
      exact le_mul_of_one_le_right (prod_nonneg fun i _ => (exp_pos _).le) (one_le_prod₀ fun i _ => one_le_exp (by positivity))
    have p2 : ∑ i ∈ univ \ S, κ * mu m (v i ^ 2 * x ^ 2) ^ 2 ≤ κ * ((m - 1) / 4 * E ^ 2) * B4 v * x ^ 4 := by
      rw [← sum_B]
      exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset) fun i _ _ => by positivity).trans (sum_le_sum fun i _ => mk i)
    have s1 : ∏ i ∈ S, Tl m (v i ^ 2 * x ^ 2) ^ 2 ≤ 1 := prod_le_one₀ (fun i _ => sq_nonneg _) fun i _ => by
      have := (factors.2 m _ h4 h20 (w0 i)).2 (mw i)
      exact pow_le_one₀ this.1 this.2.1
    have p3 : 0 ≤ (∑ i ∈ univ \ S, κ * mu m (v i ^ 2 * x ^ 2) ^ 2) * ∏ i ∈ univ \ S, exp (g * (v i ^ 2 * x ^ 2) ^ 2) :=
      mul_nonneg (sum_nonneg fun i _ => by positivity) (prod_nonneg fun i _ => (exp_pos _).le)
    have m10 : 0 ≤ m - 1 := by linarith
    calc _ ≤ (∏ i ∈ S, Tl m (v i ^ 2 * x ^ 2) ^ 2) * ((∑ i ∈ univ \ S, κ * mu m (v i ^ 2 * x ^ 2) ^ 2) * ∏ i ∈ univ \ S, exp (g * (v i ^ 2 * x ^ 2) ^ 2)) := mul_le_mul_of_nonneg_left k (prod_nonneg fun i _ => sq_nonneg _)
      _ ≤ (∑ i ∈ univ \ S, κ * mu m (v i ^ 2 * x ^ 2) ^ 2) * ∏ i ∈ univ \ S, exp (g * (v i ^ 2 * x ^ 2) ^ 2) := mul_le_of_le_one_left p3 s1
      _ ≤ (κ * ((m - 1) / 4 * E ^ 2) * B4 v * x ^ 4) * exp t ^ 2 := mul_le_mul p2 p1 (prod_nonneg fun i _ => (exp_pos _).le) (by positivity)
      _ ≤ (κ * ((m - 1) / 4 * E ^ 2) * B4 v * x ^ 4) * (1 + e * x ^ 4 + 1.6 * e ^ 2 * x ^ 8) ^ 2 := by gcongr
      _ = B4 v * (((m - 1) * κ) * (1 / 4 * (x ^ 2 * E * (1 + e * x ^ 4 + 1.6 * e ^ 2 * x ^ 8)) ^ 2)) := by ring
      _ = _ := by rw [mψ, ← sq_sqrt (mul_nonneg m10 hκ)]; rw [sqrt_sq (sqrt_nonneg _)]; ring
  have d := draw0 (c := fun i => v i ^ 2) (fun i => sq_nonneg _) (2 * l + 1)
  rw [hv, one_pow] at d
  rw [sum_Pl (2 * l + 1) fun S T => κ ^ T.card * ((∏ i ∈ S, v i) * GX m v S T x) ^ 2]
  have p0 : 0 ≤ B4 v * mψ m κ q e x ^ 2 := by positivity
  calc _ ≤ ((2 * l + 1).factorial : ℝ) * lv (2 * l + 1) fun S => (∏ i ∈ S, v i ^ 2) * (B4 v * mψ m κ q e x ^ 2) := mul_le_mul_of_nonneg_left (lv_mono fun S _ => one S) (by positivity)
    _ = (((2 * l + 1).factorial : ℝ) * lv (2 * l + 1) fun S => ∏ i ∈ S, v i ^ 2) * (B4 v * mψ m κ q e x ^ 2) := by rw [lv, lv, ← sum_mul]; ring
    _ ≤ 1 * (B4 v * mψ m κ q e x ^ 2) := mul_le_mul_of_nonneg_right d p0
    _ = _ := one_mul _

theorem sqk (hκ : 0 ≤ κ) (k : ℕ) (a : ℝ) : (√κ ^ k * a) ^ 2 = κ ^ k * a ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, sq_sqrt hκ]

/-- One degree in the near range. -/
theorem mix_lvl (hW : Continuous M.W) (hκ : 0 < κ) (e0 : 0 ≤ e) (hv : ∑ i, v i ^ 2 = 1) (l : ℕ) {I : ℝ}
    (near : ∀ x ∈ Nr C (B4 v), ((2 * l + 1).factorial : ℝ) * ∑ P ∈ Pl n (2 * l + 1), κ ^ P.2.card * ((∏ i ∈ P.1, v i) * GX m v P.1 P.2 x) ^ 2 ≤ B4 v * mψ m κ q e x ^ 2)
    (i2 : IntegrableOn (fun x => x ^ (2 * l) * mψ m κ q e x * |M.W x|) (Set.Ioi 0)) (b2 : Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * l) * mψ m κ q e x * |M.W x|) ≤ I) :
    (∀ P ∈ Pl n (2 * l + 1), IntegrableOn (xI M.W m v P) (Nr C (B4 v))) ∧
    ∑ P ∈ Pl n (2 * l + 1), (√κ ^ P.2.card * ∫ x in Nr C (B4 v), xI M.W m v P x) ^ 2 ≤ B4 v * (I ^ 2 / ((2 * l + 1).factorial : ℝ)) := by
  have K := Ko_pos
  have b0 := B4_pos hv
  have f0 : (0 : ℝ) < ((2 * l + 1).factorial : ℝ) := by positivity
  have Rm := Nr_meas C (B4 v)
  have Rs := Nr_sub C (B4 v)
  have ψ0 (x : ℝ) : 0 ≤ mψ m κ q e x := by rw [mψ]; positivity
  have j2 := i2.mono_set Rs
  set N := √(B4 v / ((2 * l + 1).factorial : ℝ)) with hN
  have N2 : N ^ 2 = B4 v / ((2 * l + 1).factorial : ℝ) := sq_sqrt (by positivity)
  have N0 : 0 ≤ N := sqrt_nonneg _
  set g : ℝ → ℝ := fun x => Ko * N * (x ^ (2 * l) * mψ m κ q e x * |M.W x|) with hg
  have gi : IntegrableOn g (Nr C (B4 v)) := j2.const_mul _
  have g0 (x : ℝ) (hx : x ∈ Nr C (B4 v)) : 0 ≤ g x := by have : 0 < x := hx.1; have := ψ0 x; positivity
  have pt (x : ℝ) (hx : x ∈ Nr C (B4 v)) : ∑ P ∈ Pl n (2 * l + 1), (√κ ^ P.2.card * xI M.W m v P x) ^ 2 ≤ g x ^ 2 := by
    have k := near x hx
    rw [mul_comm, ← le_div_iff₀ f0, mul_div_right_comm, ← N2] at k
    have e1 : ∑ P ∈ Pl n (2 * l + 1), (√κ ^ P.2.card * xI M.W m v P x) ^ 2 = (Ko * (|M.W x| * x ^ (2 * l))) ^ 2 * ∑ P ∈ Pl n (2 * l + 1), κ ^ P.2.card * ((∏ i ∈ P.1, v i) * GX m v P.1 P.2 x) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun P hP => ?_
      rw [sqk hκ.le, xI, (mem_filter.1 hP).2.1, Nat.add_sub_cancel, mul_pow Ko (|M.W x| * _), mul_pow |M.W x|, sq_abs]; ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans (le_of_eq ?_)
    rw [hg]; ring
  have s0 (P : Finset (Fin n) × Finset (Fin n)) (hP : P ∈ Pl n (2 * l + 1)) : IntegrableOn (fun x => √κ ^ P.2.card * xI M.W m v P x) (Nr C (B4 v)) := by
    refine Integrable.mono' gi ((xI_cont hW m v P).const_mul _).aestronglyMeasurable ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => ?_))
    rw [norm_eq_abs]
    exact abs_le_of_sq_le_sq ((single_le_sum (f := fun P => (√κ ^ P.2.card * xI M.W m v P x) ^ 2) (fun _ _ => sq_nonneg _) hP).trans (pt x hx)) (g0 x hx)
  constructor
  · intro P hP
    refine IntegrableOn.congr_fun ((s0 P hP).const_mul (1 / √κ ^ P.2.card)) (fun x _ => ?_) Rm
    have := (pow_pos (sqrt_pos.2 hκ) P.2.card).ne'
    field_simp
  · have k := mink (μ := volume.restrict (Nr C (B4 v))) (Pl n (2 * l + 1)) (f := fun P x => √κ ^ P.2.card * xI M.W m v P x) (g := g) s0 gi ((ae_restrict_iff' Rm).2 (.of_forall g0)) ((ae_restrict_iff' Rm).2 (.of_forall pt))
    simp only [integral_const_mul] at k
    refine k.trans ?_
    have mo : ∫ x in Nr C (B4 v), x ^ (2 * l) * mψ m κ q e x * |M.W x| ≤ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * l) * mψ m κ q e x * |M.W x| := by
      refine setIntegral_mono_set i2 ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)) (.of_forall Rs)
      have : (0 : ℝ) < x := hx
      have := ψ0 x
      simp only [Pi.zero_apply]; positivity
    have k2 : ∫ x in Nr C (B4 v), g x ≤ N * I := by
      rw [hg, integral_const_mul]
      calc _ = N * (Ko * ∫ x in Nr C (B4 v), x ^ (2 * l) * mψ m κ q e x * |M.W x|) := by ring
        _ ≤ N * I := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left mo K.le).trans b2) N0
    refine (pow_le_pow_left₀ (setIntegral_nonneg Rm g0) k2 2).trans (le_of_eq ?_)
    rw [mul_pow, N2]; ring

end
end Every.Band.Dual.Nrm
