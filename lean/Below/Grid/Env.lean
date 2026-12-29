import Below.Grid.Point
import Below.Grid.Exc

/-! # The two bounds of `1 + e_S` -/
namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small Wide MeasureTheory
open scoped Nat
set_option linter.unusedSectionVars false
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s d H R : ℝ}

/-- Factors between `1 - δ_i` and one, of which at most one is negative. -/
theorem prod_low_one {ι : Type*} [DecidableEq ι] (A : Finset ι) (F δ : ι → ℝ) (h0 : ∀ i ∈ A, 1 - δ i ≤ F i) (h1 : ∀ i ∈ A, F i ≤ 1) (hn : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 ≤ F i ∨ 0 ≤ F j) :
    ∏ i ∈ A, F i ≤ 1 ∧ ((∀ i ∈ A, 0 ≤ F i) ∧ 0 ≤ ∏ i ∈ A, F i ∧ 1 - ∑ i ∈ A, δ i ≤ ∏ i ∈ A, F i ∨ ∃ i ∈ A, 1 - δ i ≤ ∏ i ∈ A, F i ∧ ∏ i ∈ A, F i ≤ 0) := by
  by_cases h : ∀ i ∈ A, 0 ≤ F i
  · refine ⟨prod_le_one₀ h h1, Or.inl ⟨h, prod_nonneg h, ?_⟩⟩
    have h2 := prod_one_sub A (fun i => 1 - F i) (fun i hi => by linarith [h1 i hi]) fun i hi => by linarith [h i hi]
    simp only [sub_sub_cancel] at h2
    exact le_trans (sub_le_sub_left (sum_le_sum fun i hi => by linarith [h0 i hi]) 1) h2
  · push Not at h
    obtain ⟨i, hi, hF⟩ := h
    have h2 : ∀ j ∈ A.erase i, 0 ≤ F j := fun j hj => (hn i hi j (mem_erase.1 hj).2 (mem_erase.1 hj).1.symm).resolve_left (not_le.2 hF)
    have p0 := prod_nonneg h2
    have p1 := prod_le_one₀ h2 fun j hj => h1 j (mem_erase.1 hj).2
    have e := mul_prod_erase A F hi
    have h3 : F i * 1 ≤ F i * ∏ j ∈ A.erase i, F j := mul_le_mul_of_nonpos_left p1 hF.le
    have h4 : F i * ∏ j ∈ A.erase i, F j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hF.le p0
    exact ⟨by linarith, Or.inr ⟨i, hi, by linarith [h0 i hi], by linarith⟩⟩

theorem exp_two {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := GR_nonneg 3 √(2 * x)
  rw [GR, sq_sqrt (by positivity)] at h1
  simp only [sum_range_succ, sum_range_zero] at h1
  norm_num [Nat.factorial] at h1; linarith

/-- The multiplier, `c = (2.27 H s)²`. -/
theorem km_env (hs : 0 < s) (hH : 0 < H) {t : ℝ} (ht : 0 < t) (h : 2.27 * H * s * t ≤ 1.6) :
    1 - (2.27 * H * s) ^ 2 * t ^ 2 / 24 ≤ km (t / LH H s) ∧ km (t / LH H s) ≤ 1 - (2.27 * H * s) ^ 2 * t ^ 2 / 40 := by
  have p0 := pi_gt_three
  have e : π * (t / LH H s) = 2.27 * H * s * t / 2 := by unfold LH; field_simp
  have x0 : 0 < 2.27 * H * s * t / 2 := by positivity
  have h0 : 0 < t / LH H s := div_pos ht (by unfold LH; positivity)
  have h1 : t / LH H s < 1 := by
    have h2 : π * (t / LH H s) < π * 1 := by rw [e]; linarith
    exact lt_of_mul_lt_mul_left h2 pi_pos.le
  rw [km_in h0 h1, e]
  refine ⟨le_trans (le_of_eq (by ring)) (kk_quad x0 (by linarith)), (kk_up10 x0 (by linarith)).trans (le_of_eq (by ring))⟩

variable (h : Dir v s d)
include h

theorem v2_le (i : Fin n) : v i ^ 2 ≤ s := by
  have h1 : (v i ^ 2) ^ 2 ≤ s ^ 2 := by rw [← h.B, B4, ← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
  exact le_of_sq_le_sq h1 h.s0.le

/-- The product of all the factors at a frequency; `E = B - b'`. -/
theorem prod_env (S : Finset (Fin n)) {t : ℝ} (hst : s * t ^ 2 ≤ 3.42) {κ α : ℝ} (hκ : 1 - α ≤ κ) (hκ1 : κ ≤ 1) (hκ0 : 0 ≤ κ) :
    exp (aS v S * t ^ 2 / 3) * (1 - α - ((B4 v - bS v S) / 12 + 0.008 * bS v S) * t ^ 4 - 0.041 * D6 v * t ^ 6) ≤
      κ * ((∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2)) ∧
    κ * ((∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2)) ≤
      exp (aS v S * t ^ 2 / 3) * (κ * (1 - (B4 v - bS v S) * t ^ 4 / 12 + ((B4 v - bS v S) * t ^ 4 / 12) ^ 2 / 2)) := by
  have y0 : ∀ i, 0 ≤ v i ^ 2 * t ^ 2 := fun i => by positivity
  have y1 : ∀ i, v i ^ 2 * t ^ 2 ≤ 3.42 := fun i => (mul_le_mul_of_nonneg_right (v2_le h i) (sq_nonneg t)).trans hst
  have hE : ∑ i ∈ univ \ S, v i ^ 4 = B4 v - bS v S := by rw [B4, bS, ← sum_sdiff (subset_univ S)]; ring
  have E0 : 0 ≤ B4 v - bS v S := by rw [← hE]; exact sum_nonneg fun i _ => by positivity
  have b0 := bS_nonneg v S
  have D0 : 0 ≤ D6 v := sum_nonneg fun i _ => by positivity
  -- the factors in `S`
  obtain ⟨τ, hτ, τ1, τ0, τ2⟩ : ∃ τ, ∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2) = exp (aS v S * t ^ 2 / 3) * τ ∧ τ ≤ 1 ∧ 0 ≤ τ ∧ 1 - 0.008 * bS v S * t ^ 4 ≤ τ := by
    have g : ∀ i, Dual.Tl 1 (v i ^ 2 * t ^ 2) = exp (v i ^ 2 * t ^ 2 / 3) * (Dual.Tl 1 (v i ^ 2 * t ^ 2) / exp (v i ^ 2 * t ^ 2 / 3)) := fun i => by rw [mul_div_cancel₀ _ (exp_pos _).ne']
    have g1 : ∀ i, Dual.Tl 1 (v i ^ 2 * t ^ 2) / exp (v i ^ 2 * t ^ 2 / 3) ≤ 1 := fun i => (div_le_one (exp_pos _)).2 (T_env (y0 i) (y1 i)).2.1
    have g2 : ∀ i, 1 - 0.008 * (v i ^ 2 * t ^ 2) ^ 2 ≤ Dual.Tl 1 (v i ^ 2 * t ^ 2) / exp (v i ^ 2 * t ^ 2 / 3) := fun i => by
      rw [le_div_iff₀ (exp_pos _), mul_comm]; exact (T_env (y0 i) (y1 i)).1
    have g3 : ∀ i, 0 ≤ Dual.Tl 1 (v i ^ 2 * t ^ 2) / exp (v i ^ 2 * t ^ 2 / 3) := fun i => (T_env (y0 i) (y1 i)).2.2.trans (g2 i)
    refine ⟨∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2) / exp (v i ^ 2 * t ^ 2 / 3), ?_, prod_le_one₀ (fun i _ => g3 i) fun i _ => g1 i, prod_nonneg fun i _ => g3 i, ?_⟩
    · rw [prod_congr rfl fun i _ => g i, prod_mul_distrib, ← exp_sum]
      congr 2; · rw [aS, ← sum_div, ← sum_mul]
    · have := prod_one_sub S (fun i => 0.008 * (v i ^ 2 * t ^ 2) ^ 2) (fun i _ => by positivity) fun i _ => by linarith [(T_env (y0 i) (y1 i)).2.2]
      refine le_trans (le_of_eq ?_) (this.trans (prod_le_prod₀ (fun i _ => (T_env (y0 i) (y1 i)).2.2) fun i _ => g2 i))
      rw [bS, mul_assoc, sum_mul, mul_sum]; congr 1; exact sum_congr rfl fun i _ => by ring
  -- the factors outside
  have hneg : ∀ i ∈ univ \ S, ∀ j ∈ univ \ S, i ≠ j → 0 ≤ Fl 1 (v i ^ 2 * t ^ 2) ∨ 0 ≤ Fl 1 (v j ^ 2 * t ^ 2) := fun i _ j _ hij => by
    by_contra hc; push Not at hc
    have a1 : (π / 2) ^ 2 < v i ^ 2 * t ^ 2 := not_le.1 fun h' => absurd ((F_env (y0 i) (y1 i)).2.2 h') (not_le.2 hc.1)
    have a2 : (π / 2) ^ 2 < v j ^ 2 * t ^ 2 := not_le.1 fun h' => absurd ((F_env (y0 j) (y1 j)).2.2 h') (not_le.2 hc.2)
    have a3 : v i ^ 4 + v j ^ 4 ≤ s ^ 2 := by
      rw [← h.B, B4, ← sum_pair hij (f := fun i => v i ^ 4)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity
    have a4 : 2.46 < (π / 2) ^ 2 := by nlinarith [pi_gt_d4]
    have a5 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ t ^ 4 by positivity)
    have a6 : (s * t ^ 2) ^ 2 ≤ 3.42 ^ 2 := pow_le_pow_left₀ (mul_nonneg h.s0.le (sq_nonneg t)) hst 2
    have a7 : 2.46 ^ 2 ≤ (v i ^ 2 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have a8 : 2.46 ^ 2 ≤ (v j ^ 2 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    norm_num at a6 a7 a8; nlinarith
  have hF1 : ∀ i, Fl 1 (v i ^ 2 * t ^ 2) ≤ 1 := fun i => (F_env (y0 i) (y1 i)).2.1.trans (exp_le_one_iff.2 (by rw [neg_nonpos]; positivity))
  obtain ⟨ff1, hff⟩ := prod_low_one (univ \ S) (fun i => Fl 1 (v i ^ 2 * t ^ 2)) (fun i => (v i ^ 2 * t ^ 2) ^ 2 / 12 + 0.041 * (v i ^ 2 * t ^ 2) ^ 3)
    (fun i _ => by linarith [(F_env (y0 i) (y1 i)).1]) (fun i _ => hF1 i) hneg
  have hsum : ∑ i ∈ univ \ S, ((v i ^ 2 * t ^ 2) ^ 2 / 12 + 0.041 * (v i ^ 2 * t ^ 2) ^ 3) ≤ (B4 v - bS v S) / 12 * t ^ 4 + 0.041 * D6 v * t ^ 6 := by
    rw [sum_add_distrib, ← hE, sum_div, sum_mul]
    refine add_le_add (le_of_eq (sum_congr rfl fun i _ => by ring)) ?_
    rw [D6, mul_sum, sum_mul]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity).trans (le_of_eq (sum_congr rfl fun i _ => by ring))
  have hone : ∀ i ∈ univ \ S, (v i ^ 2 * t ^ 2) ^ 2 / 12 + 0.041 * (v i ^ 2 * t ^ 2) ^ 3 ≤ (B4 v - bS v S) / 12 * t ^ 4 + 0.041 * D6 v * t ^ 6 := fun i hi =>
    (single_le_sum (f := fun i => (v i ^ 2 * t ^ 2) ^ 2 / 12 + 0.041 * (v i ^ 2 * t ^ 2) ^ 3) (fun i _ => by positivity) hi).trans hsum
  set ff := ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2)
  have e0 := exp_pos (aS v S * t ^ 2 / 3)
  have e1 : κ * (exp (aS v S * t ^ 2 / 3) * τ * ff) = exp (aS v S * t ^ 2 / 3) * (κ * τ * ff) := by ring
  rw [hτ, e1]
  refine ⟨mul_le_mul_of_nonneg_left ?_ e0.le, mul_le_mul_of_nonneg_left ?_ e0.le⟩
  · have b1 : 0 ≤ 0.008 * bS v S * t ^ 4 := by positivity
    have kτ0 := mul_nonneg hκ0 τ0
    have kτ1 : κ * τ ≤ 1 := (mul_le_mul hκ1 τ1 τ0 zero_le_one).trans (by norm_num)
    rcases hff with ⟨_, f0, f1⟩ | ⟨i, hi, f1, f2⟩
    · have k1 : 1 - α - 0.008 * bS v S * t ^ 4 ≤ κ * τ := by nlinarith [mul_nonneg (sub_nonneg.2 hκ1) (sub_nonneg.2 τ1)]
      nlinarith [mul_nonneg (sub_nonneg.2 kτ1) (sub_nonneg.2 ff1)]
    · have k1 : 1 * ff ≤ κ * τ * ff := mul_le_mul_of_nonpos_right kτ1 f2
      linarith [hone i hi]
  · set x := (B4 v - bS v S) * t ^ 4 / 12
    have x0 : 0 ≤ x := by positivity
    have g0 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hκ0
    rcases hff with ⟨f, f0, _⟩ | ⟨i, _, _, f2⟩
    · have k1 : ff ≤ exp (-x) := by
        refine (prod_le_prod₀ f fun i _ => (F_env (y0 i) (y1 i)).2.1).trans (le_of_eq ?_)
        rw [← exp_sum]; congr 1; simp only [x]; rw [← hE, sum_mul, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
      calc τ * ff ≤ 1 * ff := mul_le_mul_of_nonneg_right τ1 f0
        _ ≤ _ := by rw [one_mul]; exact k1.trans (exp_two x0)
    · exact (mul_nonpos_of_nonneg_of_nonpos τ0 f2).trans g0

omit h in
/-- Linear combinations of the `J_i'`. -/
theorem Ji_comb (k : ℕ) (a : ℝ) (hR : 0 < R) (q0 q1 q2 q3 q4 : ℝ) :
    k0 / ((k - 2)‼ : ℕ) * ∫ t in Set.Ioc (0 : ℝ) R, t ^ (k - 1) * exp (-(t ^ 2 / 2)) * (exp (a * t ^ 2 / 3) * (q0 + q1 * t ^ 2 + q2 * t ^ 4 + q3 * t ^ 6 + q4 * t ^ 8)) =
      q0 * Ji R k 0 a + q1 * Ji R k 1 a + q2 * Ji R k 2 a + q3 * Ji R k 3 a + q4 * Ji R k 4 a := by
  have i : ∀ i, IntervalIntegrable (fun x : ℝ => x ^ (k - 1 + 2 * i) * exp (-(x ^ 2 / 2)) * exp (a * x ^ 2 / 3)) volume 0 R := fun i => Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [Ji]
  rw [← intervalIntegral.integral_of_le hR.le]
  have e : ∀ c : ℝ, ∀ i, c * (k0 / ((k - 2)‼ : ℕ) * ∫ x in (0 : ℝ)..R, x ^ (k - 1 + 2 * i) * exp (-(x ^ 2 / 2)) * exp (a * x ^ 2 / 3)) =
      k0 / ((k - 2)‼ : ℕ) * ∫ x in (0 : ℝ)..R, c * (x ^ (k - 1 + 2 * i) * exp (-(x ^ 2 / 2)) * exp (a * x ^ 2 / 3)) := fun c i => by rw [intervalIntegral.integral_const_mul]; ring
  rw [e, e, e, e, e, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← intervalIntegral.integral_add ((i 0).const_mul _) ((i 1).const_mul _),
    ← intervalIntegral.integral_add (((i 0).const_mul _).add ((i 1).const_mul _)) ((i 2).const_mul _),
    ← intervalIntegral.integral_add ((((i 0).const_mul _).add ((i 1).const_mul _)).add ((i 2).const_mul _)) ((i 3).const_mul _),
    ← intervalIntegral.integral_add (((((i 0).const_mul _).add ((i 1).const_mul _)).add ((i 2).const_mul _)).add ((i 3).const_mul _)) ((i 4).const_mul _)]
  congr 2; funext t; ring

theorem ev_env (hH : 0 < H) (hR : 0 < R) (hsR : s * R ^ 2 ≤ 3.42) (hwR : 2.27 * H * s * R ≤ 1.6) (S : Finset (Fin n)) {k : ℕ} (hk : S.card = k) :
    evLo R s ((2.27 * H * s) ^ 2) (s ^ 3 * d) k (uS v s S) (wS v s S) ≤ Ev km (LH H s) R v S ∧ Ev km (LH H s) R v S ≤ evHi R s ((2.27 * H * s) ^ 2) k (uS v s S) (wS v s S) := by
  have s0 := h.s0
  have ea : s * uS v s S = aS v S := by rw [uS]; field_simp
  have eb : s ^ 2 * wS v s S = bS v S := by rw [wS]; field_simp
  have eB := h.B; have eD := h.D
  set c := (2.27 * H * s) ^ 2 with hc
  have c0 : 0 ≤ c := sq_nonneg _
  have C0 : 0 ≤ k0 / ((k - 2)‼ : ℕ) := by have := k0_pos; positivity
  have L0 : 0 < LH H s := by unfold LH; positivity
  have pt : ∀ t ∈ Set.Ioc (0 : ℝ) R, km (t / LH H s) * (t ^ (k - 1) * ((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i))) =
      t ^ (k - 1) * exp (-(t ^ 2 / 2)) * (km (t / LH H s) * ((∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2))) := fun t _ => by
    rw [prod_gauss h.unit, show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]; ring
  have env := fun t (ht : t ∈ Set.Ioc (0 : ℝ) R) => by
    have h1 := km_env s0 hH ht.1 (le_trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hwR)
    rw [← hc] at h1
    exact prod_env h S (t := t) (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) s0.le) hsR) (κ := km (t / LH H s)) (α := c * t ^ 2 / 24) (by linarith [h1.1]) (km_le _) (km_nn _)
  have iE : IntegrableOn (fun t => km (t / LH H s) * (t ^ (k - 1) * ((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i)))) (Set.Ioc 0 R) := by
    have hcont : Continuous fun t : ℝ => t ^ (k - 1) * ((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i)) := by fun_prop
    exact (hcont.integrableOn_Ioc).bdd_mul (c := 1) ((km_meas.comp (measurable_id.div_const _)).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (km_nn _)]; exact km_le _)
  have iG : ∀ q0 q1 q2 q3 q4 : ℝ, IntegrableOn (fun t : ℝ => t ^ (k - 1) * exp (-(t ^ 2 / 2)) * (exp (aS v S * t ^ 2 / 3) * (q0 + q1 * t ^ 2 + q2 * t ^ 4 + q3 * t ^ 6 + q4 * t ^ 8))) (Set.Ioc 0 R) := fun q0 q1 q2 q3 q4 =>
    Continuous.integrableOn_Ioc (by fun_prop)
  have w0 : ∀ t ∈ Set.Ioc (0 : ℝ) R, 0 ≤ t ^ (k - 1) * exp (-(t ^ 2 / 2)) := fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (exp_pos _).le
  have b0 := bS_nonneg v S
  have E0 : 0 ≤ B4 v - bS v S := by
    rw [B4, bS, ← sum_sdiff (subset_univ S), add_sub_cancel_right]; exact sum_nonneg fun i _ => by positivity
  rw [Ev, hk]
  constructor
  · have h1 := Ji_comb (R := R) k (aS v S) hR 1 (-(c / 24)) (-((B4 v - bS v S) / 12 + 0.008 * bS v S)) (-(0.041 * D6 v)) 0
    rw [evLo, ea, show s ^ 2 * (1 - wS v s S) = B4 v - bS v S by rw [eB, ← eb]; ring, eb, ← eD]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (setIntegral_mono_on (iG 1 (-(c / 24)) (-((B4 v - bS v S) / 12 + 0.008 * bS v S)) (-(0.041 * D6 v)) 0) iE measurableSet_Ioc fun t ht => ?_) C0)
    · rw [h1]; ring
    · rw [pt t ht]; refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (env t ht).1) (w0 t ht)
      congr 1; ring
  · have h1 := Ji_comb (R := R) k (aS v S) hR 1 (-(c / 40)) (-((B4 v - bS v S) / 12)) (c * (B4 v - bS v S) / 480) ((B4 v - bS v S) ^ 2 / 288)
    rw [evHi, ea, show s ^ 2 * (1 - wS v s S) = B4 v - bS v S by rw [eB, ← eb]; ring]
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on iE (iG 1 (-(c / 40)) (-((B4 v - bS v S) / 12)) (c * (B4 v - bS v S) / 480) ((B4 v - bS v S) ^ 2 / 288)) measurableSet_Ioc fun t ht => ?_) C0) (le_of_eq ?_)
    · rw [pt t ht]; refine mul_le_mul_of_nonneg_left ((env t ht).2.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)) (w0 t ht)
      have h2 := (km_env s0 hH ht.1 (le_trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hwR)).2
      rw [← hc] at h2
      set x := (B4 v - bS v S) * t ^ 4 / 12 with hx
      have x0 : 0 ≤ x := by positivity
      have g0 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
      refine (mul_le_mul_of_nonneg_right h2 g0).trans ?_
      have : 0 ≤ c * t ^ 2 / 40 * (x ^ 2 / 2) := by positivity
      have e : 1 + -(c / 40) * t ^ 2 + -((B4 v - bS v S) / 12) * t ^ 4 + c * (B4 v - bS v S) / 480 * t ^ 6 + (B4 v - bS v S) ^ 2 / 288 * t ^ 8 =
          (1 - c * t ^ 2 / 40) * (1 - x) + x ^ 2 / 2 := by rw [hx]; ring
      rw [e]; linarith
    · rw [h1]; ring

/-- The range of `u` and `v'`. -/
theorem uw_range (S : Finset (Fin n)) {k : ℕ} (hk : S.card = k) (k1 : 1 ≤ k) :
    0 ≤ uS v s S ∧ uS v s S ^ 2 / k ≤ wS v s S ∧ wS v s S ≤ uS v s S ^ 2 ∧ wS v s S ≤ 1 ∧ wS v s S ^ 2 ≤ uS v s S * d := by
  have s0 := h.s0
  have a0 := aS_nonneg v S
  have b0 := bS_nonneg v S
  have hb : ∀ i, v i ^ 4 = (v i ^ 2) ^ 2 := fun i => by ring
  have c1 : aS v S ^ 2 ≤ k * bS v S := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => v i ^ 2)
    rw [hk] at this; simpa only [aS, bS, hb] using this
  have c2 : bS v S ≤ aS v S ^ 2 := by simp only [aS, bS, hb]; exact sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg _
  have c3 : bS v S ≤ s ^ 2 := by rw [← h.B, B4, bS]; exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => by positivity
  have c4 : bS v S ^ 2 ≤ aS v S * (s ^ 3 * d) := by
    have h1 := sum_mul_sq_le_sq_mul_sq S (fun i => |v i|) (fun i => |v i| * v i ^ 2)
    have e1 : ∑ i ∈ S, |v i| * (|v i| * v i ^ 2) = bS v S := sum_congr rfl fun i _ => by rw [← mul_assoc, abs_mul_abs_self]; ring
    have e2 : ∑ i ∈ S, |v i| ^ 2 = aS v S := sum_congr rfl fun i _ => sq_abs _
    have e3 : ∑ i ∈ S, (|v i| * v i ^ 2) ^ 2 ≤ s ^ 3 * d := by
      rw [← h.D, D6]; refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => by positivity)
      rw [mul_pow, sq_abs]; ring
    rw [e1, e2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left e3 a0)
  have k0' : (0 : ℝ) < k := by exact_mod_cast k1
  refine ⟨div_nonneg a0 s0.le, ?_, ?_, ?_, ?_⟩
  · rw [uS, wS, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg s]
  · rw [uS, wS, div_pow]; exact div_le_div_of_nonneg_right c2 (by positivity)
  · rw [wS]; exact (div_le_one (by positivity)).2 c3
  · rw [uS, wS, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) s0]
    have := mul_le_mul_of_nonneg_right c4 s0.le
    linarith [show aS v S * (s ^ 3 * d) * s = aS v S * d * (s ^ 2) ^ 2 by ring]

omit h in
theorem envelope : Envelope := by
  intro n v s d h S k hk k1
  refine ⟨uw_range h S hk k1, fun H R hH hR h1 h2 => ev_env h hH hR h1 h2 S hk, fun m => ?_⟩
  have := coef_ec h S m
  rwa [show aS v S = s * uS v s S by rw [uS]; have := h.s0.ne'; field_simp] at this

end
end Every.Band.Grid
