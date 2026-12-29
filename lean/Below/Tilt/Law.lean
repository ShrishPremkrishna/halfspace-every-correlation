import Below.Tilt.One
import Below.Tilt.Interfaces
import Band.Fifteen.Third
import Band.Seven.Abs

/-! # The tilted law: products over the coordinates, and the absolute moments of `V` -/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual MeasureTheory
noncomputable section
variable {n : ℕ} {v a : Fin n → ℝ}

/-- The tilted mean. -/
def ER (a : Fin n → ℝ) (F : Finset (Fin n) → Cube n → ℝ) : ℝ := EQ (1 / 4) fun I x => rho a I * F I x

theorem rho_nonneg (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) (I : Finset (Fin n)) : 0 ≤ rho a I :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [(ha i).1, (ha i).2]

theorem ER_add (F G : Finset (Fin n) → Cube n → ℝ) : (ER a fun I x => F I x + G I x) = ER a F + ER a G := by
  rw [ER, ER, ER, ← EQ_add]; exact EQ_congr fun I x => by ring
theorem ER_mul (c : ℝ) (F : Finset (Fin n) → Cube n → ℝ) : (ER a fun I x => c * F I x) = c * ER a F := by
  rw [ER, ER, ← EQ_mul_left]; exact EQ_congr fun I x => by ring
theorem ER_congr {F G : Finset (Fin n) → Cube n → ℝ} (h : ∀ I x, F I x = G I x) : ER a F = ER a G := EQ_congr fun I x => by rw [h]
theorem ER_mono (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) {F G : Finset (Fin n) → Cube n → ℝ} (h : ∀ I x, F I x ≤ G I x) : ER a F ≤ ER a G :=
  EQ_mono (by norm_num) (by norm_num) fun I x => mul_le_mul_of_nonneg_left (h I x) (rho_nonneg ha I)

/-- A function of the mask with a factor for each coordinate. -/
theorem EI_rho (a g : Fin n → ℝ) : (EI (1 / 4) fun I => rho a I * ∏ i, if i ∈ I then g i else 1) = ∏ i, (1 - (1 + a i) / 4 * (1 - g i)) := by
  have h := EI_prod (1 / 4) (fun i => (1 + a i) * g i) fun i => 1 - a i / 3
  rw [EI_congr fun I => show rho a I * (∏ i, if i ∈ I then g i else 1) = ∏ i, if i ∈ I then (1 + a i) * g i else 1 - a i / 3 by
    rw [rho, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => by split_ifs <;> ring, h]
  exact prod_congr rfl fun i _ => by ring

theorem ER_mask (a : Fin n → ℝ) (F : Finset (Fin n) → Cube n → ℝ) (g : Fin n → ℝ) (h : ∀ I, Ex (F I) = ∏ i, if i ∈ I then g i else 1) :
    ER a F = ∏ i, (1 - (1 + a i) / 4 * (1 - g i)) := by
  rw [← EI_rho, ER, EQ]; exact EI_congr fun I => by rw [Ex_mul_left, h]

theorem ER_one (a : Fin n → ℝ) : (ER a fun _ _ => 1) = 1 := by
  rw [ER_mask a _ (fun _ => 1) fun I => by rw [Ex_const]; simp]; simp

theorem zq_half (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : zq (1 / 4) v I x = lin (fun i => if i ∈ I then 2 * v i else 0) x := by
  have hs : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  rw [zq, hs, lin, lin, sum_div]
  exact sum_congr rfl fun i _ => by unfold restr; split_ifs <;> ring

/-- The characteristic function. -/
theorem ER_cos (v a : Fin n → ℝ) (t : ℝ) : (ER a fun I x => cos (t * zq (1 / 4) v I x)) = ∏ i, (1 - (1 + a i) / 4 * (1 - cos (2 * t * v i))) :=
  ER_mask a _ (fun i => cos (2 * t * v i)) fun I => by
    simp only [zq_half]; rw [Ex_cosP]; refine prod_congr rfl fun i _ => ?_
    split_ifs
    · congr 1; ring
    · simp

theorem Ex_coshP (w : Fin n → ℝ) (s : ℝ) : (Ex fun x => cosh (s * lin w x)) = ∏ i, cosh (s * w i) := by
  have h : ∀ s, (Ex fun x => exp (s * lin w x)) = ∏ i, cosh (s * w i) := fun s => by
    have := Ex_prod fun i b => exp (s * w i * sg b)
    simp only [sg, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg] at this
    rw [show ∏ i, cosh (s * w i) = ∏ i, (exp (s * w i) + exp (-(s * w i))) / 2 from prod_congr rfl fun i _ => cosh_eq _, ← this]
    refine Ex_congr fun x => ?_
    rw [← exp_sum, lin, mul_sum]; congr 1
    exact sum_congr rfl fun i _ => by rw [sg]; split_ifs <;> ring
  have : ∀ x, cosh (s * lin w x) = 1 / 2 * exp (s * lin w x) + 1 / 2 * exp (-s * lin w x) := fun x => by rw [cosh_eq]; ring_nf
  rw [Ex_congr this, Ex_add, Ex_mul_left, Ex_mul_left, h, h]
  simp only [neg_mul, cosh_neg]; ring

theorem ER_cosh (v a : Fin n → ℝ) (t : ℝ) : (ER a fun I x => cosh (t * zq (1 / 4) v I x)) = ∏ i, (1 - (1 + a i) / 4 * (1 - cosh (2 * t * v i))) :=
  ER_mask a _ (fun i => cosh (2 * t * v i)) fun I => by
    simp only [zq_half]; rw [Ex_coshP]; refine prod_congr rfl fun i _ => ?_
    split_ifs
    · congr 1; ring
    · simp

theorem ER_cosh_le (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) (t : ℝ) : (ER a fun I x => cosh (t * zq (1 / 4) v I x)) ≤ exp (t ^ 2 * LL v a / 2 + t ^ 4 * B4 v / 24) := by
  have e : t ^ 2 * LL v a / 2 + t ^ 4 * B4 v / 24 = ∑ i, ((1 + a i) / 4 * (2 * t * v i) ^ 2 / 2 + (2 * t * v i) ^ 4 / 384) := by
    rw [LL, B4, mul_sum, mul_sum, sum_div, sum_div, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [ER_cosh, e, exp_sum]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · nlinarith [one_le_cosh (2 * t * v i), (ha i).1]
  · have := cosh_one (p := (1 + a i) / 4) (by linarith [(ha i).1]) (2 * t * v i)
    refine le_trans (le_of_eq ?_) this; ring

/-- The characteristic function from below. -/
theorem ER_cos_ge (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) (t : ℝ) : exp (-(t ^ 2 * LL v a / 2)) * (1 - qq v a * t ^ 4 / 24) ≤ ER a fun I x => cos (t * zq (1 / 4) v I x) := by
  have e : -(t ^ 2 * LL v a / 2) + -(qq v a * t ^ 4 / 24) = ∑ i, -((1 + a i) / 4 * ((2 * t * v i) ^ 2 / 2 + max 0 (3 * ((1 + a i) / 4) - 1) * (2 * t * v i) ^ 4 / 24)) := by
    have k : ∀ i, max 0 (3 * ((1 + a i) / 4) - 1) = max 0 (3 * a i - 1) / 4 := fun i => by
      rw [show 3 * ((1 + a i) / 4) - 1 = (3 * a i - 1) / 4 by ring]
      rcases le_total (3 * a i - 1) 0 with h | h
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
      · rw [max_eq_right h, max_eq_right (by linarith)]
    simp only [k]
    rw [LL, qq, mul_sum, sum_mul, sum_div, sum_div, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have h : exp (-(t ^ 2 * LL v a / 2) + -(qq v a * t ^ 4 / 24)) ≤ ER a fun I x => cos (t * zq (1 / 4) v I x) := by
    rw [ER_cos, e, exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => cos_one (by linarith [(ha i).1]) (by linarith [(ha i).2]) _
  refine le_trans ?_ h
  rw [exp_add]; exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(qq v a * t ^ 4 / 24))]) (exp_pos _).le

/-- The variance. -/
theorem ER_sq (v a : Fin n → ℝ) : (ER a fun I x => zq (1 / 4) v I x ^ 2) = LL v a := by
  have h1 : ∀ I : Finset (Fin n), (Ex fun x => rho a I * zq (1 / 4) v I x ^ 2) = ∑ j, 4 * v j ^ 2 * (rho a I * if j ∈ I then 1 else 0) := fun I => by
    simp only [zq_half]; rw [Ex_mul_left, Ex_sq, dot, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have h2 : ∀ j, (EI (1 / 4) fun I => rho a I * if j ∈ I then 1 else 0) = (1 + a j) / 4 := fun j => by
    have h := EI_prod (1 / 4) (fun i => 1 + a i) fun i => if i = j then 0 else 1 - a i / 3
    rw [← mul_prod_erase univ _ (mem_univ j), prod_eq_one, mul_one] at h
    · rw [EI_congr fun I => show (rho a I * if j ∈ I then 1 else 0) = ∏ i, if i ∈ I then 1 + a i else if i = j then 0 else 1 - a i / 3 from ?_, h]
      · simp; ring
      · by_cases hj : j ∈ I
        · rw [ite_eq_left hj, mul_one, rho]; refine prod_congr rfl fun i _ => ?_
          by_cases hi : i ∈ I
          · simp [hi]
          · have : i ≠ j := fun e => hi (e ▸ hj)
            simp [hi, this]
        · rw [ite_eq_right hj, mul_zero]; exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm
    · intro i hi; rw [ite_eq_right (mem_erase.1 hi).1]; ring
  rw [ER, EQ, EI_congr h1, EI_sum, LL]
  exact sum_congr rfl fun j _ => by rw [EI_mul_left, h2]; ring

theorem LL_ge (hv : ∑ i, v i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2) : 1 ≤ LL v a := by
  rw [← hv]; exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i), (ha i).1]

/-! ## The moments, for `X = V / √L` -/

theorem gauss2 : IntegrableOn (fun t : ℝ => t ^ 2 * exp (-t ^ 2 / 2)) (Set.Ioi 0) := pow_gauss_integrable 2

theorem ER_integral {f : Finset (Fin n) → Cube n → ℝ → ℝ} (h : ∀ I x, IntegrableOn (f I x) (Set.Ioi 0)) :
    IntegrableOn (fun t => ER a fun I x => f I x t) (Set.Ioi 0) ∧ (ER a fun I x => ∫ t in Set.Ioi (0 : ℝ), f I x t) = ∫ t in Set.Ioi (0 : ℝ), ER a fun I x => f I x t := by
  have h2 := EQ_integral (p := 1 / 4) (f := fun I x t => rho a I * f I x t) fun I x => (h I x).const_mul _
  refine ⟨h2.1, ?_⟩
  unfold ER; rw [← h2.2]; exact EQ_congr fun I x => (integral_const_mul _ _).symm

/-- The hypothesis of both: a characteristic function above a Gaussian with a loss. -/
theorem abs_le_of {X : Finset (Fin n) → Cube n → ℝ} {q : ℝ}
    (h : ∀ t : ℝ, exp (-t ^ 2 / 2) * (1 - q * t ^ 4) ≤ ER a fun I x => cos (t * X I x)) : (ER a fun I x => |X I x|) ≤ k0 * (1 + q) := by
  have hi := ER_integral (a := a) (f := fun I x t => (1 - cos (t * X I x)) / t ^ 2) fun I x => one_sub_cos_integrable _
  have e : ∀ t : ℝ, (ER a fun I x => (1 - cos (t * X I x)) / t ^ 2) = (1 - ER a fun I x => cos (t * X I x)) / t ^ 2 := fun t => by
    have k : ∀ I x, (1 - cos (t * X I x)) / t ^ 2 = 1 / t ^ 2 * 1 + -(1 / t ^ 2) * cos (t * X I x) := fun I x => by ring
    rw [ER_congr k, ER_add, ER_mul, ER_mul, ER_one]; ring
  have e1 : (ER a fun I x => |X I x|) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), ER a fun I x => (1 - cos (t * X I x)) / t ^ 2 := by
    rw [← hi.2, ← ER_mul]; exact ER_congr fun I x => abs_eq_int _
  have j := one_sub_gauss_integrable.add (gauss2.const_mul q)
  have m := setIntegral_mono_on hi.1 j measurableSet_Ioi fun t ht => by
    have t0 : 0 < t := ht
    simp only [Pi.add_apply]
    rw [e, div_add' _ _ _ (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := h t
    linarith [show q * (t ^ 2 * exp (-t ^ 2 / 2)) * t ^ 2 = exp (-t ^ 2 / 2) * (q * t ^ 4) by ring]
  have s : ∫ t in Set.Ioi (0 : ℝ), ((1 - exp (-t ^ 2 / 2)) / t ^ 2 + q * (t ^ 2 * exp (-t ^ 2 / 2))) = π / 2 * k0 * (1 + q) := by
    rw [integral_add one_sub_gauss_integrable (gauss2.const_mul q), integral_const_mul, sq_gauss_int]
    have k1 := k0_eq_int; have k2 := Every.Erasure.Wide.K_root
    generalize (∫ t in Set.Ioi (0 : ℝ), (1 - exp (-t ^ 2 / 2)) / t ^ 2) = Y at *
    have pp := pi_pos
    rw [show √(π / 2) = π / 2 * k0 by rw [← k2]; field_simp, show Y = π / 2 * k0 by rw [k1]; field_simp]; ring
  simp only [Pi.add_apply] at m
  rw [s] at m
  rw [e1]
  calc _ ≤ 2 / π * (π / 2 * k0 * (1 + q)) := mul_le_mul_of_nonneg_left m (by positivity)
    _ = _ := by field_simp

theorem gauss0 : IntegrableOn (fun t : ℝ => exp (-t ^ 2 / 2)) (Set.Ioi 0) := by simpa using pow_gauss_integrable 0
theorem gauss0_int : ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2 / 2) = √(π / 2) := gauss_int_Ioi

theorem cube_ge_of {X : Finset (Fin n) → Cube n → ℝ} {q : ℝ} (h2 : (ER a fun I x => X I x ^ 2) = 1)
    (h : ∀ t : ℝ, exp (-t ^ 2 / 2) * (1 - q * t ^ 4) ≤ ER a fun I x => cos (t * X I x)) : k0 * (2 - 6 * q) ≤ ER a fun I x => |X I x| ^ 3 := by
  have hi := ER_integral (a := a) (f := fun I x t => (cos (t * X I x) - 1 + t ^ 2 * X I x ^ 2 / 2) / t ^ 4) fun I x => (cube_int _).1
  have e : ∀ t : ℝ, (ER a fun I x => (cos (t * X I x) - 1 + t ^ 2 * X I x ^ 2 / 2) / t ^ 4) = ((ER a fun I x => cos (t * X I x)) - 1 + t ^ 2 / 2) / t ^ 4 := fun t => by
    have k : ∀ I x, (cos (t * X I x) - 1 + t ^ 2 * X I x ^ 2 / 2) / t ^ 4 = 1 / t ^ 4 * cos (t * X I x) + (-(1 / t ^ 4) * 1 + t ^ 2 / 2 / t ^ 4 * X I x ^ 2) := fun I x => by ring
    rw [ER_congr k, ER_add, ER_add, ER_mul, ER_mul, ER_mul, ER_one, h2]; ring
  have e1 : (ER a fun I x => |X I x| ^ 3) = 12 / π * ∫ t in Set.Ioi (0 : ℝ), ER a fun I x => (cos (t * X I x) - 1 + t ^ 2 * X I x ^ 2 / 2) / t ^ 4 := by
    rw [← hi.2, ← ER_mul]; exact ER_congr fun I x => by rw [(cube_int _).2]; field_simp
  have j := gauss_cube.1.sub (gauss0.const_mul q)
  have m := setIntegral_mono_on j hi.1 measurableSet_Ioi fun t ht => by
    have t0 : 0 < t := ht
    simp only [Pi.sub_apply]
    rw [e, div_sub' (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := h t
    linarith [show t ^ 4 * (q * exp (-t ^ 2 / 2)) = exp (-t ^ 2 / 2) * (q * t ^ 4) by ring]
  have s : ∫ t in Set.Ioi (0 : ℝ), ((exp (-t ^ 2 / 2) - 1 + t ^ 2 / 2) / t ^ 4 - q * exp (-t ^ 2 / 2)) = π / 12 * (k0 * (2 - 6 * q)) := by
    rw [integral_sub gauss_cube.1 (gauss0.const_mul q), integral_const_mul, gauss_cube.2, gauss0_int]
    have k2 := Every.Erasure.Wide.K_root
    rw [show √(π / 2) = π / 2 * k0 by rw [← k2]; field_simp]; ring
  simp only [Pi.sub_apply] at m
  rw [s] at m
  rw [e1]
  calc _ = 12 / π * (π / 12 * (k0 * (2 - 6 * q))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)

/-! ## The visible sign against the test -/

theorem visible : Visible := fun n α v a c hv ha hc => by
  have L1 := LL_ge hv ha
  have L0 : 0 < LL v a := by linarith
  set r := √(LL v a) with hr
  have r0 : 0 < r := sqrt_pos.2 L0
  have r2 : r ^ 2 = LL v a := sq_sqrt L0.le
  set q := qq v a / (24 * LL v a ^ 2) with hq
  have hchar : ∀ t : ℝ, exp (-t ^ 2 / 2) * (1 - q * t ^ 4) ≤ ER a fun I x => cos (t * (zq (1 / 4) v I x / r)) := fun t => by
    have h := ER_cos_ge (v := v) ha (t / r)
    have e1 : (t / r) ^ 2 * LL v a / 2 = t ^ 2 / 2 := by rw [← r2]; field_simp
    have e2 : qq v a * (t / r) ^ 4 / 24 = q * t ^ 4 := by rw [hq, ← r2]; field_simp
    rw [e1, e2] at h
    rw [neg_div]; refine h.trans_eq (ER_congr fun I x => ?_)
    congr 1; ring
  have h1 := abs_le_of hchar
  have h2 : (ER a fun I x => (zq (1 / 4) v I x / r) ^ 2) = 1 := by
    rw [ER_congr fun I x => show (zq (1 / 4) v I x / r) ^ 2 = 1 / r ^ 2 * zq (1 / 4) v I x ^ 2 by ring, ER_mul, ER_sq, r2]; field_simp
  have h3 := cube_ge_of h2 hchar
  have k1 : (ER a fun I x => |zq (1 / 4) v I x|) ≤ r * (k0 * (1 + q)) := by
    rw [ER_congr fun I x => show |zq (1 / 4) v I x| = r * |zq (1 / 4) v I x / r| by rw [abs_div, abs_of_pos r0]; field_simp, ER_mul]
    exact mul_le_mul_of_nonneg_left h1 r0.le
  have k3 : r ^ 3 * (k0 * (2 - 6 * q)) ≤ ER a fun I x => |zq (1 / 4) v I x| ^ 3 := by
    rw [ER_congr fun I x => show |zq (1 / 4) v I x| ^ 3 = r ^ 3 * |zq (1 / 4) v I x / r| ^ 3 by rw [abs_div, abs_of_pos r0]; field_simp, ER_mul]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have e0 : r * (k0 * (1 + q)) - c * (r ^ 3 * (k0 * (2 - 6 * q))) = k0 * (r * (1 - 2 * c * LL v a) + qq v a * (1 + 6 * c * LL v a) / (24 * r ^ 3)) := by
    rw [hq, ← r2]; field_simp; ring
  have g1 : (EQ (1 / 4) fun I x => vis α I x * test c v a I x) ≤ ER a fun I x => |zq (1 / 4) v I x - c * zq (1 / 4) v I x ^ 3| :=
    EQ_mono (by norm_num) (by norm_num) fun I x => by
      have hr := rho_nonneg ha I
      rw [test, ← mul_assoc, mul_comm _ (rho a I)]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hr
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (vis_le α I x)
  have pt : ∀ u : ℝ, |u - c * u ^ 3| = |u| + (-c * |u| ^ 3 + 2 * max 0 (c * |u| ^ 3 - |u|)) := fun u => by
    have e : |u - c * u ^ 3| = |(|u| - c * |u| ^ 3)| := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, ← abs_neg]; congr 1; ring
    rw [e]; rcases le_total (c * |u| ^ 3 - |u|) 0 with h | h
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  rw [ER_congr fun I x => pt _, ER_add, ER_add, ER_mul] at g1
  have t1 : (ER a fun I x => 2 * max 0 (c * |zq (1 / 4) v I x| ^ 3 - |zq (1 / 4) v I x|)) ≤ tl c v a := by
    rcases hc.eq_or_lt with h0 | h0
    · rw [tl, ite_eq_left h0.symm, ← h0]
      refine (ER_congr fun I x => ?_).trans_le ((ER_mul 0 fun _ _ => 1).trans (zero_mul _)).le
      rw [max_eq_left (by linarith [abs_nonneg (zq (1 / 4) v I x)])]; ring
    · have s0 := sqrt_pos.2 h0
      have s2 : √c ^ 2 = c := sq_sqrt hc
      refine (ER_mono ha fun I x => change h0 (zq (1 / 4) v I x)).trans ?_
      rw [ER_mul, tl, ite_eq_right h0.ne']
      have h := ER_cosh_le (v := v) ha (1 / √c)
      rw [ER_congr fun I x => show cosh (zq (1 / 4) v I x / √c) = cosh (1 / √c * zq (1 / 4) v I x) by congr 1; ring]
      have e : exp (-(1 / (2 * c)) + (LL v a - 1) / (2 * c) + B4 v / (24 * c ^ 2)) = exp (-(1 / c)) * exp ((1 / √c) ^ 2 * LL v a / 2 + (1 / √c) ^ 4 * B4 v / 24) := by
        rw [← exp_add]; congr 1
        rw [show (1 / √c) ^ 4 = ((1 / √c) ^ 2) ^ 2 by ring, div_pow, s2]; field_simp; ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  have k4 := mul_le_mul_of_nonneg_left k3 hc
  rw [gg, ← hr, ← e0]; linarith
end
end Every.Tilt
