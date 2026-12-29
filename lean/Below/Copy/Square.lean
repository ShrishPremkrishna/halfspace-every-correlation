import Below.Copy.Defs
import Wide.StarMult

/-! # The square on a noisy copy

`X'` is a copy of `X` correlated at `s = √l`. A polynomial `P (X)` is the conditional mean of `P' (X')`, whose coefficients carry the factors `s ^ (-|S|)`; given `X'` the
characteristic function of `U = lin v X` has absolute value at most `exp (-(1 - l) μ / 2)`. So the quadratic remainder of the majorant costs `J E P' ^ 2`. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure OP Wide MeasureTheory
noncomputable section
variable {n : ℕ} {m : ℝ → ℝ} {T l : ℝ}

theorem mus_nn (v : Fin n → ℝ) (t : ℝ) : 0 ≤ mus v t := sum_nonneg fun _ _ => sq_nonneg _
theorem mus_cont (v : Fin n → ℝ) : Continuous (mus v) := by unfold mus; fun_prop

/-! ## The conditional characteristic function -/

theorem char_sq (s : ℝ) (v : Fin n → ℝ) (t : ℝ) (x : Cube n) :
    Noise.T s (fun y => cos (t * lin v y)) x ^ 2 + Noise.T s (fun y => sin (t * lin v y)) x ^ 2 = ∏ i, (1 - (1 - s ^ 2) * sin (t * v i) ^ 2) := by
  have h := sum_prod (R := ℂ) (n := n) fun i b => ((1 + s * sg (x i) * sg b : ℝ) : ℂ) * Complex.exp (((t * v i * sg b : ℝ) : ℂ) * Complex.I)
  have e1 : ∀ y : Cube n, ∏ i, ((1 + s * sg (x i) * sg (y i) : ℝ) : ℂ) * Complex.exp (((t * v i * sg (y i) : ℝ) : ℂ) * Complex.I) =
      ((kernel s x y * cos (t * lin v y) : ℝ) : ℂ) + ((kernel s x y * sin (t * lin v y) : ℝ) : ℂ) * Complex.I := fun y => by
    rw [prod_mul_distrib, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_prod]
    have : ∑ i, t * v i * sg (y i) = t * lin v y := by rw [lin, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, kernel]; push_cast; ring
  have e2 : ∀ i, (((1 + s * sg (x i) * sg true : ℝ) : ℂ) * Complex.exp (((t * v i * sg true : ℝ) : ℂ) * Complex.I) +
      ((1 + s * sg (x i) * sg false : ℝ) : ℂ) * Complex.exp (((t * v i * sg false : ℝ) : ℂ) * Complex.I)) / 2 =
      ((cos (t * v i) : ℝ) : ℂ) + ((s * sg (x i) * sin (t * v i) : ℝ) : ℂ) * Complex.I := fun i => by
    have a1 : t * v i * sg true = t * v i := by simp [sg]
    have a2 : t * v i * sg false = -(t * v i) := by simp [sg]
    rw [a1, a2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    simp only [sg, ite_true, Bool.false_eq_true, ite_false]; push_cast; ring
  simp only [e1, e2] at h
  have e3 : (∑ y : Cube n, (((kernel s x y * cos (t * lin v y) : ℝ) : ℂ) + ((kernel s x y * sin (t * lin v y) : ℝ) : ℂ) * Complex.I)) / 2 ^ n =
      ((Noise.T s (fun y => cos (t * lin v y)) x : ℝ) : ℂ) + ((Noise.T s (fun y => sin (t * lin v y)) x : ℝ) : ℂ) * Complex.I := by
    rw [sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, Noise.T, Noise.T, Ex, Ex]; push_cast; ring
  rw [e3] at h
  have h2 := congrArg Complex.normSq h
  rw [map_prod, Complex.normSq_add_mul_I] at h2
  rw [h2]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.normSq_add_mul_I, mul_pow, mul_pow, sg_sq]
  have := sin_sq_add_cos_sq (t * v i)
  linear_combination this

theorem char_le {s : ℝ} (hs : |s| ≤ 1) (v : Fin n → ℝ) (t : ℝ) (x : Cube n) :
    √(Noise.T s (fun y => cos (t * lin v y)) x ^ 2 + Noise.T s (fun y => sin (t * lin v y)) x ^ 2) ≤ exp (-((1 - s ^ 2) * mus v t / 2)) := by
  rw [char_sq, sqrt_le_left (exp_pos _).le, ← exp_natCast_mul]
  have h0 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  have e : ((2 : ℕ) : ℝ) * -((1 - s ^ 2) * mus v t / 2) = ∑ i, -((1 - s ^ 2) * sin (t * v i) ^ 2) := by
    rw [mus, sum_neg_distrib, ← mul_sum]; push_cast; ring
  rw [e, exp_sum]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => by linarith [add_one_le_exp (-((1 - s ^ 2) * sin (t * v i) ^ 2))]
  have := sin_sq_le_one (t * v i)
  have h1 : (1 - s ^ 2) * sin (t * v i) ^ 2 ≤ 1 * 1 := mul_le_mul (by linarith [sq_nonneg s]) this (sq_nonneg _) zero_le_one
  linarith

/-- Second order expansion of a rotated vector. -/
theorem rot_ge (a b θ : ℝ) {R : ℝ} (h : √(a ^ 2 + b ^ 2) ≤ R) : a - θ * b - θ ^ 2 / 2 * R ≤ a * cos θ - b * sin θ := by
  set z : ℂ := ⟨a, b⟩ with hz
  have n1 : ‖z‖ = √(a ^ 2 + b ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  have ha : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
  have hb : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
  have h1 := (abs_le.1 (abs_rem_le z.arg θ)).1
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
  have h3 : θ ^ 2 / 2 * ‖z‖ ≤ θ ^ 2 / 2 * R := by gcongr; rw [n1]; exact h
  have e : ‖z‖ * rem z.arg θ = a * cos θ - b * sin θ - a + θ * b := by
    rw [rem, cos_add]; linear_combination (cos θ - 1) * ha - (sin θ - θ) * hb
  rw [e] at h2; linarith

/-! ## The comparison at one frequency -/

theorem Ex_cos_lin (v : Fin n → ℝ) (t : ℝ) : (Ex fun x => cos (t * lin v x)) = ∏ i, cos (t * v i) := by
  have h2 := Ex_cos (fun i => t * v i) 0
  rw [cos_zero, one_mul] at h2
  rw [← h2]; exact Ex_congr fun x => by rw [add_zero, lin, lin, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring

/-- `P'`. -/
def lift (s : ℝ) (c : Finset (Fin n) → ℝ) : Cube n → ℝ := synth fun S => (s ^ S.card)⁻¹ * c S

theorem T_lift {s : ℝ} (hs : s ≠ 0) (c : Finset (Fin n) → ℝ) : Noise.T s (lift s c) = synth c := by
  funext x; rw [T_expand, synth]
  refine sum_congr rfl fun S _ => ?_
  rw [lift, coeff_synth]; field_simp

theorem lift_sq (s : ℝ) (c : Finset (Fin n) → ℝ) : (Ex fun x => lift s c x ^ 2) = ∑ S, ((s ^ 2) ^ S.card)⁻¹ * c S ^ 2 := by
  rw [Ex_sq_eq]; refine sum_congr rfl fun S _ => ?_
  rw [lift, coeff_synth, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm S.card 2]

/-- The mean over the correlated pair. -/
theorem pair_ge {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1) (v : Fin n → ℝ) (c : Finset (Fin n) → ℝ) (t : ℝ) :
    (∏ i, cos (t * v i)) - t * (∑ S, c S * coeff (fun x => sin (t * lin v x)) S) - t ^ 2 / 2 * exp (-((1 - s ^ 2) * mus v t / 2)) * (∑ S, ((s ^ 2) ^ S.card)⁻¹ * c S ^ 2) ≤
      Ex fun y => Ex fun x => kernel s y x * cos (t * (lin v x + lift s c y)) := by
  set P := lift s c with hP
  set g := exp (-((1 - s ^ 2) * mus v t / 2)) with hg
  have h1 : ∀ y, Noise.T s (fun x => cos (t * lin v x)) y - t * P y * Noise.T s (fun x => sin (t * lin v x)) y - (t * P y) ^ 2 / 2 * g ≤ Ex fun x => kernel s y x * cos (t * (lin v x + P y)) := fun y => by
    refine (rot_ge _ _ (t * P y) (char_le hs v t y)).trans (le_of_eq ?_)
    rw [Noise.T, Noise.T, ← Ex_mul_right, ← Ex_mul_right, ← Ex_sub]
    exact Ex_congr fun x => by rw [mul_add, cos_add]; ring
  refine le_trans (le_of_eq ?_) (Ex_mono h1)
  rw [Ex_sub, Ex_sub]
  have e1 : (Ex fun y => Noise.T s (fun x => cos (t * lin v x)) y) = ∏ i, cos (t * v i) := by
    have h := T_adj s (fun _ => 1) (fun x => cos (t * lin v x))
    simp only [one_mul, T_const] at h
    rw [h]
    exact Ex_cos_lin v t
  have e2 : (Ex fun y => t * P y * Noise.T s (fun x => sin (t * lin v x)) y) = t * ∑ S, c S * coeff (fun x => sin (t * lin v x)) S := by
    rw [Ex_congr fun y => mul_assoc _ _ _, Ex_mul_left, T_adj, hP, T_lift hs0, parseval]
    congr 1; exact sum_congr rfl fun S _ => by rw [coeff_synth]
  have e3 : (Ex fun y => (t * P y) ^ 2 / 2 * g) = t ^ 2 / 2 * g * ∑ S, ((s ^ 2) ^ S.card)⁻¹ * c S ^ 2 := by
    rw [← lift_sq, ← hP, ← Ex_mul_left]; exact Ex_congr fun y => by ring
  rw [e1, e2, e3]

/-! ## The integral, and the optimum in every coefficient at once -/

theorem gJ_cont (l : ℝ) (v : Fin n → ℝ) : Continuous fun t => exp (-((1 - l) * mus v t / 2)) := by have := mus_cont v; fun_prop

theorem Jl_int (hm : Mult m) (hT : 0 < T) (l : ℝ) (v : Fin n → ℝ) : IntegrableOn (fun t => m (t / T) * exp (-((1 - l) * mus v t / 2))) (Set.Ioi 0) :=
  hm.scale_integrable hT (gJ_cont l v)

theorem Jl_nn (hm : Mult m) (T l : ℝ) (v : Fin n → ℝ) : 0 ≤ Jl m T l v :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (hm.nn _) (exp_pos _).le)

theorem sin_int (hm : Mult m) (hT : 0 < T) (y : ℝ) : IntegrableOn (fun t => m (t / T) * (sin (t * y) / t)) (Set.Ioi 0) := by
  have hc := hm.meas
  refine (hm.scale_integrable hT (continuous_const (y := |y|))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht : (0 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm.nn _), abs_div, abs_of_pos ht]
  refine mul_le_mul_of_nonneg_left ?_ (hm.nn _)
  rw [div_le_iff₀ ht]
  exact abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos ht, mul_comm])

theorem VM_int (hm : Mult m) (hT : 0 < T) (v : Fin n → ℝ) (S : Finset (Fin n)) :
    IntegrableOn (fun t => m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t)) (Set.Ioi 0) := by
  have h := (Ex_integral (f := fun x t => walsh S x * (m (t / T) * (sin (t * lin v x) / t))) fun x => (sin_int hm hT (lin v x)).const_mul (walsh S x)).1
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [coeff]
  rw [← Ex_div, ← Ex_mul_left]; exact Ex_congr fun x => by ring

theorem EM_int (hm : Mult m) (hT : 0 < T) (v : Fin n → ℝ) : IntegrableOn (fun t => (1 - m (t / T) * ∏ i, cos (t * v i)) / t ^ 2) (Set.Ioi 0) := by
  have h := (Ex_integral fun x => hm.major_integrable hT (lin v x)).1
  have e : (fun t => (1 - m (t / T) * ∏ i, cos (t * v i)) / t ^ 2) = fun t => Ex fun x => (1 - m (t / T) * cos (t * lin v x)) / t ^ 2 := by
    funext t; rw [Ex_div, Ex_sub, Ex_const, Ex_mul_left, Ex_cos_lin]
  rw [e]; exact h

/-- The test with a polynomial `P = ∑ c_S x_S`, before the optimum. -/
theorem copy_test (hm : Mult m) (hT : 0 < T) (hl : 0 < l) (hl1 : l ≤ 1) (v : Fin n → ℝ) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) (c : Finset (Fin n) → ℝ) :
    (Ex fun x => f x * lin v x) + ∑ S, c S * coeff f S ≤ EM m T v + (∑ S, c S * VM m T v S) + Jl m T l v * ∑ S, (l ^ S.card)⁻¹ * c S ^ 2 := by
  set s := √l with hs
  have s0 : 0 < s := sqrt_pos.2 hl
  have s2 : s ^ 2 = l := sq_sqrt hl.le
  have s1 : |s| ≤ 1 := by rw [abs_of_pos s0, hs]; exact sqrt_le_one.2 hl1
  set P := lift s c with hP
  set N := ∑ S, (l ^ S.card)⁻¹ * c S ^ 2 with hN
  -- the left side is a mean over the pair
  have a1 : (Ex fun x => f x * lin v x) + ∑ S, c S * coeff f S = Ex fun y => Ex fun x => kernel s y x * (f x * (lin v x + P y)) := by
    have h1 : ∑ S, c S * coeff f S = Ex fun y => Noise.T s f y * P y := by
      rw [← T_adj, hP, T_lift s0.ne', parseval]; exact sum_congr rfl fun S _ => by rw [coeff_synth, mul_comm]
    have h2 : (Ex fun x => f x * lin v x) = Ex fun y => Noise.T s (fun x => f x * lin v x) y := by
      have h := T_adj s (fun _ => 1) (fun x => f x * lin v x)
      simp only [one_mul, T_const] at h; exact h.symm
    rw [h1, h2, ← Ex_add]; refine Ex_congr fun y => ?_
    rw [Noise.T, Noise.T, ← Ex_mul_right, ← Ex_add]; exact Ex_congr fun x => by ring
  have a2 : (Ex fun y => Ex fun x => kernel s y x * (f x * (lin v x + P y))) ≤
      Ex fun y => Ex fun x => kernel s y x * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - m (t / T) * cos (t * (lin v x + P y))) / t ^ 2) :=
    Ex_mono fun y => Ex_mono fun x => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans (hm.major hT _))) (kernel_nonneg s1 y x)
  rw [a1]; refine a2.trans ?_
  have i1 := fun y : Cube n => Ex_integral (f := fun x t => kernel s y x * ((1 - m (t / T) * cos (t * (lin v x + P y))) / t ^ 2)) fun x => (hm.major_integrable hT (lin v x + P y)).const_mul (kernel s y x)
  have i2 := Ex_integral fun y => (i1 y).1
  have a3 : (Ex fun y => Ex fun x => kernel s y x * (2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - m (t / T) * cos (t * (lin v x + P y))) / t ^ 2)) =
      2 / π * ∫ t in Set.Ioi (0 : ℝ), Ex fun y => Ex fun x => kernel s y x * ((1 - m (t / T) * cos (t * (lin v x + P y))) / t ^ 2) := by
    rw [← i2.2, ← Ex_mul_left]; refine Ex_congr fun y => ?_
    rw [← (i1 y).2, ← Ex_mul_left]; refine Ex_congr fun x => ?_
    rw [integral_const_mul]; ring
  rw [a3]
  have i3 := EM_int hm hT v
  have i4 : IntegrableOn (fun t => ∑ S, c S * (m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t))) (Set.Ioi 0) := integrable_finsetSum _ fun S _ => (VM_int hm hT v S).const_mul _
  have i5 := (Jl_int hm hT l v).const_mul (N / 2)
  have key := setIntegral_mono_on (μ := volume) i2.1 ((i3.add i4).add i5) measurableSet_Ioi fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have h1 := pair_ge s0.ne' s1 v c t
    rw [s2, ← hN, ← hP] at h1
    set C := Ex fun y => Ex fun x => kernel s y x * cos (t * (lin v x + P y)) with hC
    have h3 : (Ex fun y => Ex fun x => kernel s y x * ((1 - m (t / T) * cos (t * (lin v x + P y))) / t ^ 2)) = (1 - m (t / T) * C) / t ^ 2 := by
      have : ∀ y, (Ex fun x => kernel s y x * ((1 - m (t / T) * cos (t * (lin v x + P y))) / t ^ 2)) = 1 / t ^ 2 - m (t / T) / t ^ 2 * Ex fun x => kernel s y x * cos (t * (lin v x + P y)) := fun y => by
        rw [← Ex_mul_left]; nth_rw 1 [show 1 / t ^ 2 = Ex (fun x => kernel s y x * (1 / t ^ 2)) by rw [Ex_mul_right, show (Ex fun x => kernel s y x) = 1 from kernel_mean s y, one_mul]]
        rw [← Ex_sub]; exact Ex_congr fun x => by ring
      rw [Ex_congr this, Ex_sub, Ex_const, Ex_mul_left, ← hC]; ring
    rw [h3]
    simp only [Pi.add_apply]
    have h6 := mul_le_mul_of_nonneg_left h1 (hm.nn (t / T))
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (sub_le_sub_left h6 1) (le_of_eq ?_)
    have e : ∑ S, c S * (m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t)) = m (t / T) / t * ∑ S, c S * coeff (fun x => sin (t * lin v x)) S := by
      rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
    rw [e]; field_simp; ring
  have e6 := integral_add (i3.add i4) i5
  have e7 := integral_add i3 i4
  simp only [Pi.add_apply] at key e6 e7
  rw [e6, e7, integral_const_mul, integral_finsetSum _ fun S _ => (VM_int hm hT v S).const_mul _] at key
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / π)
  refine h8.trans (le_of_eq ?_)
  have e8 : ∑ S, c S * VM m T v S = 2 / π * ∑ S, ∫ t in Set.Ioi (0 : ℝ), c S * (m (t / T) * (coeff (fun x => sin (t * lin v x)) S / t)) := by
    rw [mul_sum]; exact sum_congr rfl fun S _ => by rw [integral_const_mul, VM]; ring
  rw [e8, EM, Jl]; ring

/-- One square in all degrees. -/
theorem copy_square (hm : Mult m) (hT : 0 < T) (hl : 0 < l) (hl1 : l ≤ 1) (v : Fin n → ℝ) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ∑ S, l ^ S.card * (coeff f S - VM m T v S) ^ 2 ≤ 4 * Jl m T l v * (EM m T v - Ex fun x => f x * lin v x) := by
  set A := ∑ S, l ^ S.card * (coeff f S - VM m T v S) ^ 2 with hA
  have J0 := Jl_nn hm T l v
  have key : ∀ θ : ℝ, θ * A - θ ^ 2 * (Jl m T l v * A) ≤ EM m T v - Ex fun x => f x * lin v x := fun θ => by
    have h := copy_test hm hT hl hl1 v hf fun S => θ * (l ^ S.card * (coeff f S - VM m T v S))
    have e1 : ∑ S, (l ^ S.card)⁻¹ * (θ * (l ^ S.card * (coeff f S - VM m T v S))) ^ 2 = θ ^ 2 * A := by
      rw [hA, mul_sum]; refine sum_congr rfl fun S _ => ?_
      have : l ^ S.card ≠ 0 := (pow_pos hl _).ne'
      field_simp
    have e2 : ∑ S, θ * (l ^ S.card * (coeff f S - VM m T v S)) * coeff f S - ∑ S, θ * (l ^ S.card * (coeff f S - VM m T v S)) * VM m T v S = θ * A := by
      rw [hA, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by ring
    rw [e1] at h; linarith
  rcases J0.eq_or_lt with h0 | h0
  · have A0 : 0 ≤ A := sum_nonneg fun S _ => mul_nonneg (pow_pos hl _).le (sq_nonneg _)
    rw [← h0, mul_zero, zero_mul]
    by_contra hc; push Not at hc
    have := key ((EM m T v - (Ex fun x => f x * lin v x) + 1) / A)
    rw [← h0, zero_mul, mul_zero, div_mul_cancel₀ _ hc.ne'] at this; linarith
  · have := key (1 / (2 * Jl m T l v))
    have e : 1 / (2 * Jl m T l v) * A - (1 / (2 * Jl m T l v)) ^ 2 * (Jl m T l v * A) = A / (4 * Jl m T l v) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at this; linarith

end
end Every.Band.Copy
