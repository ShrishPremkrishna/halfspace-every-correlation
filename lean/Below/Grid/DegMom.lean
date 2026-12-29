import Below.Grid.Meet
import Below.Small.ScalA
import Band.Dual.Cert.SoundA

/-! # One degree: the truncated moments of the Gaussian and the integrals `J_i'` are enclosed by `K.moms`, `K.Jv` -/
namespace Every.Band.Grid
open Real Finset Every.Band.Dual.Cert MeasureTheory
open scoped Nat
noncomputable section

/-! ## The exponential from both sides -/

def sT (y : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => 1 - y * sT y k j / ((k - j : ℕ) : ℝ)
theorem in_ser {y : ℝ} {Y : Iv} (h : In y Y) (k : ℕ) : ∀ j, In (sT y k j) (K.ser Y k j)
  | 0 => In.zero
  | j + 1 => by
    change In _ (Iv.sub (Iv.nat 1) (Iv.div (Iv.mul Y (K.ser Y k j)) (Iv.nat (Nat.sub k j))))
    rw [sT]; exact In.one.sub ((h.mul (in_ser h k j)).div (In.nat _))
theorem in_eB {x : ℝ} {X : Iv} (h : In x X) (hx : 0 ≤ x) : In (exp (-x)) (K.eB X) := by
  have hy : In (x / 64) (X.div (.nat 64)) := h.div (In.ofNat 64)
  have y0 : 0 ≤ x / 64 := by positivity
  have a := Erasure.Wide.exp_neg_alt 12 y0
  have b := Erasure.Wide.exp_neg_alt 13 y0
  have e1 : sT (x / 64) 12 12 = ∑ j ∈ range 12, (-(x / 64)) ^ j / (j ! : ℝ) := by simp only [sT, sum_range_succ, sum_range_zero]; norm_num [Nat.factorial]; ring
  have e2 : sT (x / 64) 13 13 = ∑ j ∈ range 13, (-(x / 64)) ^ j / (j ! : ℝ) := by simp only [sT, sum_range_succ, sum_range_zero]; norm_num [Nat.factorial]; ring
  rw [← e1] at a; rw [← e2] at b
  norm_num only [] at a b
  have s1 := in_ser hy 12 12
  have s2 := in_ser hy 13 13
  have key : In (exp (-(x / 64))) (⟨(K.ser (X.div (.nat 64)) 12 12).lo, (K.ser (X.div (.nat 64)) 13 13).hi, and (K.ser (X.div (.nat 64)) 12 12).ok (K.ser (X.div (.nat 64)) 13 13).ok⟩ : Iv) := fun k => by
    obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
    exact ⟨(s1 k1).1.trans (mul_le_mul_of_nonneg_right (by linarith) N0.le), (mul_le_mul_of_nonneg_right (by linarith) N0.le).trans (s2 k2).2⟩
  have := key.pow 64
  rwa [← exp_natCast_mul, show ((64 : ℕ) : ℝ) * -(x / 64) = -x by push_cast; ring] at this

/-! ## The moments -/

/-- `m_(2i+1) = κ ∫_0^R x^(2i) e^(-x²/2) dx / (2i-1)!!`. -/
def mm (R : ℝ) (i : ℕ) : ℝ := k0 / dbl i * ∫ x in (0 : ℝ)..R, x ^ (2 * i) * exp (-(x ^ 2 / 2))

theorem mm_step (R : ℝ) (i : ℕ) : mm R i = mm R (i + 1) + k0 * exp (-(R ^ 2 / 2)) * R ^ (2 * i + 1) / dbl (i + 1) := by
  have ii : ∀ j, IntervalIntegrable (fun x : ℝ => x ^ (2 * j) * exp (-(x ^ 2 / 2))) volume 0 R := fun j => Continuous.intervalIntegrable (by fun_prop) _ _
  have h : ∫ x in (0 : ℝ)..R, ((2 * i + 1) * (x ^ (2 * i) * exp (-(x ^ 2 / 2))) - x ^ (2 * (i + 1)) * exp (-(x ^ 2 / 2))) = R ^ (2 * i + 1) * exp (-(R ^ 2 / 2)) - 0 ^ (2 * i + 1) * exp (-((0 : ℝ) ^ 2 / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x ^ (2 * i + 1) * exp (-(x ^ 2 / 2))) (fun x _ => ?_) (((ii i).const_mul _).sub (ii (i + 1)))
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by norm_num)
    refine ((hasDerivAt_pow (2 * i + 1) x).mul h1.exp).congr_deriv ?_
    rw [Nat.add_sub_cancel, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ x (2 * i + 1)]; push_cast; ring
  rw [intervalIntegral.integral_sub ((ii i).const_mul _) (ii (i + 1)), intervalIntegral.integral_const_mul, zero_pow (by omega), zero_mul, sub_zero] at h
  have d := Small.dbl_pos i
  have e : dbl (i + 1) = (2 * i + 1) * dbl i := rfl
  rw [mm, mm, e]
  have : (0 : ℝ) < 2 * i + 1 := by positivity
  field_simp; linear_combination k0 * h

theorem mm_nonneg {R : ℝ} (hR : 0 ≤ R) (i : ℕ) : 0 ≤ mm R i :=
  mul_nonneg (div_nonneg (by unfold k0; positivity) (Small.dbl_pos i).le) (intervalIntegral.integral_nonneg hR fun x hx => by have := hx.1; positivity)

theorem mm_top {R : ℝ} (hR : 0 < R) {p : ℕ} (h : R ^ 2 ≤ 2 * p) : mm R p ≤ k0 * exp (-(R ^ 2 / 2)) * R ^ (2 * p + 1) / dbl p := by
  have d := Small.dbl_pos p
  have k : 0 ≤ k0 := by unfold k0; positivity
  have b : ∫ x in (0 : ℝ)..R, x ^ (2 * p) * exp (-(x ^ 2 / 2)) ≤ ∫ _ in (0 : ℝ)..R, R ^ (2 * p) * exp (-(R ^ 2 / 2)) := by
    refine intervalIntegral.integral_mono_on hR.le (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have x0 := hx.1
    have R2 : 0 < R ^ 2 := by positivity
    have hxR : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ x0 hx.2 2
    have h1 : x ^ 2 / R ^ 2 ≤ exp (x ^ 2 / R ^ 2 - 1) := by have := add_one_le_exp (x ^ 2 / R ^ 2 - 1); linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 p
    rw [← exp_natCast_mul, div_pow, ← pow_mul, ← pow_mul, div_le_iff₀ (by positivity)] at h2
    have h3 : (p : ℝ) * (x ^ 2 / R ^ 2 - 1) ≤ x ^ 2 / 2 - R ^ 2 / 2 := by
      have e : x ^ 2 / R ^ 2 - 1 = (x ^ 2 - R ^ 2) / R ^ 2 := by field_simp
      rw [e, ← mul_div_assoc, div_le_iff₀ R2]; nlinarith
    calc x ^ (2 * p) * exp (-(x ^ 2 / 2)) ≤ exp (x ^ 2 / 2 - R ^ 2 / 2) * R ^ (2 * p) * exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 h3) (by positivity))) (exp_pos _).le
      _ = R ^ (2 * p) * (exp (x ^ 2 / 2 - R ^ 2 / 2) * exp (-(x ^ 2 / 2))) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at b
  rw [mm]
  refine (mul_le_mul_of_nonneg_left b (div_nonneg k d.le)).trans (le_of_eq ?_)
  ring

theorem dfac_eq : ∀ i, ((K.dfac i : ℕ) : ℝ) = dbl (i + 1)
  | 0 => by simp [K.dfac, dbl]
  | i + 1 => by
    change ((K.dfac i * (2 * (i + 1) + 1) : ℕ) : ℝ) = (2 * ((i + 1 : ℕ) : ℝ) + 1) * dbl (i + 1)
    rw [← dfac_eq i]; push_cast; ring

variable {R c : ℝ} {Rᵢ C : Iv}
theorem in_gt (hR : In R Rᵢ) (hc : In c C) (i : ℕ) : In (c * R ^ (2 * i + 1) / dbl (i + 1)) (K.gt Rᵢ C i) := by
  rw [← dfac_eq]; exact (hc.mul (hR.pow _)).div (In.nat _)

theorem in_hull {x y z : ℝ} {I J : Iv} (h : In x I) (g : In y J) (h1 : x ≤ z ∨ y ≤ z) (h2 : z ≤ x ∨ z ≤ y) : In z (K.hull I J) := fun k => by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  have a := h k1; have b := g k2
  have n := N0
  change ((imin I.lo J.lo : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((imax I.hi J.hi : ℤ) : ℝ)
  rw [imin_eq, imax_eq]; push_cast
  constructor
  · rcases h1 with q | q
    · exact (min_le_left _ _).trans (a.1.trans (mul_le_mul_of_nonneg_right q n.le))
    · exact (min_le_right _ _).trans (b.1.trans (mul_le_mul_of_nonneg_right q n.le))
  · rcases h2 with q | q
    · exact ((mul_le_mul_of_nonneg_right q n.le).trans a.2).trans (le_max_left _ _)
    · exact ((mul_le_mul_of_nonneg_right q n.le).trans b.2).trans (le_max_right _ _)

def momL (R c : Iv) (i : ℕ) : List Iv := Nat.rec [K.hull (.nat 0) (Iv.div (Iv.mul c (Iv.pow R 121)) (.nat (K.dfac 59)))] (fun i r => Iv.add (r.headD (.nat 0)) (K.gt R c (Nat.sub 59 i)) :: r) i
theorem in_momL (R0 : 0 < R) (R2 : R ^ 2 ≤ 120) (hR : In R Rᵢ) (hc : In (k0 * exp (-(R ^ 2 / 2))) C) : ∀ i ≤ 60, ∀ t ≤ i, In (mm R (60 - i + t)) ((momL Rᵢ C i).getD t (.nat 0))
  | 0, _, t, ht => by
    obtain rfl : t = 0 := by omega
    refine in_hull In.zero ?_ (.inl (mm_nonneg R0.le _)) (.inr (mm_top R0 (p := 60) (by norm_num; exact R2)))
    have := dfac_eq 59
    rw [← this]; exact (hc.mul (hR.pow _)).div (In.nat _)
  | i + 1, hi, t, ht => by
    have ih := in_momL R0 R2 hR hc i (by omega)
    change In _ ((Iv.add ((momL Rᵢ C i).headD (.nat 0)) (K.gt Rᵢ C (59 - i)) :: momL Rᵢ C i).getD t (.nat 0))
    rcases t with _ | t
    · rw [List.getD_cons_zero]
      have h0 := ih 0 (by omega)
      have e : (momL Rᵢ C i).headD (.nat 0) = (momL Rᵢ C i).getD 0 (.nat 0) := by cases momL Rᵢ C i <;> rfl
      rw [e, show 60 - (i + 1) + 0 = 59 - i by omega, mm_step]
      rw [show 60 - i + 0 = 59 - i + 1 by omega] at h0
      exact h0.add (in_gt hR hc _)
    · rw [List.getD_cons_succ, show 60 - (i + 1) + (t + 1) = 60 - i + t by omega]; exact ih t (by omega)
theorem in_moms (R0 : 0 < R) (R2 : R ^ 2 ≤ 120) (hR : In R Rᵢ) (hc : In (k0 * exp (-(R ^ 2 / 2))) C) {t : ℕ} (ht : t ≤ 60) : In (mm R t) ((K.moms Rᵢ C).getD t (.nat 0)) := by
  have := in_momL R0 R2 hR hc 60 le_rfl t ht
  rwa [Nat.sub_self, zero_add] at this

/-! ## `J_i'` -/

theorem exp_low {t : ℝ} (h : 0 ≤ t) : ∑ j ∈ range 10, t ^ j / (j ! : ℝ) + t ^ 10 / (10 ! : ℝ) ≤ exp t := by
  rw [← sum_range_succ fun j => t ^ j / (j ! : ℝ)]; exact Real.sum_le_exp_of_nonneg h _
theorem exp_high {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 3.8) : exp t ≤ ∑ j ∈ range 10, t ^ j / (j ! : ℝ) + 1.6 * (t ^ 10 / (10 ! : ℝ)) := by
  have S := Real.summable_pow_div_factorial t
  have e : exp t = ∑' j, t ^ j / (j ! : ℝ) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [e, ← S.sum_add_tsum_nat_add 10]
  refine add_le_add le_rfl ?_
  have r : t / 11 < 1 := by linarith
  have G := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ t / 11) r).mul_left (t ^ 10 / (10 ! : ℝ))
  have b : ∀ j, t ^ (j + 10) / ((j + 10)! : ℝ) ≤ t ^ 10 / (10 ! : ℝ) * (t / 11) ^ j := fun j => by
    have f := Nat.factorial_mul_pow_le_factorial (m := 10) (n := j)
    have f' : (10 ! : ℝ) * 11 ^ j ≤ ((j + 10)! : ℝ) := by rw [add_comm j]; exact_mod_cast f
    rw [div_pow, div_mul_div_comm, ← pow_add, add_comm 10 j]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) f'
  refine (((summable_nat_add_iff 10).2 S).tsum_le_tsum b G.summable).trans ?_
  rw [G.tsum_eq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith

theorem rise_eq (l : ℕ) : ∀ j, ((K.rise l j : ℕ) : ℝ) * dbl l = dbl (l + j)
  | 0 => by simp [K.rise]
  | j + 1 => by
    change ((K.rise l j * (2 * (l + j) + 1) : ℕ) : ℝ) * dbl l = (2 * ((l + j : ℕ) : ℝ) + 1) * dbl (l + j)
    rw [← rise_eq l j]; push_cast; ring
theorem fac3_eq : ∀ j, ((K.fac3 j : ℕ) : ℝ) = 3 ^ j * (j ! : ℝ)
  | 0 => by simp [K.fac3]
  | j + 1 => by
    change ((K.fac3 j * (3 * (j + 1)) : ℕ) : ℝ) = _
    push_cast; rw [fac3_eq j, Nat.factorial_succ, pow_succ]; push_cast; ring

/-- The coefficients. -/
def cr (R : ℝ) (l i j : ℕ) : ℝ := mm R (l + (i + j)) * (K.rise l (i + j) : ℕ) / (K.fac3 j : ℕ)
theorem cr_nonneg (R0 : 0 ≤ R) (l i j : ℕ) : 0 ≤ cr R l i j := div_nonneg (mul_nonneg (mm_nonneg R0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem cr_int (l i j : ℕ) (a : ℝ) : cr R l i j * a ^ j = k0 / dbl l * ∫ x in (0 : ℝ)..R, x ^ (2 * l + 2 * i) * exp (-(x ^ 2 / 2)) * ((a * x ^ 2 / 3) ^ j / (j ! : ℝ)) := by
  have d := (Small.dbl_pos l).ne'
  have d' := (Small.dbl_pos (l + (i + j))).ne'
  have e : (fun x : ℝ => x ^ (2 * l + 2 * i) * exp (-(x ^ 2 / 2)) * ((a * x ^ 2 / 3) ^ j / (j ! : ℝ))) = fun x => a ^ j / (3 ^ j * (j ! : ℝ)) * (x ^ (2 * (l + (i + j))) * exp (-(x ^ 2 / 2))) := by
    funext x; rw [div_pow, mul_pow, ← pow_mul, show 2 * (l + (i + j)) = 2 * l + 2 * i + 2 * j by ring, pow_add _ _ (2 * j)]; field_simp
  rw [e, intervalIntegral.integral_const_mul, cr, mm, fac3_eq]
  have r := rise_eq l (i + j)
  have r' : ((K.rise l (i + j) : ℕ) : ℝ) = dbl (l + (i + j)) / dbl l := by rw [← r]; field_simp
  rw [r']; field_simp

theorem int_comb (R : ℝ) (N : ℕ) (c : ℝ) {W : ℝ → ℝ} {P : ℕ → ℝ → ℝ} (h : ∀ j, IntervalIntegrable (fun x => W x * P j x) volume 0 R) :
    ∫ x in (0 : ℝ)..R, W x * (∑ j ∈ range N, P j x + c * P N x) = ∑ j ∈ range N, (∫ x in (0 : ℝ)..R, W x * P j x) + c * ∫ x in (0 : ℝ)..R, W x * P N x := by
  have s : IntervalIntegrable (fun x => ∑ j ∈ range N, W x * P j x) volume 0 R := by
    induction N with
    | zero => simp
    | succ N ih => simp only [sum_range_succ]; exact ih.add (h N)
  have t := intervalIntegral.integral_add s ((h N).const_mul c)
  rw [intervalIntegral.integral_finsetSum fun j _ => h j, intervalIntegral.integral_const_mul] at t
  rw [← t]
  · refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [mul_add, mul_sum]; ring

theorem ser_int (R : ℝ) (l i N : ℕ) (a c : ℝ) : ∑ j ∈ range N, cr R l i j * a ^ j + c * (cr R l i N * a ^ N) =
    k0 / dbl l * ∫ x in (0 : ℝ)..R, x ^ (2 * l + 2 * i) * exp (-(x ^ 2 / 2)) * (∑ j ∈ range N, (a * x ^ 2 / 3) ^ j / (j ! : ℝ) + c * ((a * x ^ 2 / 3) ^ N / (N ! : ℝ))) := by
  rw [int_comb R N c (W := fun x => x ^ (2 * l + 2 * i) * exp (-(x ^ 2 / 2))) (P := fun j x => (a * x ^ 2 / 3) ^ j / (j ! : ℝ)) fun j => Continuous.intervalIntegrable (by fun_prop) _ _,
    mul_add, mul_sum, mul_left_comm (k0 / dbl l) c, ← cr_int]
  congr 1; exact sum_congr rfl fun j _ => cr_int _ _ _ _

/-- `J_i'` is the series up to the order ten, the last term with a factor in `[1, 1.6]`. -/
theorem Ji_ser (R0 : 0 < R) {a : ℝ} (a0 : 0 ≤ a) (ha : a * R ^ 2 / 3 ≤ 3.8) (l i : ℕ) :
    ∃ θ, 1 ≤ θ ∧ θ ≤ 1.6 ∧ Ji R (2 * l + 1) i a = ∑ j ∈ range 10, cr R l i j * a ^ j + θ * (cr R l i 10 * a ^ 10) := by
  have d := Small.dbl_pos l
  have k : 0 ≤ k0 / dbl l := div_nonneg (by unfold k0; positivity) d.le
  have eJ : Ji R (2 * l + 1) i a = k0 / dbl l * ∫ x in (0 : ℝ)..R, x ^ (2 * l + 2 * i) * exp (-(x ^ 2 / 2)) * exp (a * x ^ 2 / 3) := by
    rw [Ji, show 2 * l + 1 - 2 = 2 * l - 1 by omega, Small.dbl_nat, Nat.add_sub_cancel]
  have eS := fun N c => ser_int R l i N a c
  have pt : ∀ x ∈ Set.Icc 0 R, 0 ≤ a * x ^ 2 / 3 ∧ a * x ^ 2 / 3 ≤ 3.8 := fun x hx => ⟨by positivity, le_trans (by have := pow_le_pow_left₀ hx.1 hx.2 2; gcongr) ha⟩
  have w : ∀ x ∈ Set.Icc 0 R, 0 ≤ x ^ (2 * l + 2 * i) * exp (-(x ^ 2 / 2)) := fun x hx => by have := hx.1; positivity
  have lo : ∑ j ∈ range 10, cr R l i j * a ^ j + 1 * (cr R l i 10 * a ^ 10) ≤ Ji R (2 * l + 1) i a := by
    rw [eS, eJ]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on R0.le (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => mul_le_mul_of_nonneg_left ?_ (w x hx)) k
    rw [one_mul]; exact exp_low (pt x hx).1
  have hi : Ji R (2 * l + 1) i a ≤ ∑ j ∈ range 10, cr R l i j * a ^ j + 1.6 * (cr R l i 10 * a ^ 10) := by
    rw [eS, eJ]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on R0.le (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => mul_le_mul_of_nonneg_left (exp_high (pt x hx).1 (pt x hx).2) (w x hx)) k
  have p : 0 ≤ cr R l i 10 * a ^ 10 := mul_nonneg (cr_nonneg R0.le _ _ _) (by positivity)
  rcases p.eq_or_lt with q | q
  · exact ⟨1, le_rfl, by norm_num, le_antisymm (by rw [← q] at hi ⊢; linarith) lo⟩
  · refine ⟨(Ji R (2 * l + 1) i a - ∑ j ∈ range 10, cr R l i j * a ^ j) / (cr R l i 10 * a ^ 10), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ q]; linarith
    · rw [div_le_iff₀ q]; linarith
    · rw [div_mul_cancel₀ _ q.ne']; ring

theorem Ji_nonneg (R0 : 0 ≤ R) (k i : ℕ) (a : ℝ) : 0 ≤ Ji R k i a :=
  mul_nonneg (div_nonneg (by unfold k0; positivity) (Nat.cast_nonneg _)) (intervalIntegral.integral_nonneg R0 fun x hx => by have := hx.1; positivity)

theorem in_Ji (R0 : 0 < R) {a : ℝ} (a0 : 0 ≤ a) (ha : a * R ^ 2 / 3 ≤ 3.8) {A : Iv} (hA : In a A) {ms : List Iv} (hm : ∀ t ≤ 60, In (mm R t) (ms.getD t (.nat 0))) {l i : ℕ} (hli : l + i ≤ 50) :
    In (Ji R (2 * l + 1) i a) (K.Jv (K.cfs ms l i) A) := by
  obtain ⟨θ, t1, t2, e⟩ := Ji_ser R0 a0 ha l i
  have ht : In θ (K.hull (.nat 1) (.rat 16 10)) := in_hull In.one (In.rat (x := 1.6) (by norm_num)) (.inl t1) (.inr t2)
  have b : ∀ j ≤ 10, In (cr R l i j) (Iv.div (Iv.mul (ms.getD (l + (i + j)) (.nat 0)) (.nat (K.rise l (i + j)))) (.nat (K.fac3 j))) := fun j hj => ((hm _ (by omega)).mul (In.nat _)).div (In.nat _)
  have c1 : ∀ j ≤ 9, In (cr R l i j) (K.cf ms l i j) := fun j hj => by
    have f : Nat.beq j 10 = false := by
      cases h : Nat.beq j 10
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
    have := (b j (by omega)).mul In.one
    rw [mul_one] at this
    unfold K.cf; rw [f]; exact this
  have c2 : In (cr R l i 10 * θ) (K.cf ms l i 10) := (b 10 le_rfl).mul ht
  have e' : Ji R (2 * l + 1) i a = cr R l i 0 + a * (cr R l i 1 + a * (cr R l i 2 + a * (cr R l i 3 + a * (cr R l i 4 + a * (cr R l i 5 + a * (cr R l i 6 + a * (cr R l i 7 + a * (cr R l i 8 +
      a * (cr R l i 9 + a * (cr R l i 10 * θ + a * 0)))))))))) := by rw [e]; simp only [sum_range_succ, sum_range_zero]; ring
  rw [e']
  unfold K.Jv K.cfs; simp only [List.foldr_cons, List.foldr_nil]
  repeat' first
    | exact c1 _ (by omega)
    | exact c2
    | exact hA
    | exact In.zero
    | with_reducible apply In.add
    | with_reducible apply In.mul

end
end Every.Band.Grid
