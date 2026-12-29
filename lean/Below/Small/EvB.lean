import Below.Small.Dom
import Below.Small.ScalA
import Below.Copy.Predict

/-! # The two-sided bound of `e_S` -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy MeasureTheory
open Every.Band.Dual (Fl fac9 hm_even)
open Every.Erasure.Wide (km km_nn km_le km_quad kmult HI HI.add HI.sub HI.mul HI.congr HI.le Mo Mo0 Mo_step)
open Every.Need (hm pow_int)
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem Mo_even : ∀ i : ℕ, HI (Mo (2 * i)) (√(π / 2) * dbl i)
  | 0 => by simpa [dbl] using Mo0
  | i + 1 => by
    have h := Mo_step (Mo_even i)
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, dbl]
    convert h using 1; push_cast; ring

theorem hm_dbl {c : ℝ} (hc : 0 < c) (i : ℕ) : HI (fun t => t ^ (2 * i) * exp (-(c * t ^ 2 / 2))) (√(π / 2) / √c * (1 / c) ^ i * dbl i) :=
  ⟨pow_int hc _, by rw [← dbl_nat, ← hm_even hc]; rfl⟩

/-- The product of the one-coordinate factors while `s t² ≤ 1`. -/
theorem prod_two (hs : 0 < s) (hB : B4 v = s ^ 2) (S : Finset (Fin n)) {t : ℝ} (ht : s * t ^ 2 ≤ 1) :
    0 ≤ (∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) ∧
    1 - 0.12 * s ^ 2 * t ^ 4 ≤ (∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) ∧
    (∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) ≤ exp (aS v S * t ^ 2 / 3) := by
  have w0 : ∀ i, 0 ≤ v i ^ 2 * t ^ 2 := fun i => by positivity
  have w1 : ∀ i, v i ^ 2 * t ^ 2 ≤ 1 := fun i => (mul_le_mul_of_nonneg_right (vsq_le hs hB i) (sq_nonneg t)).trans ht
  have f := fun i => fac9 _ (w0 i) (w1 i)
  have T1 : 1 ≤ ∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2) := by
    simpa using prod_le_prod₀ (s := S) (f := fun _ => (1 : ℝ)) (fun i _ => zero_le_one) fun i _ => (f i).2.2.2.2.1
  have T2 : ∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2) ≤ exp (aS v S * t ^ 2 / 3) := by
    have : aS v S * t ^ 2 / 3 = ∑ i ∈ S, v i ^ 2 * t ^ 2 / 3 := by rw [aS, sum_mul, sum_div]
    rw [this, exp_sum]
    exact prod_le_prod₀ (fun i _ => zero_le_one.trans (f i).2.2.2.2.1) fun i _ => (f i).2.2.2.2.2.1
  have F0 : 0 ≤ ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) := prod_nonneg fun i _ => (f i).1
  have F1 : ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) ≤ 1 := prod_le_one₀ (fun i _ => (f i).1) fun i _ => (f i).2.1
  have F2 : 1 - 0.12 * s ^ 2 * t ^ 4 ≤ ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) := by
    have h := prod_one_sub (univ \ S) (fun i => 1 - Fl 1 (v i ^ 2 * t ^ 2)) (fun i _ => sub_nonneg.2 (f i).2.1) fun i _ => by linarith [(f i).1]
    simp only [sub_sub_cancel] at h
    refine le_trans (sub_le_sub_left ?_ _) h
    calc _ ≤ ∑ i ∈ univ \ S, 0.12 * (v i ^ 4 * t ^ 4) := sum_le_sum fun i _ => by
          have a := (f i).2.2.1
          have b : (v i ^ 2 * t ^ 2) ^ 3 ≤ (v i ^ 2 * t ^ 2) ^ 2 := pow_le_pow_of_le_one (w0 i) (w1 i) (by norm_num)
          have c : (v i ^ 2 * t ^ 2) ^ 2 = v i ^ 4 * t ^ 4 := by ring
          have d : 0 ≤ v i ^ 4 * t ^ 4 := by positivity
          linarith
      _ ≤ ∑ i, 0.12 * (v i ^ 4 * t ^ 4) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity
      _ = _ := by rw [← mul_sum, ← sum_mul, ← B4, hB]; ring
  refine ⟨mul_nonneg (by linarith) F0, F2.trans (le_mul_of_one_le_left F0 T1), ?_⟩
  exact (mul_le_of_le_one_right (by linarith) F1).trans T2

theorem k0_sqrt : k0 * √(π / 2) = 1 := by
  rw [k0, ← sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, sqrt_one]

/-- `a ≤ .09`. -/
theorem aS_le (hs : 0 < s) (h2 : s ≤ 0.02) (hB : B4 v = s ^ 2) {S : Finset (Fin n)} (hk : S.card * s ≤ 0.4) : aS v S ≤ 0.09 := by
  have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => v i ^ 2)
  have h4 : ∑ i ∈ S, (v i ^ 2) ^ 2 ≤ s ^ 2 := by
    rw [← hB, B4]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => by positivity).trans (le_of_eq (sum_congr rfl fun i _ => by ring))
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) S.card)
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [aS]; nlinarith

theorem ev_bounds (hs : 0 < s) (h2 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {l : ℕ} {S : Finset (Fin n)} (hS : S.card = 2 * l + 1) (hk : (2 * l + 1) * s ≤ 0.4) :
    -(s ^ 2 * (0.12 * ((2 * l + 1) * (2 * l + 3)) + 0.22 * (2 * l + 1)) + s ^ 6 * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5) * (2 * l + 7) * (2 * l + 9) * (2 * l + 11))) ≤ Ev km (Tw s) (Rw s) v S - 1 ∧
    Ev km (Tw s) (Rw s) v S - 1 ≤ (2 * l + 1) / 3 * (1 / √0.94 * (1 / 0.94) ^ (l + 1)) * aS v S := by
  have a1 : aS v S ≤ 0.09 := aS_le hs h2 hB (by rw [hS]; push_cast; exact hk)
  have a0 : 0 ≤ aS v S := sum_nonneg fun _ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => t ^ (S.card - 1) * ((∏ i ∈ S, sinc (t * v i)) * ∏ i ∈ univ \ S, cos (t * v i)) with hg
  have gc : Continuous g := by
    have c1 : Continuous fun t : ℝ => ∏ i ∈ S, sinc (t * v i) := continuous_finsetProd _ fun i _ => continuous_sinc.comp (by fun_prop)
    have c2 : Continuous fun t : ℝ => ∏ i ∈ univ \ S, cos (t * v i) := continuous_finsetProd _ fun i _ => by fun_prop
    rw [hg]; exact (continuous_pow _).mul (c1.mul c2)
  have i0 := kmult.scale_integrable (Tw_pos hs) gc
  set I := ∫ t in Set.Ioc (0 : ℝ) (Rw s), km (t / Tw s) * g t with hI
  have H : HI ((Set.Ioc 0 (Rw s)).indicator fun t => km (t / Tw s) * g t) I := by
    refine ⟨i0.indicator measurableSet_Ioc, ?_⟩
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self]
  -- the integrand up to the cut
  have ge : ∀ t : ℝ, g t = Mo (2 * l) t * ((∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2)) := fun t => by
    rw [hg]; simp only; rw [prod_gauss hv S t, hS, Nat.add_sub_cancel, Mo]; ring
  have cut : ∀ t : ℝ, 0 < t → (t ∈ Set.Ioc 0 (Rw s) ↔ s * t ^ 2 ≤ 1) := fun t ht => by
    have r := Rw_sq hs
    constructor
    · intro h
      have := pow_le_pow_left₀ ht.le h.2 2
      rw [r, le_div_iff₀ hs] at this; linarith
    · intro h
      refine ⟨ht, le_of_sq_le_sq ?_ (Rw_pos hs).le⟩
      rw [r, le_div_iff₀ hs]; linarith
  have M0 : ∀ t : ℝ, 0 < t → 0 ≤ Mo (2 * l) t := fun t ht => by unfold Mo; positivity
  have lo := HI.le ((((Mo_even l).sub ((Mo_even (l + 2)).mul (0.12 * s ^ 2))).sub ((Mo_even (l + 1)).mul (0.22 * s ^ 2))).sub ((Mo_even (l + 6)).mul (s ^ 6))) H fun t ht => by
    have m := M0 t ht
    have e : Mo (2 * l) t - 0.12 * s ^ 2 * Mo (2 * (l + 2)) t - 0.22 * s ^ 2 * Mo (2 * (l + 1)) t - s ^ 6 * Mo (2 * (l + 6)) t =
        Mo (2 * l) t * (1 - 0.12 * s ^ 2 * t ^ 4 - 0.22 * s ^ 2 * t ^ 2 - (s * t ^ 2) ^ 6) := by unfold Mo; ring
    rw [e]
    by_cases h : s * t ^ 2 ≤ 1
    · rw [Set.indicator_of_mem ((cut t ht).2 h), ge, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ m
      obtain ⟨p0, p1, -⟩ := prod_two hs hB S h
      generalize (∏ i ∈ S, Dual.Tl 1 (v i ^ 2 * t ^ 2)) * ∏ i ∈ univ \ S, Fl 1 (v i ^ 2 * t ^ 2) = P at p0 p1 ⊢
      have q := km_quad (div_pos ht (Tw_pos hs))
      have q2 : π ^ 2 / 6 * (t / Tw s) ^ 2 = 2.27 ^ 2 / 24 * s ^ 2 * t ^ 2 := by rw [Tw]; field_simp; norm_num
      rw [q2] at q
      have k0' := km_nn (t / Tw s)
      have k1 := km_le (t / Tw s)
      have x0 : 0 ≤ 0.12 * s ^ 2 * t ^ 4 := by positivity
      have y0 : 0 ≤ s ^ 2 * t ^ 2 := by positivity
      have z0 : 0 ≤ (s * t ^ 2) ^ 6 := by positivity
      have r1 := mul_le_mul_of_nonneg_left p1 k0'
      have r2 := mul_le_mul_of_nonneg_right k1 x0
      linarith
    · rw [Set.indicator_of_notMem fun h' => h ((cut t ht).1 h')]
      refine mul_nonpos_of_nonneg_of_nonpos m ?_
      have : 1 ≤ (s * t ^ 2) ^ 6 := one_le_pow₀ (le_of_lt (not_le.1 h))
      have x0 : 0 ≤ 0.12 * s ^ 2 * t ^ 4 := by positivity
      have y0 : 0 ≤ 0.22 * s ^ 2 * t ^ 2 := by positivity
      linarith
  have up := HI.le H ((Mo_even l).add ((hm_dbl (c := 0.94) (by norm_num) (l + 1)).mul (aS v S / 3))) fun t ht => by
    have m := M0 t ht
    have e : Mo (2 * l) t + aS v S / 3 * (t ^ (2 * (l + 1)) * exp (-(0.94 * t ^ 2 / 2))) = Mo (2 * l) t * (1 + aS v S * t ^ 2 / 3 * exp (0.03 * t ^ 2)) := by
      unfold Mo; rw [show -(0.94 * t ^ 2 / 2) = -t ^ 2 / 2 + 0.03 * t ^ 2 by ring, exp_add]; ring
    rw [e]
    have x0 : 0 ≤ aS v S * t ^ 2 / 3 := by positivity
    by_cases h : s * t ^ 2 ≤ 1
    · rw [Set.indicator_of_mem ((cut t ht).2 h), ge, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ m
      obtain ⟨p0, -, p2⟩ := prod_two hs hB S h
      refine (mul_le_of_le_one_left p0 (km_le _)).trans (p2.trans ?_)
      have y : aS v S * t ^ 2 / 3 ≤ 0.03 * t ^ 2 := by nlinarith [sq_nonneg t]
      have r1 := mul_le_mul_of_nonneg_left (exp_le_exp.2 y) x0
      generalize aS v S * t ^ 2 / 3 = x at x0 r1 ⊢
      have r2 := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
      rw [← exp_add, neg_add_cancel, exp_zero] at r2
      linarith
    · rw [Set.indicator_of_notMem fun h' => h ((cut t ht).1 h')]; positivity
  have d0 := dbl_pos l
  have c0 : 0 < k0 := by rw [k0]; have := pi_pos; positivity
  have E : Ev km (Tw s) (Rw s) v S = k0 / dbl l * I := by rw [Ev, hS, show 2 * l + 1 - 2 = 2 * l - 1 by omega, dbl_nat, hI, hg, hS]
  have dv : ∀ x : ℝ, k0 / dbl l * (√(π / 2) * (x * dbl l)) = x := fun x => by
    have := k0_sqrt
    calc _ = k0 * √(π / 2) * x * (dbl l / dbl l) := by ring
      _ = _ := by rw [k0_sqrt, div_self d0.ne']; ring
  have kd : 0 ≤ k0 / dbl l := by positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left lo kd
    rw [← E] at h
    simp only [show l + 2 = l + 1 + 1 by ring, dbl] at h
    push_cast at h
    refine le_trans (le_of_eq ?_) (sub_le_sub_right h 1)
    have := dv (1 - 0.12 * s ^ 2 * ((2 * (l + 1) + 1) * (2 * l + 1)) - 0.22 * s ^ 2 * (2 * l + 1) -
      s ^ 6 * ((2 * (l + 1 + 1 + 1 + 1 + 1) + 1) * ((2 * (l + 1 + 1 + 1 + 1) + 1) * ((2 * (l + 1 + 1 + 1) + 1) * ((2 * (l + 1 + 1) + 1) * ((2 * (l + 1) + 1) * (2 * l + 1)))))))
    linear_combination -this
  · have h := mul_le_mul_of_nonneg_left up kd
    rw [← E, dbl] at h
    refine (sub_le_sub_right h 1).trans (le_of_eq ?_)
    have := dv (1 + aS v S / 3 * (1 / √0.94 * (1 / 0.94) ^ (l + 1) * (2 * l + 1)))
    linear_combination this

theorem eSquare : ESquare := by
  intro n v s hs h2 hB hv l S hl hS hk
  obtain ⟨h1, h3⟩ := ev_bounds hs h2 hB hv hS hk
  generalize Ev km (Tw s) (Rw s) v S - 1 = e at h1 h3 ⊢
  have a0 : 0 ≤ aS v S := sum_nonneg fun _ _ => sq_nonneg _
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set x := (2 * (l : ℝ) + 1) * s with hx
  have x0 : 0 < x := by positivity
  have low : -(0.25 * ((2 * l + 1) * (2 * l + 3)) * s ^ 2) ≤ e := by
    refine le_trans (neg_le_neg ?_) h1
    have f : (x + 4 * s) * (x + 6 * s) * (x + 8 * s) * (x + 10 * s) ≤ 0.48 * 0.52 * 0.56 * 0.6 := by gcongr <;> linarith
    have c := mul_le_mul_of_nonneg_left f (show 0 ≤ s ^ 2 * ((2 * l + 1) * (2 * l + 3)) by positivity)
    have d : 0 ≤ s ^ 2 * (2 * l + 1) := by positivity
    have d2 : 5 * (s ^ 2 * (2 * l + 1)) ≤ s ^ 2 * ((2 * l + 1) * (2 * l + 3)) := by
      rw [show s ^ 2 * ((2 * l + 1) * (2 * l + 3)) = (2 * l + 3) * (s ^ 2 * (2 * (l : ℝ) + 1)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) d
    have e1 : s ^ 6 * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5) * (2 * l + 7) * (2 * l + 9) * (2 * l + 11)) =
        s ^ 2 * ((2 * l + 1) * (2 * l + 3)) * ((x + 4 * s) * (x + 6 * s) * (x + 8 * s) * (x + 10 * s)) := by rw [hx]; ring
    rw [e1]; linarith
  have q : ((2 * l + 1) / 3 * (1 / √0.94 * (1 / 0.94) ^ (l + 1)) * aS v S) ^ 2 = ((2 * l + 1) / 3) ^ 2 * (50 / 47) ^ (2 * l + 3) * aS v S ^ 2 := by
    have : (1 / √(0.94 : ℝ) * (1 / 0.94) ^ (l + 1)) ^ 2 = (50 / 47) ^ (2 * l + 3) := by
      rw [mul_pow, div_pow, sq_sqrt (by norm_num), ← pow_mul, show 2 * l + 3 = (l + 1) * 2 + 1 by ring, pow_succ]; norm_num; ring
    rw [mul_pow, mul_pow, this]
  rw [← q]
  rcases le_total 0 e with h | h
  · have := pow_le_pow_left₀ h h3 2
    linarith [sq_nonneg (0.25 * ((2 * l + 1) * (2 * l + 3)) * s ^ 2)]
  · have : e ^ 2 ≤ (0.25 * ((2 * l + 1) * (2 * l + 3)) * s ^ 2) ^ 2 := sq_le_sq' low (h.trans (by positivity))
    linarith [sq_nonneg ((2 * l + 1) / 3 * (1 / √0.94 * (1 / 0.94) ^ (l + 1)) * aS v S)]

end
end Every.Band.Small
