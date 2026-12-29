import Below.Price.ExcSum
import Below.Small.Mom

/-! # The absolute moments of the orders 3 to 11 with the signed Gaussian of order five, up to `s = .13` -/
namespace Every.Band.Price
open Real Finset Every.Erasure Every.Erasure.Wide Every.Band.Copy Every.Band.Small Noise MeasureTheory
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- The absolute moment of order `2 h + 1` of the derivative of order `2 k` of the Gaussian, over `κ (2 h + 1)!`, with the sign of `c_k`. -/
def gm (h k : ℕ) : ℝ := if k ≤ h + 1 then (-1) ^ k / dbl (h + 1 - k) else (-1) ^ (h + 1) * dbl (k - h - 1)
def em (h : ℕ) : ℝ := if h = 1 then 0.0335 else if h = 2 then 0.014 else if h = 3 then 0.0065 else if h = 4 then 0.0045 else 0.0025

/-- What is left of the product after the signed Gaussian of order five. -/
def E5 (v : Fin n → ℝ) (t : ℝ) : ℝ := ∏ i, cos (t * v i) - exp (-(t ^ 2 / 2)) * ∑ k ∈ range 6, cc v k * (t ^ 2) ^ k

/-- The kernel with the integral `√(π/2) g`. -/
def gk (h k : ℕ) (t : ℝ) : ℝ := if k ≤ h + 1 then (-1) ^ k * (GR (h + 1 - k) t / t ^ (2 * (h + 1 - k))) else (-1) ^ (h + 1) * Mo (2 * (k - h - 1)) t

theorem Mo_ev : ∀ i : ℕ, HI (Mo (2 * i)) (√(π / 2) * dbl i)
  | 0 => by simpa [dbl] using Mo0
  | i + 1 => by
    have h := Mo_step (Mo_ev i)
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, dbl]
    convert h using 1; push_cast; ring

theorem gk_int (h k : ℕ) : HI (gk h k) (√(π / 2) * gm h k) := by
  unfold gk gm
  split_ifs
  · convert HI.mul (GR_int (h + 1 - k)) ((-1) ^ k) using 1; ring
  · convert HI.mul (Mo_ev (k - h - 1)) ((-1) ^ (h + 1)) using 1; ring

theorem GR0 (t : ℝ) : GR 0 t = exp (-(t ^ 2 / 2)) := by simp [GR]

theorem RC_five (hs : 0 < s) (s1 : s ≤ 1) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (hh : 1 ≤ h) (h5 : h ≤ 5) {t : ℝ} (ht : 0 < t) :
    (Ex fun x => RC (h + 1) (t * lin v x)) / t ^ (2 * h + 2) = (∑ k ∈ range 6, cc v k * gk h k t) + (-1) ^ (h + 1) * (E5 v t / t ^ (2 * h + 2)) := by
  have t0 := ht.ne'
  have eN : exp (-t ^ 2 / 2) = exp (-(t ^ 2 / 2)) := by congr 1; ring
  rw [RC_id hs s1 hB hvs hv hh, Er, E5]
  interval_cases h <;> simp only [sum_range_succ, sum_range_zero, gk, Mo, eN] <;> norm_num [GR0] <;> field_simp <;> ring

theorem E5_pt (hs : 0 < s) (s1 : s ≤ 0.13) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (hvm : ∀ i, |v i| ≤ m) (hms : m ^ 2 ≤ s)
    {h : ℕ} (hh : 1 ≤ h) (h5 : h ≤ 5) {t : ℝ} (ht : 0 < t) :
    |E5 v t| / t ^ (2 * h + 2) ≤ 0.0019 * s ^ 6 * Mo (2 * (5 - h)) t + 3.186 * (s / 2.4) ^ 12 * Mo (2 * (11 - h)) t + (0.40533 * s) ^ (h - 1) * (Tl m v t / t ^ 4) := by
  have eN : exp (-t ^ 2 / 2) = exp (-(t ^ 2 / 2)) := by congr 1; ring
  have N0 := exp_pos (-(t ^ 2 / 2))
  have T0 := Tl_nonneg m v t
  have a1 : 0 ≤ 0.0019 * s ^ 6 * Mo (2 * (5 - h)) t := by unfold Mo; positivity
  have a2 : 0 ≤ 3.186 * (s / 2.4) ^ 12 * Mo (2 * (11 - h)) t := by unfold Mo; positivity
  have a3 : 0 ≤ (0.40533 * s) ^ (h - 1) * (Tl m v t / t ^ 4) := by positivity
  have p1 : t ^ (2 * (5 - h)) * t ^ (2 * h + 2) = t ^ 12 := by rw [← pow_add]; congr 1; omega
  have p2 : t ^ (2 * (11 - h)) * t ^ (2 * h + 2) = t ^ 24 := by rw [← pow_add]; congr 1; omega
  rcases le_or_gt (s * t ^ 2) 2.4 with c | c
  · have h1 := cen6 hs s1 hB hv c
    have e : E5 v t = exp (-(t ^ 2 / 2)) * (exp (t ^ 2 / 2) * ∏ i, cos (t * v i) - ∑ i ∈ range 6, PowerSeries.coeff i (Cs v ∅) * (t ^ 2) ^ i) := by
      rw [mul_sub, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]; rfl
    have h2 : |E5 v t| / t ^ (2 * h + 2) ≤ 0.0019 * s ^ 6 * Mo (2 * (5 - h)) t := by
      rw [e, abs_mul, abs_of_pos N0, div_le_iff₀ (by positivity), Mo, eN]
      refine (mul_le_mul_of_nonneg_left h1 N0.le).trans (le_of_eq ?_)
      linear_combination -(0.0019 * s ^ 6 * exp (-(t ^ 2 / 2))) * p1
    linarith
  · have x0 : 0 < s * t ^ 2 := by positivity
    have y1 : 1 ≤ s * t ^ 2 / 2.4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h4 : |∑ k ∈ range 6, cc v k * (t ^ 2) ^ k| ≤ 2.186 * (s * t ^ 2 / 2.4) ^ 12 := by
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k hk => ?_) ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right eF_six.1 (by positivity))))
      have hk' := mem_range.1 hk
      have e0 := eF_nonneg k
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2) ^ k)]
      calc _ ≤ s ^ k * eF k * (t ^ 2) ^ k := mul_le_mul_of_nonneg_right (cc_le hs s1 hB hv k) (by positivity)
        _ = 2.4 ^ k * eF k * (s * t ^ 2 / 2.4) ^ k := by rw [div_pow, mul_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 (by omega)) (by positivity)
    have h5' : (1 : ℝ) ≤ (s * t ^ 2 / 2.4) ^ 12 := one_le_pow₀ y1
    have h6 : |E5 v t| ≤ exp (-(t ^ 2 / 2)) * (3.186 * (s * t ^ 2 / 2.4) ^ 12) + Tl m v t := by
      rw [E5]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos N0]
      have := prod_abs hv hm hvm ht
      have h7 := mul_le_mul_of_nonneg_left h4 N0.le
      have h8 := mul_le_mul_of_nonneg_left h5' N0.le
      linarith
    have h9 : |E5 v t| / t ^ (2 * h + 2) ≤ 3.186 * (s / 2.4) ^ 12 * Mo (2 * (11 - h)) t + (0.40533 * s) ^ (h - 1) * (Tl m v t / t ^ 4) := by
      refine (div_le_div_of_nonneg_right h6 (by positivity)).trans ?_
      rw [add_div]
      refine add_le_add ?_ ?_
      · rw [div_le_iff₀ (by positivity), Mo, eN]
        refine le_of_eq ?_
        rw [div_pow, div_pow, mul_pow]
        linear_combination -(3.186 * (s ^ 12 / 2.4 ^ 12) * exp (-(t ^ 2 / 2))) * p2
      · by_cases hT : t ∈ Set.Ioi (π / (2 * m))
        · have r1 : 1 ≤ 0.40533 * s * t ^ 2 := by
            have q1 : π / (2 * m) < t := hT
            rw [div_lt_iff₀ (by positivity)] at q1
            have q2 : π ^ 2 ≤ (t * (2 * m)) ^ 2 := pow_le_pow_left₀ pi_pos.le q1.le 2
            have q3 : 9.8690 ≤ π ^ 2 := by nlinarith [pi_gt_d4]
            have q4 : t ^ 2 * m ^ 2 ≤ t ^ 2 * s := mul_le_mul_of_nonneg_left hms (sq_nonneg t)
            nlinarith
          obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
          rw [Nat.add_sub_cancel, div_le_iff₀ (by positivity)]
          refine (le_mul_of_one_le_right T0 (one_le_pow₀ (n := j) r1)).trans (le_of_eq ?_)
          rw [show 2 * (j + 1) + 2 = 2 * j + 4 by ring, pow_add t, mul_pow, ← pow_mul]; field_simp
        · rw [Tl, Set.indicator_of_notMem hT]; simp
    linarith

theorem Jm_mid : Jm 0.13 ≤ 0.0306 := by
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have k1 : k0 ≤ 1 := by
    rw [k0]; exact sqrt_le_one.2 (by rw [div_le_one pi_pos]; linarith)
  have e1 : exp (-(π ^ 2 / (8 * 0.13))) ≤ 0.00013 := by
    have h1 : -(π ^ 2 / (8 * 0.13)) ≤ -9 := neg_le_neg (by rw [le_div_iff₀ (by norm_num)]; nlinarith)
    have h2 : exp (-9) = exp (-1) ^ 9 := by rw [← exp_natCast_mul]; norm_num
    refine (exp_le_exp.2 h1).trans ?_
    rw [h2]
    calc _ ≤ (0.36788 : ℝ) ^ 9 := by gcongr; linarith [exp_neg_one_lt_d9]
      _ ≤ _ := by norm_num
  have e2 : (2 / π) ^ 5 ≤ 0.106 := by
    have : 2 / π ≤ 0.6370 := by rw [div_le_iff₀ pi_pos]; linarith
    refine (pow_le_pow_left₀ (by positivity) this 5).trans (by norm_num)
  have e3 : 0.36 ≤ √0.13 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have e4 : (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * 0.13))) / √0.13 ≤ 0.00004 := by
    rw [div_le_iff₀ (by linarith)]
    exact (mul_le_mul e2 e1 (exp_pos _).le (by norm_num)).trans (by linarith)
  have e5 : 0 ≤ (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * 0.13))) / √0.13 := by positivity
  have e6 : 28.4 * 0.13 / π ^ 2 ≤ 0.3745 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have := mul_le_mul k1 e4 e5 zero_le_one
  unfold Jm; norm_num at this e6 ⊢; linarith

theorem mom5_num (hs : 0 < s) (s1 : s ≤ 0.13) {h : ℕ} (hh : 1 ≤ h) (h5 : h ≤ 5) :
    0.0019 * s ^ 6 * dbl (5 - h) + 3.186 * (s / 2.4) ^ 12 * dbl (11 - h) + (0.40533 * s) ^ (h - 1) * (0.0306 * s ^ 3) ≤ em h * s ^ (min h 4) * s ^ 2 := by
  have k : ∀ a b : ℕ, s ^ (a + b) ≤ s ^ a * 0.13 ^ b := fun a b => by rw [pow_add]; gcongr
  have q : (s / 2.4) ^ 12 = s ^ 12 / 2.4 ^ 12 := div_pow _ _ _
  rw [q]
  interval_cases h
  · have := k 3 3; have := k 3 9; have : 0 < s ^ 3 := by positivity
    norm_num [em, dbl] at *; linarith
  · have := k 4 2; have := k 4 8; have : 0 < s ^ 4 := by positivity
    norm_num [em, dbl] at *; linarith
  · have := k 5 1; have := k 5 7; have : 0 < s ^ 5 := by positivity
    norm_num [em, dbl, mul_pow] at *; linarith
  · have := k 6 6; have : 0 < s ^ 6 := by positivity
    norm_num [em, dbl, mul_pow] at *; linarith
  · have := k 6 1; have := k 6 6; have : 0 < s ^ 6 := by positivity
    norm_num [em, dbl, mul_pow] at *; linarith

theorem mom5 (hs : 0 < s) (s1 : s ≤ 0.13) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (h1 : 1 ≤ h) (h5 : h ≤ 5) :
    |(Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - ∑ k ∈ range 6, cc v k * gm h k| ≤ em h * s ^ (min h 4) * s ^ 2 := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 => ?_; rw [h0, sum_empty] at hv; exact zero_ne_one hv
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |v i|) hne
  have hvm : ∀ i, |v i| ≤ |v j| := fun i => hj i (mem_univ i)
  have hm : 0 < |v j| := by
    by_contra h0
    have h1 : ∀ i, v i = 0 := fun i => abs_nonpos_iff.1 ((hvm i).trans (not_lt.1 h0))
    simp [h1] at hv
  have hms : |v j| ^ 2 ≤ s := by rw [sq_abs]; exact hvs j
  have T4 := Tl_int hv hm hvm ⟨j, rfl⟩ (hms.trans s1) (by norm_num)
  have hD : ∑ i, v i ^ 6 ≤ s ^ 3 := by
    calc ∑ i, v i ^ 6 ≤ ∑ i, s * v i ^ 4 := sum_le_sum fun i _ => by
          rw [show v i ^ 6 = v i ^ 2 * v i ^ 4 by ring]; exact mul_le_mul_of_nonneg_right (hvs i) (by positivity)
      _ = s * B4 v := by rw [B4, mul_sum]
      _ = s ^ 3 := by rw [hB]; ring
  have D0 : 0 ≤ ∑ i, v i ^ 6 := sum_nonneg fun i _ => by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = √(π / 2) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact sqrt_pos.2 (by positivity)
  have q2 : q ^ 2 = π / 2 := by rw [hq]; exact sq_sqrt (by positivity)
  have kq : k0 = 1 / q := by
    have := k0_half2; rw [← hq] at this
    rw [← this, eq_div_iff q0.ne']
    have := pi_pos
    rw [mul_assoc, ← sq, q2]; field_simp
  have tq : tauM 0.13 = q * Jm 0.13 := by
    have h1 := tauM_eq (M := 0.13)
    rw [kq] at h1
    have hp := pi_pos
    have h2 : tauM 0.13 = π / 2 * (2 / π * tauM 0.13) := by field_simp
    rw [h2, h1, ← q2]; field_simp
  have g1 : HI (fun t => ∑ k ∈ range 6, cc v k * gk h k t) (∑ k ∈ range 6, cc v k * (q * gm h k)) :=
    HI.sum _ fun k _ => by rw [hq]; exact HI.mul (gk_int h k) _
  have e1 : HI (fun t => (-1) ^ (h + 1) * (E5 v t / t ^ (2 * h + 2))) (π / 2 / (2 * h + 1).factorial * (Ex fun x => |lin v x| ^ (2 * h + 1)) - ∑ k ∈ range 6, cc v k * (q * gm h k)) :=
    ((RC_mean v h).sub g1).congr fun t ht => by rw [RC_five hs (by linarith) hB hvs hv h1 h5 ht, add_sub_cancel_left]
  have b1 := (((Mo_ev (5 - h)).mul (0.0019 * s ^ 6)).add ((Mo_ev (11 - h)).mul (3.186 * (s / 2.4) ^ 12))).add (HI.mul ⟨T4.1, rfl⟩ ((0.40533 * s) ^ (h - 1)))
  have b2 := b1.mul (-1)
  have pt : ∀ t, 0 < t → |(-1) ^ (h + 1) * (E5 v t / t ^ (2 * h + 2))| ≤ 0.0019 * s ^ 6 * Mo (2 * (5 - h)) t + 3.186 * (s / 2.4) ^ 12 * Mo (2 * (11 - h)) t + (0.40533 * s) ^ (h - 1) * (Tl |v j| v t / t ^ 4) := fun t ht => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos (by positivity : 0 < t ^ (2 * h + 2))]
    exact E5_pt hs s1 hB hv hm hvm hms h1 h5 ht
  have c1 := e1.le b1 fun t ht => (abs_le.1 (pt t ht)).2
  have c2 := b2.le e1 fun t ht => by have := (abs_le.1 (pt t ht)).1; linarith
  have c3 : ∫ t in Set.Ioi 0, Tl |v j| v t / t ^ 4 ≤ q * (0.0306 * s ^ 3) := by
    refine T4.2.trans ?_
    rw [tq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul Jm_mid hD D0 (by norm_num)) q0.le
  have c4 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ (0.40533 * s) ^ (h - 1) by positivity)
  have num := mul_le_mul_of_nonneg_left (mom5_num hs s1 h1 h5) q0.le
  rw [← hq] at c1 c2
  have e2 : (Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - ∑ k ∈ range 6, cc v k * gm h k =
      (π / 2 / (2 * h + 1).factorial * (Ex fun x => |lin v x| ^ (2 * h + 1)) - ∑ k ∈ range 6, cc v k * (q * gm h k)) / q := by
    rw [sub_div, sum_div]
    congr 1
    · rw [kq, ← q2]; field_simp
    · refine sum_congr rfl fun k _ => ?_; field_simp
  rw [e2, abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_le]
  constructor <;> linarith

end
end Every.Band.Price
