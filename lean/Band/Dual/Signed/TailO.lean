import Band.Near
import Band.Mid
import Band.Dual.Signed.Gap
import Common.Tails

/-! # The product of cosines against its expansion, over `t⁴`: the ordinary cube -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure Every.Erasure.Wide OP MeasureTheory Every.Analytic
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C t : ℝ}

/-- A Gaussian beyond `L`, times `K⁴`. -/
def cut (c L t : ℝ) : ℝ := (Set.Ioi L).indicator (fun t => (2 / π) ^ 4 * (t ^ 0 * exp (-(c * t ^ 2)))) t

theorem cut_nonneg (c L t : ℝ) : 0 ≤ cut c L t := Set.indicator_nonneg (fun t _ => by positivity) t
theorem cut_int {c L e : ℝ} (hc : 0 < c) (hL : 0 < L) (h : 10 ≤ c * L ^ 2) (he : 0.165 * (1 / 10000) ≤ e * (2 * c * L)) :
    IntegrableOn (cut c L) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, cut c L t ≤ e := by
  have i := (TI_integrable 0 hc (L := L)).const_mul ((2 / π) ^ 4)
  have hs : Set.Ioi L ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hL.le
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioi).2 i).integrableOn
  · unfold cut
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 hs, integral_const_mul]
    have h1 : exp (-(c * L ^ 2)) ≤ 1 / 10000 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10
      rw [← exp_natCast_mul] at this
      norm_num at this
      refine le_trans ?_ (this.trans (exp_le_exp.2 h)); norm_num
    have h2 := TI0_tail hc hL h1
    have h3 : (2 / π) ^ 4 ≤ 0.165 := by
      have : 2 / π ≤ 0.6367 := by rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d4]
      exact (pow_le_pow_left₀ (by positivity) this 4).trans (by norm_num)
    change (2 / π) ^ 4 * TI 0 c L ≤ e
    refine (mul_le_mul h3 h2 ?_ (by norm_num)).trans ?_
    · exact setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
    · rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]; exact he

/-- The majorant. `b⁴ = B`. -/
def mO (v : Fin n → ℝ) (b t : ℝ) : ℝ :=
  0.035 * b ^ 2 * b ^ 4 * (t ^ 2 * exp (-t ^ 2 / 2)) + (b ^ 4) ^ 2 / 288 * (t ^ 4 * exp (-t ^ 2 / 2)) +
    b ^ 4 * (cut 0.33 (π / (2 * b)) t + cut 0.156 (1.4 / b ^ 2) t + cut 0.5 (2 / b ^ 2) t) + b ^ 4 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)

theorem quarter {x b : ℝ} (hb : 0 < b) (ht : π / (2 * b) < x) : 1 ≤ b ^ 4 * (2 / π) ^ 4 * x ^ 4 := by
  have h : 1 ≤ b * (2 / π) * x := by
    rw [div_lt_iff₀ (by positivity)] at ht
    have : b * (2 / π) * x = x * (2 * b) / π := by ring
    rw [this, one_le_div pi_pos]; exact ht.le
  calc (1 : ℝ) = 1 ^ 4 := by norm_num
    _ ≤ (b * (2 / π) * x) ^ 4 := pow_le_pow_left₀ zero_le_one h 4
    _ = _ := by ring

theorem prod_tail (hv : ∑ i, v i ^ 2 = 1) {b : ℝ} (hb : 0 < b) (hB : b ^ 4 = B4 v) (b1 : b ≤ 0.27) (ht : π / (2 * b) < t) :
    |∏ i, cos (t * v i)| ≤ t ^ 4 * (b ^ 4 * (cut 0.33 (π / (2 * b)) t + cut 0.156 (1.4 / b ^ 2) t + cut 0.5 (2 / b ^ 2) t) + b ^ 4 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) := by
  have hp := pi_gt_d4
  have t0 : 0 < t := lt_trans (by positivity) ht
  have c1 := cut_nonneg 0.33 (π / (2 * b)) t
  have c2 := cut_nonneg 0.156 (1.4 / b ^ 2) t
  have c3 := cut_nonneg 0.5 (2 / b ^ 2) t
  have b4 : 0 < b ^ 4 := by positivity
  have t4 : 0 < t ^ 4 := by positivity
  have q := quarter hb ht
  have F0 : 0 ≤ ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (div_nonneg (farb_nonneg _ _) (sq_nonneg _))
  have pay (c L : ℝ) (hL : L < t) (P : ℝ) (hP : P ≤ exp (-(c * t ^ 2))) : P ≤ t ^ 4 * (b ^ 4 * cut c L t) := by
    refine hP.trans ?_
    rw [cut, Set.indicator_of_mem (show t ∈ Set.Ioi L from hL)]
    have := mul_le_mul_of_nonneg_right q (exp_pos (-(c * t ^ 2))).le
    linear_combination this
  have sB : b ^ 4 * t ^ 2 = (b ^ 2 * t) ^ 2 := by ring
  have b2 : 0 < b ^ 2 := by positivity
  rcases le_or_gt t (1.4 / b ^ 2) with h1 | h1
  · rw [le_div_iff₀ b2] at h1
    have := pay 0.33 _ ht _ (prod_rate hv (t := t) (q := 1.96) (c := 0.33) (by rw [← hB, sB]; nlinarith [mul_pos t0 b2]) (by norm_num))
    refine this.trans (mul_le_mul_of_nonneg_left ?_ t4.le)
    nlinarith [mul_nonneg b4.le c2, mul_nonneg b4.le c3, mul_nonneg b4.le F0]
  rcases le_or_gt t (2 / b ^ 2) with h2 | h2
  · rw [le_div_iff₀ b2] at h2
    have := pay 0.156 _ h1 _ (prod_rate hv (t := t) (q := 4) (c := 0.156) (by rw [← hB, sB]; nlinarith [mul_pos t0 b2]) (by norm_num))
    refine this.trans (mul_le_mul_of_nonneg_left ?_ t4.le)
    nlinarith [mul_nonneg b4.le c1, mul_nonneg b4.le c3, mul_nonneg b4.le F0]
  · have p1 := pay 0.5 _ h2 (exp (-t ^ 2 / 2)) (by rw [show -t ^ 2 / 2 = -(0.5 * t ^ 2) by ring])
    have p2 : |∏ i, cos (t * v i)| ≤ exp (-t ^ 2 / 2) + ∑ i, v i ^ 2 * farb |v i| t := by
      refine (prod_far hv t).trans ?_
      calc _ ≤ ∑ i, v i ^ 2 * (exp (-t ^ 2 / 2) + farb |v i| t) := sum_le_sum fun i _ => by
            rcases eq_or_ne (v i) 0 with h | h
            · simp [h]
            · exact mul_le_mul_of_nonneg_left (bump_split (abs_pos.2 h) t0) (sq_nonneg _)
        _ = _ := by simp only [mul_add]; rw [sum_add_distrib, ← sum_mul, hv, one_mul]
    have p3 : ∑ i, v i ^ 2 * farb |v i| t ≤ t ^ 4 * (b ^ 4 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) := by
      have e : t ^ 4 * (b ^ 4 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) = b ^ 4 * t ^ 2 / 4 * ∑ i, v i ^ 2 * farb |v i| t := by
        rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_; field_simp
      rw [e]
      refine le_mul_of_one_le_left (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (farb_nonneg _ _)) ?_
      rw [div_lt_iff₀ b2] at h2
      rw [sB]; nlinarith
    nlinarith [mul_nonneg t4.le (mul_nonneg b4.le c1), mul_nonneg t4.le (mul_nonneg b4.le c2)]

theorem rst_le (hv : ∑ i, v i ^ 2 = 1) {b : ℝ} (hb : 0 < b) (hB : b ^ 4 = B4 v) (b1 : b ≤ 0.27) (ht : 0 < t) :
    |rst (fun t => ∏ i, cos (t * v i)) (B4 v / 12) t| ≤ t ^ 4 * mO v b t := by
  have hs (i : Fin n) : v i ^ 2 ≤ b ^ 2 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have := single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
    change v i ^ 4 ≤ B4 v at this
    rw [← hB] at this; linarith
  have N0 := exp_pos (-t ^ 2 / 2)
  have F0 : 0 ≤ ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (div_nonneg (farb_nonneg _ _) (sq_nonneg _))
  have T0 : 0 ≤ b ^ 4 * (cut 0.33 (π / (2 * b)) t + cut 0.156 (1.4 / b ^ 2) t + cut 0.5 (2 / b ^ 2) t) + b ^ 4 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2) := by
    have := cut_nonneg 0.33 (π / (2 * b)) t
    have := cut_nonneg 0.156 (1.4 / b ^ 2) t
    have := cut_nonneg 0.5 (2 / b ^ 2) t
    positivity
  have em : t ^ 4 * mO v b t = exp (-t ^ 2 / 2) * (0.035 * b ^ 2 * b ^ 4 * t ^ 6 + (b ^ 4 * t ^ 4 / 12) ^ 2 / 2) +
      t ^ 4 * (b ^ 4 * (cut 0.33 (π / (2 * b)) t + cut 0.156 (1.4 / b ^ 2) t + cut 0.5 (2 / b ^ 2) t) + b ^ 4 / 4 * ∑ i, v i ^ 2 * (farb |v i| t / t ^ 2)) := by
    rw [mO]; ring
  have er : rst (fun t => ∏ i, cos (t * v i)) (B4 v / 12) t = exp (-t ^ 2 / 2) * (1 - b ^ 4 * t ^ 4 / 12) - ∏ i, cos (t * v i) := by
    rw [rst, ← hB, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]; ring
  rw [em, er]
  have T1 := mul_nonneg (show 0 ≤ t ^ 4 by positivity) T0
  have q1 : 0 ≤ exp (-t ^ 2 / 2) * (0.035 * b ^ 2 * b ^ 4 * t ^ 6) := by positivity
  have q2 : 0 ≤ exp (-t ^ 2 / 2) * ((b ^ 4 * t ^ 4 / 12) ^ 2 / 2) := by positivity
  rcases le_or_gt t (π / (2 * b)) with h | h
  · have ha (i : Fin n) : |t * v i| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos ht]
      rw [le_div_iff₀ (by positivity)] at h
      have := mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq (hs i) hb.le) ht.le
      linarith
    have u := prod_near' hv hs ha
    have l := prod_upper hv ha
    rw [← hB] at u l
    rw [abs_le]
    constructor <;> nlinarith
  · have p := prod_tail hv hb hB b1 h
    have a1 := (abs_le.1 p).1
    have a2 := (abs_le.1 p).2
    have k : |1 - b ^ 4 * t ^ 4 / 12| ≤ 0.035 * b ^ 2 * b ^ 4 * t ^ 6 + (b ^ 4 * t ^ 4 / 12) ^ 2 / 2 := by
      have h3 : 2.467 ≤ (b * t) ^ 2 := by
        rw [div_lt_iff₀ (by positivity)] at h
        have : 1.5708 - 0.0001 ≤ b * t := by linarith [pi_gt_d4]
        nlinarith
      have e1 : b ^ 4 * t ^ 4 = ((b * t) ^ 2) ^ 2 := by ring
      have e2 : 0.035 * b ^ 2 * b ^ 4 * t ^ 6 = 0.035 * ((b * t) ^ 2) ^ 3 := by ring
      rw [e1, e2]
      generalize (b * t) ^ 2 = y at *
      have y2 : 6.086 ≤ y ^ 2 := by nlinarith
      have y3 : 2.467 * y ^ 2 ≤ y ^ 3 := by nlinarith [sq_nonneg y]
      rw [abs_le]; constructor
      · nlinarith [sq_nonneg (y ^ 2 / 12 - 1)]
      · nlinarith [sq_nonneg (y ^ 2 / 12)]
    have k1 := mul_le_mul_of_nonneg_left (abs_le.1 k).1 N0.le
    have k2 := mul_le_mul_of_nonneg_left (abs_le.1 k).2 N0.le
    rw [abs_le]
    constructor <;> linarith

theorem mom_two : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2 / 2) = √(π / 2) := by
  have := Scalar.mom_step 0
  rw [Scalar.mom_zero] at this; simpa [Scalar.mom] using this
theorem mom_four : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-t ^ 2 / 2) = 3 * √(π / 2) := by
  have := Scalar.mom_step 2
  have h2 : Scalar.mom 2 = √(π / 2) := mom_two
  rw [h2] at this; norm_num [Scalar.mom] at this ⊢; linarith

theorem mO_int (hC : B4 v ≤ C) (hC1 : C ≤ 0.005) {b : ℝ} (hb : 0 < b) (hB : b ^ 4 = B4 v) (b1 : b ^ 2 ≤ 0.0708) :
    IntegrableOn (mO v b) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, mO v b t ≤ ((0.035 * √C + 3 * C / 288) / k0 + ftl C) * B4 v := by
  have hp := pi_gt_d4
  have hq := pi_lt_d4
  have b2 : 0 < b ^ 2 := by positivity
  have b4 : 0 < b ^ 4 := by positivity
  have bb : b ≤ 0.2661 := by nlinarith
  have hs (i : Fin n) : v i ^ 2 ≤ b ^ 2 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have := single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i)
    change v i ^ 4 ≤ B4 v at this
    rw [← hB] at this; linarith
  have L1 : 5.9 ≤ π / (2 * b) := by rw [le_div_iff₀ (by positivity)]; linarith
  have L2 : 19 ≤ 1.4 / b ^ 2 := by rw [le_div_iff₀ b2]; linarith
  have L3 : 28 ≤ 2 / b ^ 2 := by rw [le_div_iff₀ b2]; linarith
  obtain ⟨i1, j1⟩ := cut_int (c := 0.33) (e := 0.000005) (by norm_num) (by linarith : 0 < π / (2 * b)) (by nlinarith) (by linarith)
  obtain ⟨i2, j2⟩ := cut_int (c := 0.156) (e := 0.000005) (by norm_num) (by linarith : 0 < 1.4 / b ^ 2) (by nlinarith) (by linarith)
  obtain ⟨i3, j3⟩ := cut_int (c := 0.5) (e := 0.000005) (by norm_num) (by linarith : 0 < 2 / b ^ 2) (by nlinarith) (by linarith)
  have f (i : Fin n) : IntegrableOn (fun t => v i ^ 2 * (farb |v i| t / t ^ 2)) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 2) ≤ v i ^ 4 * (√(π / 2) / 3 * 1.036) := by
    rcases eq_or_ne (v i) 0 with h | h
    · simp [h]
    · obtain ⟨a, c⟩ := farb_int' (abs_pos.2 h)
      refine ⟨a.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans ?_
      rw [sq_abs]
      have : 1 + 5 * v i ^ 2 / π ^ 2 ≤ 1.036 := by
        have : 5 * v i ^ 2 / π ^ 2 ≤ 0.036 := by rw [div_le_iff₀ (by positivity)]; nlinarith [hs i]
        linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ v i ^ 4 * (√(π / 2) / 3) by positivity)
      linarith
  have i4 := integrable_finsetSum univ fun i _ => (f i).1
  have m2 := (Scalar.mom_int 2).const_mul (0.035 * b ^ 2 * b ^ 4)
  have m4 := (Scalar.mom_int 4).const_mul ((b ^ 4) ^ 2 / 288)
  have ic := ((i1.add i2).add i3).const_mul (b ^ 4)
  have ia := ((m2.add m4).add ic).add (i4.const_mul (b ^ 4 / 4))
  refine ⟨ia, ?_⟩
  have e : ∫ t in Set.Ioi 0, mO v b t = 0.035 * b ^ 2 * b ^ 4 * √(π / 2) + (b ^ 4) ^ 2 / 288 * (3 * √(π / 2)) +
      b ^ 4 * ((∫ t in Set.Ioi 0, cut 0.33 (π / (2 * b)) t) + (∫ t in Set.Ioi 0, cut 0.156 (1.4 / b ^ 2) t) + ∫ t in Set.Ioi 0, cut 0.5 (2 / b ^ 2) t) +
      b ^ 4 / 4 * ∑ i, ∫ t in Set.Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 2) := by
    rw [← integral_finsetSum univ fun i _ => (f i).1]
    refine (integral_add ((m2.add m4).add ic) (i4.const_mul (b ^ 4 / 4))).trans (congrArg₂ (· + ·) ?_ (integral_const_mul _ _))
    refine (integral_add (m2.add m4) ic).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (integral_add m2 m4).trans ?_
      rw [integral_const_mul, integral_const_mul, mom_four, mom_two]
    · refine (integral_const_mul _ _).trans (congrArg (b ^ 4 * ·) ?_)
      exact (integral_add (i1.add i2) i3).trans (congrArg₂ (· + ·) (integral_add i1 i2) rfl)
  have hF : ∑ i, ∫ t in Set.Ioi 0, v i ^ 2 * (farb |v i| t / t ^ 2) ≤ b ^ 4 * (√(π / 2) / 3 * 1.036) := by
    rw [hB, B4, sum_mul]; exact sum_le_sum fun i _ => (f i).2
  have hr : √(π / 2) ≤ 1.2534 := by rw [sqrt_le_left (by norm_num)]; linarith
  have r0 := sqrt_nonneg (π / 2)
  have hk : √(π / 2) = 1 / k0 := by rw [eq_div_iff k0_pos.ne', mul_comm]; exact k0_half
  have bC : b ^ 4 ≤ C := hB ▸ hC
  have bs : b ^ 2 ≤ √C := le_sqrt_of_sq_le (by linarith [show (b ^ 2) ^ 2 = b ^ 4 by ring])
  rw [e, ftl, add_div, ← hB]
  have g1 := mul_le_mul_of_nonneg_left hF (show 0 ≤ b ^ 4 / 4 by positivity)
  have g2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add j1 j2) j3) b4.le
  have g3 := mul_le_mul_of_nonneg_right bs (show 0 ≤ 0.035 * b ^ 4 * √(π / 2) by positivity)
  have g4 := mul_le_mul_of_nonneg_right bC (show 0 ≤ b ^ 4 * (3 * √(π / 2)) / 288 by positivity)
  have g5 : b ^ 4 * (b ^ 4 * √(π / 2)) ≤ C * b ^ 4 * 1.2534 := by
    have := mul_le_mul (mul_le_mul_of_nonneg_right bC b4.le) hr r0 (by nlinarith)
    linarith
  have g6 : 0 ≤ C * b ^ 4 := by nlinarith
  rw [show 0.035 * √C / k0 = 0.035 * √C * (1 / k0) by ring, show 3 * C / 288 / k0 = 3 * C / 288 * (1 / k0) by ring, ← hk]
  nlinarith

/-- Everything for the ordinary cube. -/
theorem ordinary (hv : ∑ i, v i ^ 2 = 1) (hC : B4 v ≤ C) (hC1 : C ≤ 0.005) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, M t ≤ ((0.035 * √C + 3 * C / 288) / k0 + ftl C) * B4 v ∧
      ∀ t, 0 < t → |rst (fun t => ∏ i, cos (t * v i)) (B4 v / 12) t| ≤ t ^ 4 * M t := by
  have hB : 0 < B4 v := by
    obtain ⟨i, _, hne⟩ := exists_ne_zero_of_sum_ne_zero (hv.trans_ne one_ne_zero)
    have h0 : v i ≠ 0 := fun h => hne (by rw [h]; ring)
    exact (by positivity : 0 < v i ^ 4).trans_le (single_le_sum (f := fun i => v i ^ 4) (fun i _ => by positivity) (mem_univ i))
  have hb : 0 < √(√(B4 v)) := sqrt_pos.2 (sqrt_pos.2 hB)
  have h2 : √(√(B4 v)) ^ 2 = √(B4 v) := sq_sqrt (sqrt_nonneg _)
  have h4 : √(√(B4 v)) ^ 4 = B4 v := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2, sq_sqrt hB.le]
  have b1 : √(√(B4 v)) ^ 2 ≤ 0.0708 := by rw [h2, sqrt_le_left (by norm_num)]; norm_num at hC1 ⊢; linarith
  obtain ⟨a, c⟩ := mO_int hC hC1 hb h4 b1
  exact ⟨_, a, c, fun t ht => rst_le hv hb h4 (by nlinarith) ht⟩

end
end Every.Band.Dual.Sig
