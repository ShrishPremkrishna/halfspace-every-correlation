import Below.One.Interfaces
import Below.One.Szarek
import Wide.Mean
import Band.Basic

/-! # The normal of the sign near its first direction, and the disagreement with the sign of `U` -/
namespace Every.One
open Real Finset Noise Every.Erasure Every.Erasure.Wide Band Band.Copy MeasureTheory Every.Analytic
open Band.Dual hiding aj
noncomputable section
variable {n : ℕ} {a α v : Fin n → ℝ}

/-! ## The absolute mean from below -/

/-- `E|α·X| ≥ κ (1 - c ∑ α⁴)`, `c = (1 + 5 m² / π²) / 3`, for a unit vector with `|α i| ≤ m`. -/
theorem abs_low (hv : ∑ i, α i ^ 2 = 1) {m : ℝ} (hm : ∀ i, |α i| ≤ m) :
    k0 - k0 * ((1 + 5 * m ^ 2 / π ^ 2) / 3) * B4 α ≤ Ex fun x => |lin α x| := by
  have hme := moment_eq α 0
  have hi := moment_integrable α 0
  simp only [add_zero, mul_zero, cos_zero, one_mul] at hme hi
  have hF (i : Fin n) : IntegrableOn (fun t => α i ^ 2 * (farb |α i| t / t ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, α i ^ 2 * (farb |α i| t / t ^ 2) ≤ √(π / 2) * ((1 + 5 * m ^ 2 / π ^ 2) / 3) * α i ^ 4 := by
    by_cases h0 : α i = 0
    · simp [h0]
    · have := farb_int' (abs_pos.2 h0)
      refine ⟨this.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left this.2 (sq_nonneg _)).trans ?_
      have h2 : |α i| ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hm i) 2
      calc _ = √(π / 2) * ((1 + 5 * |α i| ^ 2 / π ^ 2) / 3) * α i ^ 4 := by rw [sq_abs]; ring
        _ ≤ _ := by gcongr
  have hsum : IntegrableOn (fun t => ∑ i, α i ^ 2 * (farb |α i| t / t ^ 2)) (Set.Ioi 0) := integrable_finsetSum _ fun i _ => (hF i).1
  have key := setIntegral_mono_on (one_sub_gauss_integrable.sub hsum) hi measurableSet_Ioi fun t (ht : 0 < t) => by
    have h2 : ∑ i, α i ^ 2 * bump |α i| t ≤ exp (-t ^ 2 / 2) + ∑ i, α i ^ 2 * farb |α i| t := by
      calc _ ≤ ∑ i, (α i ^ 2 * exp (-t ^ 2 / 2) + α i ^ 2 * farb |α i| t) := sum_le_sum fun i _ => by
            rw [← mul_add]
            by_cases h0 : α i = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (bump_split (abs_pos.2 h0) ht) (sq_nonneg _)
        _ = _ := by rw [sum_add_distrib, ← sum_mul, hv, one_mul]
    have h4 := (abs_le.1 (prod_far hv t)).2
    have e : ∑ i, α i ^ 2 * (farb |α i| t / t ^ 2) = (∑ i, α i ^ 2 * farb |α i| t) / t ^ 2 := by rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    simp only [Pi.sub_apply]
    rw [e, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simp only [Pi.sub_apply] at key
  rw [integral_sub one_sub_gauss_integrable hsum, integral_finsetSum _ fun i _ => (hF i).1] at key
  have h5 := sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => (hF i).2
  rw [← mul_sum] at h5
  have h6 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 2 / π by positivity)
  have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 / π by positivity)
  have kr := K_root
  rw [mul_sub, ← k0_eq_int, ← hme] at h6
  have e : 2 / π * (√(π / 2) * ((1 + 5 * m ^ 2 / π ^ 2) / 3) * ∑ i, α i ^ 4) = k0 * ((1 + 5 * m ^ 2 / π ^ 2) / 3) * B4 α := by rw [← kr, B4]; ring
  rw [e] at h7; linarith

/-! ## The normal -/

theorem Nrm.coeff (h : Nrm a α) (S : Finset (Fin n)) : coeff (sgn α) S = coeff (sgn a) S := Ex_congr fun x => by rw [h.same]

/-- A strict sign has a unit normal. -/
theorem normal : Normal := fun n a ha hx => by
  have h0 : 0 < ∑ i, a i ^ 2 := by
    refine (sum_nonneg fun i _ => sq_nonneg (a i)).lt_of_ne fun h => ?_
    have h1 : ∀ i, a i = 0 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 h.symm i (mem_univ i); simpa using this
    exact ha (fun _ => true) (by simp [lin, h1])
  set N := √(∑ i, a i ^ 2) with hN
  have N0 : 0 < N := sqrt_pos.2 h0
  have e : ∀ x, lin (fun i => a i / N) x = lin a x / N := fun x => by rw [lin, lin, sum_div]; exact sum_congr rfl fun i _ => by ring
  refine ⟨fun i => a i / N, fun x => by rw [e]; exact div_ne_zero (ha x) N0.ne', ?_, fun x => ?_⟩
  · simp only [div_pow]; rw [← sum_div, hN, sq_sqrt h0.le, div_self h0.ne']
  · rw [sgn, sgn, e]
    rcases (ha x).lt_or_gt with h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (div_neg_of_neg_of_pos h N0)]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (div_pos h N0)]

theorem gapv_sq (a α : Fin n → ℝ) : gapv a α ^ 2 = ∑ i, (α i - dir a i) ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem gapv_nonneg (a α : Fin n → ℝ) : 0 ≤ gapv a α := sqrt_nonneg _

theorem Nrm.mean (h : Nrm a α) (hx : 0 < nx a) : nx a * (1 - gapv a α ^ 2 / 2) = Ex fun x => |lin α x| := by
  have e1 : (Ex fun x => |lin α x|) = Ex fun x => sgn a x * lin α x := Ex_congr fun x => by
    rw [← h.same, sgn]
    rcases (h.strict x).lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have e2 : ∀ i, (Ex fun x => sgn a x * sg (x i)) = nx a * dir a i := fun i => by rw [← coeff_single, dir]; field_simp
  rw [e1, Ex_mul_lin, dot]
  simp only [e2]
  have e3 : gapv a α ^ 2 = 2 - 2 * ∑ i, α i * dir a i := by
    rw [gapv_sq, sum_congr rfl fun i _ => show (α i - dir a i) ^ 2 = α i ^ 2 + dir a i ^ 2 - 2 * (α i * dir a i) by ring, sum_sub_distrib, sum_add_distrib, h.unit, dir_unit hx, ← mul_sum]
    norm_num
  rw [e3, show 1 - (2 - 2 * ∑ i, α i * dir a i) / 2 = ∑ i, α i * dir a i by ring, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem nx_le_mean (hx : 0 < nx a) : nx a ≤ Ex fun x => |lin (dir a) x| := by
  rw [← mean_dir hx]
  refine Ex_mono fun x => (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sgn a x)

theorem gapv_lt (h : Nrm a α) (hk : k0 ≤ nx a) {C : ℝ} (hC : C ≤ 0.0046) (hE : (Ex fun x => |lin (dir a) x|) ≤ k0 + C) : gapv a α < 0.49 := by
  have x0 := k0_pos.trans_le hk
  have h1 := h.mean x0
  have h2 := szarek_unit h.unit
  have h3 := (nx_le_mean x0).trans hE
  have h4 : (0.7071 : ℝ) ≤ 1 / √2 := by
    rw [le_div_iff₀ (by positivity)]
    have : √2 ≤ 1.41422 := (sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  have k := k0_lt
  by_contra! hc
  have h5 : (0.49 : ℝ) ^ 2 ≤ gapv a α ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  have h6 : nx a * (0.49 ^ 2 / 2) ≤ nx a * (gapv a α ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) x0.le
  norm_num at h6; nlinarith

theorem normal_far : NormalFar := fun n a α h hk =>
  ⟨h.mean (k0_pos.trans_le hk), szarek_unit h.unit, fun hs hE => gapv_lt h hk (C := 0.27 * BB a) (by
    have h1 : ss a ^ 2 = BB a := sq_sqrt (B4_nonneg _)
    have := pow_le_pow_left₀ (sqrt_nonneg _) hs 2
    change ss a ^ 2 ≤ _ at this; rw [h1] at this; norm_num at this ⊢; linarith) hE⟩

/-- `‖α²‖ ≤ s + (2 m + d) d`. -/
theorem root_B4 (_h : Nrm a α) {m d : ℝ} (hm : ∀ i, |dir a i| ≤ m) (m0 : 0 ≤ m) (hd : gapv a α ≤ d) : √(B4 α) ≤ ss a + (2 * m + d) * gapv a α := by
  have d0 := gapv_nonneg a α
  set g : Fin n → ℝ := fun i => α i - dir a i with hg
  have g1 : ∀ i, |g i| ≤ gapv a α := fun i => abs_le_sqrt (single_le_sum (f := fun i => (α i - dir a i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  -- Minkowski for `α² = v² + (2 v + g) g`
  have tri : √(∑ i, (dir a i ^ 2 + (2 * dir a i + g i) * g i) ^ 2) ≤ √(∑ i, (dir a i ^ 2) ^ 2) + √(∑ i, ((2 * dir a i + g i) * g i) ^ 2) := by
    have := norm_add_le (WithLp.toLp 2 fun i => dir a i ^ 2 : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 fun i => (2 * dir a i + g i) * g i)
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at this
    exact this
  have e1 : ∑ i, (dir a i ^ 2 + (2 * dir a i + g i) * g i) ^ 2 = B4 α := sum_congr rfl fun i _ => by simp only [hg]; ring
  have e2 : ∑ i, (dir a i ^ 2) ^ 2 = BB a := sum_congr rfl fun i _ => by ring
  have b : ∑ i, ((2 * dir a i + g i) * g i) ^ 2 ≤ ((2 * m + d) * gapv a α) ^ 2 := by
    rw [mul_pow, gapv_sq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
    rw [abs_mul, abs_two]; linarith [hm i, g1 i]
  rw [e1, e2] at tri
  refine tri.trans (add_le_add le_rfl ?_)
  rw [sqrt_le_left (by have := d0.trans hd; positivity)]; exact b

theorem normal_near : NormalNear := fun n a α h hk hs hE => by
  have x0 := k0_pos.trans_le hk
  have s0 : 0 ≤ ss a := sqrt_nonneg _
  have e2 : ss a ^ 2 = BB a := sq_sqrt (B4_nonneg _)
  have B0 : BB a ≤ 0.0004 := by rw [← e2]; have := pow_le_pow_left₀ s0 hs 2; norm_num at this ⊢; linarith
  have d0 := gapv_nonneg a α
  have d1 := gapv_lt h hk (C := 0.24 * BB a) (by linarith) hE
  have hm : ∀ i, |dir a i| ≤ 0.1415 := fun i => by
    have h1 := pow_le_BB a i
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [Even.pow_abs (by decide)]; norm_num at h1 ⊢; linarith
  have hα : ∀ i, |α i| ≤ 0.8 := fun i => by
    have h1 : |α i - dir a i| ≤ gapv a α := abs_le_sqrt (single_le_sum (f := fun i => (α i - dir a i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
    have h2 := abs_add_le (α i - dir a i) (dir a i)
    rw [sub_add_cancel] at h2; linarith [hm i]
  have h1 := h.mean x0
  have h2 := abs_low h.unit hα
  have h3 := (nx_le_mean x0).trans hE
  have k1 := k0_gt
  have b0 := B4_nonneg α
  have c1 : (1 + 5 * 0.8 ^ 2 / π ^ 2) / 3 ≤ 0.4416 := by
    have : 5 * 0.8 ^ 2 / π ^ 2 ≤ 5 * 0.8 ^ 2 / 9.86 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [pi_gt_d4])
    norm_num at this ⊢; linarith
  -- `d² ≤ .6017 s² + .8832 B(α)`
  have q1 : gapv a α ^ 2 ≤ 0.6017 * ss a ^ 2 + 0.8832 * B4 α := by
    have h4 : k0 * ((1 + 5 * 0.8 ^ 2 / π ^ 2) / 3) * B4 α ≤ k0 * (0.4416 * B4 α) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 b0) k0_pos.le
    have h5 : k0 * (gapv a α ^ 2 / 2) ≤ nx a * (gapv a α ^ 2 / 2) := mul_le_mul_of_nonneg_right hk (by positivity)
    have h6 : 0.24 * BB a ≤ k0 * (0.30085 * BB a) := by have := mul_le_mul_of_nonneg_right k1.le (B4_nonneg (dir a)); change _ * BB a ≤ _ * BB a at this; linarith
    have h7 : k0 * (gapv a α ^ 2 / 2) ≤ k0 * (0.30085 * BB a + 0.4416 * B4 α) := by linarith
    have := le_of_mul_le_mul_left h7 k0_pos
    rw [e2]; linarith
  have q2 : gapv a α ≤ 0.776 * ss a + 0.94 * √(B4 α) := by
    have r0 := sqrt_nonneg (B4 α)
    refine le_of_sq_le_sq (q1.trans ?_) (by positivity)
    nlinarith [sq_sqrt b0, mul_nonneg s0 r0, sq_nonneg (ss a)]
  have r1 := root_B4 h hm (by norm_num) d1.le
  have g1 : gapv a α ≤ 0.13 := by norm_num at r1 q2 ⊢; linarith
  have r2 := root_B4 h hm (by norm_num) g1
  norm_num at r2 q2 ⊢; linarith

/-! ## Disagreement -/

theorem disagree : Disagree := fun n a α h hx => by
  constructor
  · rw [← mean_dir hx, ← Ex_sub]
    refine Ex_congr fun x => ?_
    rw [Ad]
    rcases lt_trichotomy (lin (dir a) x) 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  · intro x
    have e : lin (fun i => α i - dir a i) x = lin α x - lin (dir a) x := by rw [lin, lin, lin, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e, Ad, ← h.same, sgn]
    rcases (h.strict x).lt_or_gt with h1 | h1 <;> rcases lt_trichotomy (lin (dir a) x) 0 with h2 | h2 | h2 <;>
      simp only [h2, Real.sign_of_neg, Real.sign_of_pos, h1, Real.sign_zero, abs_zero] <;> norm_num
    · rw [abs_of_pos h2, abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg h2, abs_of_pos (by linarith)]; linarith
end
end Every.One
