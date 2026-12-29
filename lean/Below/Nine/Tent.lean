import Band.Mask.SmallMax
import Common.Lemma1
import Wide.Signed.CharSp
import Wide.Signed.Moment

/-! # One coordinate: `3 A_i ≥ c_i P_i`, by the positive transform of the tent -/
namespace Every.Nine
open Real Finset Noise Every.Erasure Every.Erasure.OP Every.Erasure.Wide Every.Band MeasureTheory
noncomputable section
variable {n : ℕ} {v w : Fin n → ℝ} {p : ℝ}

/-! ## The mean of `|T + s|` -/

theorem cos_mean (w : Fin n → ℝ) (t s : ℝ) : (EQ p fun I x => cos (t * (zq p w I x + s))) = cos (t * s) * phi p w t := by
  have h := EQ_coords (p := p) (fun j => t * w j) (fun β _ => cos (β + t * s)) (fun β s' u => by
    simp only [show β + s' + t * s = (β + t * s) + s' by ring, show β - s' + t * s = (β + t * s) - s' by ring, cos_add _ s', cos_sub _ s']; ring)
    (W := fun _ _ => 0) univ fun i _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  simp only [sdiff_self, sum_empty, zero_add, EQ_const, bot_eq_empty] at h
  rw [phi, mul_comm, ← h]; exact EQ_congr fun I x => by
    rw [zq_eq, mul_add, mul_sum]; congr 2; exact sum_congr rfl fun _ _ => by ring

theorem abs_shift (w : Fin n → ℝ) (s : ℝ) : IntegrableOn (fun t => (1 - cos (t * s) * phi p w t) / t ^ 2) (Set.Ioi 0) ∧
    (EQ p fun I x => |zq p w I x + s|) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - cos (t * s) * phi p w t) / t ^ 2 := by
  obtain ⟨h1, h2⟩ := EQ_integral (p := p) (f := fun I x t => (1 - cos (t * (zq p w I x + s))) / t ^ 2) fun I x => one_sub_cos_integrable _
  have e : ∀ t : ℝ, (EQ p fun I x => (1 - cos (t * (zq p w I x + s))) / t ^ 2) = (1 - cos (t * s) * phi p w t) / t ^ 2 := fun t => by
    have : ∀ (I : Finset (Fin n)) (x : Cube n), (1 - cos (t * (zq p w I x + s))) / t ^ 2 = 1 / t ^ 2 * (1 - cos (t * (zq p w I x + s))) := fun I x => by ring
    rw [EQ_congr this, EQ_mul_left, EQ_sub, EQ_const, cos_mean]; ring
  simp only [e] at h1 h2
  exact ⟨h1, by rw [← h2, ← EQ_mul_left]; exact EQ_congr fun I x => abs_eq_int _⟩

/-- The tent `(|c| - |t|)₊`. -/
def ten (c t : ℝ) : ℝ := (|t + c| + |t - c|) / 2 - |t|

theorem ten_mean (w : Fin n → ℝ) (c a : ℝ) : IntegrableOn (fun t => cos (t * a) * (1 - cos (t * c)) * phi p w t / t ^ 2) (Set.Ioi 0) ∧
    (EQ p fun I x => ten c (zq p w I x + a)) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), cos (t * a) * (1 - cos (t * c)) * phi p w t / t ^ 2 := by
  obtain ⟨i1, h1⟩ := abs_shift (p := p) w (a + c)
  obtain ⟨i2, h2⟩ := abs_shift (p := p) w (a - c)
  obtain ⟨i3, h3⟩ := abs_shift (p := p) w a
  have e : ∀ t : ℝ, 1 / 2 * ((1 - cos (t * (a + c)) * phi p w t) / t ^ 2 + (1 - cos (t * (a - c)) * phi p w t) / t ^ 2) - (1 - cos (t * a) * phi p w t) / t ^ 2 =
      cos (t * a) * (1 - cos (t * c)) * phi p w t / t ^ 2 := fun t => by
    rw [show t * (a + c) = t * a + t * c by ring, show t * (a - c) = t * a - t * c by ring, cos_add, cos_sub]; ring
  have i : IntegrableOn (fun t => 1 / 2 * ((1 - cos (t * (a + c)) * phi p w t) / t ^ 2 + (1 - cos (t * (a - c)) * phi p w t) / t ^ 2) - (1 - cos (t * a) * phi p w t) / t ^ 2) (Set.Ioi 0) :=
    ((i1.add i2).const_mul (1 / 2)).sub i3
  refine ⟨i.congr_fun (fun t _ => e t) measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi fun t _ => e t]
  have e5 := integral_sub ((i1.add i2).const_mul (1 / 2)) i3
  have e6 := integral_add i1 i2
  simp only [Pi.add_apply] at e5 e6
  rw [integral_const_mul, e6] at e5
  rw [e5]
  have e4 : ∀ (I : Finset (Fin n)) (x : Cube n), ten c (zq p w I x + a) = 1 / 2 * (|zq p w I x + (a + c)| + |zq p w I x + (a - c)|) - |zq p w I x + a| := fun I x => by
    rw [ten, show zq p w I x + a + c = zq p w I x + (a + c) by ring, show zq p w I x + a - c = zq p w I x + (a - c) by ring]; ring
  rw [EQ_congr e4, EQ_sub, EQ_mul_left, EQ_add, h1, h2, h3]; ring

theorem ten_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (w : Fin n → ℝ) (c a : ℝ) : (EQ p fun I x => ten c (zq p w I x + a)) ≤ EQ p fun I x => ten c (zq p w I x) := by
  obtain ⟨i1, h1⟩ := ten_mean (p := p) w c a
  obtain ⟨i2, h2⟩ := ten_mean (p := p) w c 0
  simp only [add_zero] at h2
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on i1 i2 measurableSet_Ioi fun t _ => ?_) (by positivity)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (phi_nonneg hp hp1 t)) (sq_nonneg t)
  rw [mul_zero, cos_zero]
  exact mul_le_mul_of_nonneg_right (cos_le_one _) (by linarith [cos_le_one (t * c)])

/-- Three tents cover the step. -/
theorem three_ten (c t : ℝ) : c / 2 * (Real.sign (t + c) - Real.sign (t - c)) ≤ ten c t + ten c (t + c) + ten c (t + -c) := by
  have e : ten c t + ten c (t + c) + ten c (t + -c) = (|t + 2 * c| + |t - 2 * c|) / 2 - (|t + c| + |t - c|) / 2 := by
    rw [ten, ten, ten, show t + c + c = t + 2 * c by ring, show t + c - c = t by ring, show t + -c + c = t by ring, show t + -c - c = t - 2 * c by ring, ← sub_eq_add_neg]; ring
  rw [e]
  have a1 := le_abs_self (t + 2 * c); have a2 := neg_abs_le (t + 2 * c); have a3 := le_abs_self (t - 2 * c); have a4 := neg_abs_le (t - 2 * c)
  rcases lt_trichotomy (t + c) 0 with h1 | h1 | h1 <;> rcases lt_trichotomy (t - c) 0 with h2 | h2 | h2 <;>
    simp only [Real.sign_of_neg, Real.sign_of_pos, Real.sign_zero, abs_of_neg, abs_of_pos, abs_zero, h1, h2] <;> linarith

/-! ## Averaging one coordinate -/

theorem EQ_split1 (_hp : 0 < p) (i : Fin n) (u : ℝ) (Φ : ℝ → ℝ → ℝ) {β : Finset (Fin n) → Cube n → ℝ} (hβ : Free i β) :
    (EQ p fun I x => Φ (β I x + u * Yv p I x i) (Yv p I x i)) =
      p * (EQ p fun I x => (Φ (β I x + u / √p) (1 / √p) + Φ (β I x - u / √p) (-(1 / √p))) / 2) + (1 - p) * EQ p fun I x => Φ (β I x) 0 := by
  have h1 : ∀ I, (Ex fun x => Φ (β I x + u * Yv p I x i) (Yv p I x i)) =
      (if i ∈ I then 1 else 0) * (Ex fun x => (Φ (β I x + u / √p) (1 / √p) + Φ (β I x - u / √p) (-(1 / √p))) / 2) + (if i ∈ I then 0 else 1) * Ex fun x => Φ (β I x) 0 := fun I => by
    by_cases h : i ∈ I
    · simp only [h, ite_true, one_mul, zero_mul, add_zero]
      have h2 := Ex_equiv (fl i) fun x => Φ (β I x + u * Yv p I x i) (Yv p I x i)
      have h3 : 2 * (Ex fun x => Φ (β I x + u * Yv p I x i) (Yv p I x i)) = 2 * Ex fun x => (Φ (β I x + u / √p) (1 / √p) + Φ (β I x - u / √p) (-(1 / √p))) / 2 := by
        rw [two_mul]; nth_rw 1 [← h2]
        rw [← Ex_add, ← Ex_mul_left]
        refine Ex_congr fun x => ?_
        rw [hβ.2, Yv_fl_self, Yv, ite_eq_left h]
        rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp only [sg, h, ite_true, Bool.false_eq_true, ite_false]
        · rw [show β I x + u * -(1 / √p) = β I x - u / √p by ring, show β I x + u * (1 / √p) = β I x + u / √p by ring]; ring
        · rw [show β I x + u * -(-1 / √p) = β I x + u / √p by ring, show β I x + u * (-1 / √p) = β I x - u / √p by ring, show -(-1 / √p) = 1 / √p by ring, show -1 / √p = -(1 / √p) by ring]; ring
      linarith
    · simp [h, Yv]
  rw [EQ, EI_congr h1, EI_add, EI_free p i 1 0 _ fun I => Ex_congr fun x => by rw [hβ.1], EI_free p i 0 1 _ fun I => Ex_congr fun x => by rw [hβ.1]]
  simp only [EQ]; ring

/-- `v` without the coordinate `i`. -/
def off (v : Fin n → ℝ) (i : Fin n) : Fin n → ℝ := fun j => if j = i then 0 else v j

theorem zq_off (v : Fin n → ℝ) (i : Fin n) (I : Finset (Fin n)) (x : Cube n) : zq p v I x = zq p (off v i) I x + v i * Yv p I x i := by
  rw [zq_eq, zq_eq, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => off v i j * Yv p I x j) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, off v i j * Yv p I x j = ∑ j ∈ univ.erase i, v j * Yv p I x j := sum_congr rfl fun j hj => by rw [off, ite_eq_right (mem_erase.1 hj).1]
  rw [this, off, ite_eq_left rfl]; ring

theorem free_off (p : ℝ) (v : Fin n → ℝ) (i : Fin n) : Free i (zq p (off v i)) := by
  have h : ∀ I x, zq p (off v i) I x = ∑ j ∈ univ.erase i, v j * Yv p I x j := fun I x => by
    rw [zq_eq, ← add_sum_erase univ _ (mem_univ i), off, ite_eq_left rfl, zero_mul, zero_add]
    exact sum_congr rfl fun j hj => by rw [off, ite_eq_right (mem_erase.1 hj).1]
  constructor
  · intro I x; rw [h, h]; exact sum_congr rfl fun j hj => by rw [Yv_insert (mem_erase.1 hj).1]
  · intro I x; rw [h, h]; exact sum_congr rfl fun j hj => by rw [Yv_fl (mem_erase.1 hj).1]

theorem vis_zq (hp : 0 < p) (v : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : vis v I x = Real.sign (zq p v I x) := by
  have hd := sqrt_pos.2 hp
  rw [vis, zq]
  rcases lt_trichotomy (lin (restr v I) x) 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (div_neg_of_neg_of_pos h hd)]
  · rw [h, zero_div]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (div_pos h hd)]

/-- **One coordinate**: `E |T| Y_i² ≥ y + (1 - p)/3 · v_i Q_i / p`. -/
theorem one_coord (hp : 0 < p) (hp1 : p ≤ 1 / 20) (v : Fin n → ℝ) (i : Fin n) :
    (EQ p fun I x => |zq p v I x|) + (1 - p) / 3 * (v i * Band.Q1 p v i / p) ≤ EQ p fun I x => |zq p v I x| * Yv p I x i ^ 2 := by
  have hd := sqrt_pos.2 hp
  have d2 : √p ^ 2 = p := sq_sqrt hp.le
  set w := off v i with hw
  set c := v i / √p with hc
  have hf := free_off p v i
  rw [← hw] at hf
  have s1 := EQ_split1 hp i (v i) (fun z _ => |z|) hf
  have s2 := EQ_split1 hp i (v i) (fun z y => |z| * y ^ 2) hf
  have s3 := EQ_split1 hp i (v i) (fun z y => Real.sign z * y) hf
  simp only [← zq_off, hw] at s1 s2 s3
  rw [← hw] at s1 s2 s3
  have q : v i * Band.Q1 p v i = p * EQ p fun I x => c / 2 * (Real.sign (zq p w I x + c) - Real.sign (zq p w I x - c)) := by
    have : Band.Q1 p v i = EQ p fun I x => Real.sign (zq p v I x) * Yv p I x i := EQ_congr fun I x => by rw [vis_zq hp]
    rw [this, s3]; simp only [mul_zero, EQ_const, add_zero]
    rw [mul_left_comm, ← EQ_mul_left]; congr 1; exact EQ_congr fun I x => by rw [hc]; ring
  have t : (EQ p fun I x => |zq p v I x| * Yv p I x i ^ 2) = EQ p fun I x => (|zq p w I x + c| + |zq p w I x - c|) / 2 := by
    rw [s2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EQ_const, add_zero]
    rw [← EQ_mul_left]; refine EQ_congr fun I x => ?_
    rw [neg_sq, div_pow, one_pow, d2, ← hc]
    have : p * (1 / p) = 1 := by field_simp
    linear_combination (|zq p w I x + c| + |zq p w I x - c|) / 2 * this
  have k : (EQ p fun I x => c / 2 * (Real.sign (zq p w I x + c) - Real.sign (zq p w I x - c))) ≤ 3 * EQ p fun I x => ten c (zq p w I x) := by
    refine (EQ_mono hp.le (by linarith) fun I x => three_ten c (zq p w I x)).trans ?_
    rw [EQ_add, EQ_add]
    linarith [ten_le hp hp1 w c c, ten_le hp hp1 w c (-c)]
  have j : (EQ p fun I x => ten c (zq p w I x)) = (EQ p fun I x => (|zq p w I x + c| + |zq p w I x - c|) / 2) - EQ p fun I x => |zq p w I x| := by
    rw [← EQ_sub]; rfl
  rw [t, s1, q, mul_div_cancel_left₀ _ hp.ne']
  rw [j] at k
  have := mul_le_mul_of_nonneg_left k (show 0 ≤ (1 - p) / 3 by linarith)
  rw [← hc]; linarith

/-! ## The fourth moment -/

theorem four_eq (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) : (EQ p fun I x => zq p v I x ^ 4) = 3 + (1 / p - 3) * B4 v := by
  have h : ∀ I : Finset (Fin n), (Ex fun x => zq p v I x ^ 4) = 1 / p ^ 2 * (3 * msq v I ^ 2 - 2 * ∑ i ∈ I, v i ^ 4) := fun I => by
    have e : ∀ x, zq p v I x ^ 4 = lin (restr v I) x ^ 4 / p ^ 2 := fun x => by rw [zq, div_pow, show √p ^ 4 = (√p ^ 2) ^ 2 by ring, sq_sqrt hp.le]
    rw [Ex_congr e, Ex_div, Every.Ex_four, dot_self_eq, sum_restr v I two_ne_zero, sum_restr v I (by norm_num : (4 : ℕ) ≠ 0), msq]; ring
  have m : EI p (fun I => msq v I ^ 2) = p ^ 2 + p * (1 - p) * B4 v := by
    have h1 := EI_affine_sq p p fun i => v i ^ 2
    have e : ∀ I : Finset (Fin n), msq v I = p + ∑ i, v i ^ 2 * ctr p i I := fun I => by
      have : p = p * ∑ i, v i ^ 2 := by rw [hv, mul_one]
      nth_rw 1 [this]
      simp only [msq, ctr, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, ← sum_mul]; ring
    rw [EI_congr fun I => by rw [e], h1]; congr 2; exact sum_congr rfl fun i _ => by ring
  rw [EQ, EI_congr h, EI_mul_left, EI_sub, EI_mul_left, EI_mul_left, m, EI_sum_mem]
  change _ * (_ - 2 * (p * B4 v)) = _
  field_simp; ring

theorem three_le (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) : (EQ p fun I x => |zq p v I x| ^ 3) ≤ √(3 + (1 / p - 3) * B4 v) := by
  have p3 : 3 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
  have B0 := B4_nonneg v
  set M := √(3 + (1 / p - 3) * B4 v) with hM
  have a0 : 0 < 3 + (1 / p - 3) * B4 v := by have := mul_nonneg (sub_nonneg.2 p3) B0; linarith
  have M0 : 0 < M := sqrt_pos.2 a0
  have h1 := EQ_mono (F := fun I x => |zq p v I x| ^ 3) (K := fun I x => M / 2 * zq p v I x ^ 2 + 1 / (2 * M) * zq p v I x ^ 4) hp.le (by linarith) fun I x => by
    have e : M / 2 * zq p v I x ^ 2 + 1 / (2 * M) * zq p v I x ^ 4 - |zq p v I x| ^ 3 = 1 / (2 * M) * (|zq p v I x| * (M - |zq p v I x|)) ^ 2 := by
      rw [← sq_abs (zq p v I x), show zq p v I x ^ 4 = |zq p v I x| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]; field_simp; ring
    have : 0 ≤ 1 / (2 * M) * (|zq p v I x| * (M - |zq p v I x|)) ^ 2 := by positivity
    linarith
  rw [EQ_add, EQ_mul_left, EQ_mul_left, zq_sq hp hv, four_eq hp hv, ← sq_sqrt a0.le, ← hM] at h1
  have e : 1 / (2 * M) * M ^ 2 = M / 2 := by field_simp
  linarith
end
end Every.Nine
