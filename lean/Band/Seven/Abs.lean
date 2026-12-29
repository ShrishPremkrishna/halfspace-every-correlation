import Band.Seven.Tail4
import Wide.Signed.HI
import Common.Lemma1

/-! # The third, fifth and seventh absolute moments of a sign sum -/
namespace Every.Band
open Real Finset Noise MeasureTheory Every.Erasure Every.Erasure.Wide
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem Ex_six (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 6) = 15 * (dot a a) ^ 3 - 30 * dot a a * ∑ i, a i ^ 4 + 16 * ∑ i, a i ^ 6 := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    have h : ∀ x : Cube n, (lin a (Fin.cons true x) ^ 6 + lin a (Fin.cons false x) ^ 6) / 2
        = lin (Fin.tail a) x ^ 6 + 15 * a 0 ^ 2 * lin (Fin.tail a) x ^ 4 + 15 * a 0 ^ 4 * lin (Fin.tail a) x ^ 2 + a 0 ^ 6 := fun x => by
      simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Ex_succ, Ex_congr h, Ex_add, Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_const, Ex_four, Ex_sq, dot_succ, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.tail]; ring

theorem Ex_eight (a : Fin n → ℝ) : Ex (fun x => lin a x ^ 8) = 105 * (dot a a) ^ 4 - 420 * dot a a ^ 2 * ∑ i, a i ^ 4 + 448 * dot a a * ∑ i, a i ^ 6
    + 140 * (∑ i, a i ^ 4) ^ 2 - 272 * ∑ i, a i ^ 8 := by
  induction n with
  | zero => simp [Ex, lin, dot]
  | succ n ih =>
    have h : ∀ x : Cube n, (lin a (Fin.cons true x) ^ 8 + lin a (Fin.cons false x) ^ 8) / 2
        = lin (Fin.tail a) x ^ 8 + 28 * a 0 ^ 2 * lin (Fin.tail a) x ^ 6 + 70 * a 0 ^ 4 * lin (Fin.tail a) x ^ 4 + 28 * a 0 ^ 6 * lin (Fin.tail a) x ^ 2 + a 0 ^ 8 := fun x => by
      simp only [lin_cons, sg, ite_true, Bool.false_eq_true, ite_false]; ring
    rw [Ex_succ, Ex_congr h, Ex_add, Ex_add, Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_const, Ex_six, Ex_four, Ex_sq, dot_succ, ih, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.tail]; ring

theorem dot_unit (hv : ∑ i, v i ^ 2 = 1) : dot v v = 1 := by rw [← hv]; exact sum_congr rfl fun i _ => (sq _).symm

/-- The mean of a Taylor remainder, and its integral. -/
theorem RC_mean (v : Fin n → ℝ) (k : ℕ) : HI (fun t => (Ex fun x => RC (k + 1) (t * lin v x)) / t ^ (2 * k + 2)) (π / 2 / (2 * k + 1).factorial * Ex fun x => |lin v x| ^ (2 * k + 1)) := by
  have h := OP.Ex_integral (f := fun (x : Cube n) t => RC (k + 1) (t * lin v x) / t ^ (2 * k + 2)) fun x => (RC_int (lin v x) k).1
  simp only [Ex_div] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2, ← Ex_mul_left]
  exact Ex_congr fun x => by rw [(RC_int (lin v x) k).2]; ring

theorem Ex_cosP (v : Fin n → ℝ) (t : ℝ) : (Ex fun x => cos (t * lin v x)) = ∏ i, cos (t * v i) := by
  have := Ex_cos (fun i => t * v i) 0
  simp only [add_zero, cos_zero, one_mul] at this
  rw [← this]; refine Ex_congr fun x => ?_
  congr 1; simp only [lin, mul_sum]; exact sum_congr rfl fun i _ => by ring

variable (hv : ∑ i, v i ^ 2 = 1)
include hv

theorem RC2_mean (t : ℝ) : (Ex fun x => RC 2 (t * lin v x)) = GR 2 t - (exp (-(t ^ 2 / 2)) - ∏ i, cos (t * v i)) := by
  have e : ∀ x, RC 2 (t * lin v x) = cos (t * lin v x) - 1 + t ^ 2 / 2 * lin v x ^ 2 := fun x => by
    simp [RC, Cp, sum_range_succ]; ring
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_mul_left, Ex_const, Ex_sq, dot_unit hv, Ex_cosP]
  simp [GR, sum_range_succ]; ring

theorem RC3_mean (t : ℝ) : (Ex fun x => RC 3 (t * lin v x)) = GR 3 t - (∑ i, v i ^ 4) * t ^ 4 / 12 + (exp (-(t ^ 2 / 2)) - ∏ i, cos (t * v i)) := by
  have e : ∀ x, RC 3 (t * lin v x) = 1 - cos (t * lin v x) - t ^ 2 / 2 * lin v x ^ 2 + t ^ 4 / 24 * lin v x ^ 4 := fun x => by
    simp [RC, Cp, sum_range_succ, Nat.factorial]; ring
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_const, Ex_sq, Ex_four, dot_unit hv, Ex_cosP]
  simp [GR, sum_range_succ, Nat.factorial]; ring

theorem RC4_mean (t : ℝ) : (Ex fun x => RC 4 (t * lin v x)) =
    GR 4 t + (∑ i, v i ^ 4) * t ^ 4 / 12 - (30 * (∑ i, v i ^ 4) - 16 * ∑ i, v i ^ 6) * t ^ 6 / 720 - (exp (-(t ^ 2 / 2)) - ∏ i, cos (t * v i)) := by
  have e : ∀ x, RC 4 (t * lin v x) = cos (t * lin v x) - 1 + t ^ 2 / 2 * lin v x ^ 2 - t ^ 4 / 24 * lin v x ^ 4 + t ^ 6 / 720 * lin v x ^ 6 := fun x => by
    simp [RC, Cp, sum_range_succ, Nat.factorial]; ring
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_const, Ex_sq, Ex_four, Ex_six, dot_unit hv, Ex_cosP]
  simp [GR, sum_range_succ, Nat.factorial]; ring

omit hv in
/-- The square of `P`, with `D ≤ M B`. -/
theorem PB_sq {B D M t : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (h : D ≤ M * B) : PB B D t ^ 2 ≤ B ^ 2 * (t ^ 4 / 12 + M * t ^ 6 / 45) ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by unfold PB; positivity) ?_ 2
  have := mul_le_mul_of_nonneg_right h (show 0 ≤ t ^ 6 / 45 by positivity)
  unfold PB; linarith

omit hv in
theorem exp_form (t : ℝ) : exp (-(t ^ 2 / 2)) = exp (-t ^ 2 / 2) := by congr 1; ring

/-- What is used of the largest coordinate and of `M`. -/
theorem pointwise {m M t : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) (hM : m ^ 2 ≤ M) (ht : 0 < t) :
    exp (-t ^ 2 / 2) * ((∑ i, v i ^ 4) * t ^ 4 / 12 + (∑ i, v i ^ 6) * t ^ 6 / 45)
      - (∑ i, v i ^ 4) ^ 2 / 2 * (exp (-t ^ 2 / 2) * (t ^ 4 / 12 + M * t ^ 6 / 45) ^ 2) - Tl m v t ≤ exp (-(t ^ 2 / 2)) - ∏ i, cos (t * v i) := by
  refine le_trans ?_ (low_all hv hm h ht)
  have hB : 0 ≤ ∑ i, v i ^ 4 := sum_nonneg fun i _ => by positivity
  have hD : 0 ≤ ∑ i, v i ^ 6 := sum_nonneg fun i _ => by positivity
  have hDB : ∑ i, v i ^ 6 ≤ M * ∑ i, v i ^ 4 := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rw [sq_abs] at h1
    calc v i ^ 6 = v i ^ 2 * v i ^ 4 := by ring
      _ ≤ M * v i ^ 4 := mul_le_mul_of_nonneg_right (h1.trans hM) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (PB_sq (t := t) hB hD hDB) (exp_pos (-t ^ 2 / 2)).le
  rw [exp_form]
  unfold PB at h2 ⊢; linarith

set_option maxHeartbeats 1600000 in
theorem abs3 {m M : ℝ} (hm : 0 < m) (h : ∀ i, |v i| ≤ m) (hj : ∃ i, |v i| = m) (hM : m ^ 2 ≤ M) (hM2 : M ≤ 2) :
    (Ex fun x => |lin v x| ^ 3) / k0 ≤ 2 - (∑ i, v i ^ 4) / 2 - (2 / 15 - 6 * Jm M) * (∑ i, v i ^ 6) + 3 * (3 / 144 + 30 * M / 540 + 105 * M ^ 2 / 2025) * (∑ i, v i ^ 4) ^ 2 := by
  have T4 := Tl_int hv hm h hj hM hM2
  have pt := fun {t : ℝ} (ht : 0 < t) => pointwise hv hm h hM ht
  have m1 := RC_mean v 1
  have g2 : HI (fun t => GR 2 t / t ^ 4) (√(π / 2) / 3) := by have := GR_int 2; generalize √(π / 2) = S at *; norm_num [dbl] at this; exact this
  have k1 : 2 / π * √(π / 2) = k0 := k0_half2
  have k2 := tauM_eq (M := M)
  have k3 : 0 < k0 := by unfold k0; positivity
  generalize ∑ i, v i ^ 4 = B at *
  generalize ∑ i, v i ^ 6 = D at *
  generalize tauM M = τ at *
  generalize Jm M = J at *
  have hp := pi_pos
  have R := (((g2.sub (Mo0.mul (B / 12))).sub (Mo2.mul (D / 45))).add (((Mo4.mul (1 / 144)).add (Mo6.mul (2 * M / 540))).add (Mo8.mul (M ^ 2 / 2025)) |>.mul (B ^ 2 / 2))).add ⟨T4.1, rfl⟩
  have hle := m1.le R fun t ht => by
    have := pt ht
    simp only [Mo]
    rw [show 1 + 1 = 2 by rfl, RC2_mean hv]
    rw [div_le_iff₀ (by positivity)]
    generalize Tl m v t = T at *
    generalize exp (-t ^ 2 / 2) = N at *
    have e : (GR 2 t / t ^ 4 - B / 12 * (t ^ 0 * N) - D / 45 * (t ^ 2 * N) + B ^ 2 / 2 * (1 / 144 * (t ^ 4 * N) + 2 * M / 540 * (t ^ 6 * N) + M ^ 2 / 2025 * (t ^ 8 * N)) + T / t ^ 4) * t ^ 4 =
      GR 2 t - (N * (B * t ^ 4 / 12 + D * t ^ 6 / 45) - B ^ 2 / 2 * (N * (t ^ 4 / 12 + M * t ^ 6 / 45) ^ 2) - T) := by field_simp; ring
    refine le_trans ?_ (le_of_eq e.symm); linarith
  have h2 := mul_le_mul_of_nonneg_left (hle.trans (add_le_add_right T4.2 _)) (show 0 ≤ 2 / π * 6 by positivity)
  rw [div_le_iff₀ k3]
  have e1 : ∀ E : ℝ, 2 / π * 6 * (π / 2 / (2 * 1 + 1).factorial * E) = E := fun E => by norm_num [Nat.factorial]; field_simp
  rw [e1] at h2
  refine h2.trans (le_of_eq ?_)
  linear_combination (6 * (1 / 3 - B / 12 - D / 45 + B ^ 2 / 2 * (3 / 144 + 2 * M / 540 * 15 + M ^ 2 / 2025 * 105))) * k1 + 6 * D * k2

end
end Every.Band
