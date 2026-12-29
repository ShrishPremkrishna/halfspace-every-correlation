import Below.Tilt.Coef
import Below.Tilt.Law
import Band.Seven.Abs

/-! # The tilt inequality, and the gain in the third moment -/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual
noncomputable section
variable {n : ℕ}

theorem tilt_ineq : TiltIneq := fun n α v a c x Y D ha h1 hv hx hA hc hY hl hf hD => by
  have hp := pairing n α v a c x h1
  have k := k0_gt
  have e : (Ex fun y => sgn α y * lin (fun i => v i * (1 + a i)) y ^ 3) ≤ k0 * Y := (Ex_mono fun y => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]; exact mul_le_of_le_one_left (by positivity) (abs_sgn α y)).trans hY
  have h2 := mul_le_mul_of_nonneg_left e hc
  have h3 := mul_le_mul_of_nonneg_right hx hl
  refine gate n α (test c v a) (ts c v a) (k0 * ff c Y v a) (gg c v a) (UU c v a) D ha (vis_test c v a) (mul_nonneg (by linarith) hf) ?_ (visible n α v a c hv hA hc) (dual_norm n v a c).le hD
  rw [hp, ff]; linarith

/-! ## The third moment -/

theorem Jm_le : Jm 0.493 ≤ 0.0638 := by
  have p1 := pi_gt_d6; have p2 := pi_lt_d6
  have e1 : (2 / π) ^ 5 ≤ (0.63663 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ pi_pos]; linarith) 5
  have s1 : (0.702 : ℝ) ≤ √0.493 := le_sqrt_of_sq_le (by norm_num)
  have e2 : exp (-(π ^ 2 / (8 * 0.493))) ≤ 0.0830 := by
    have h : (2.5 : ℝ) ≤ π ^ 2 / (8 * 0.493) := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    refine (exp_le_exp.2 (neg_le_neg h)).trans ?_
    have h5 := exp_one_gt_d9
    have h6 : exp 2.5 ^ 2 = exp 1 ^ 5 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
    have h7 : (2.718 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h8 : (12.1 : ℝ) ≤ exp 2.5 := by
      by_contra h; push Not at h
      have := pow_lt_pow_left₀ h (exp_pos _).le (two_ne_zero); rw [h6] at this; norm_num at h7 this; linarith
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; refine le_trans ?_ h8; norm_num
  have k := k0_lt; have k' := k0_gt
  have h1 : (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * 0.493))) / √0.493 ≤ (0.63663 : ℝ) ^ 5 * 0.0830 / 0.702 :=
    div_le_div₀ (by norm_num) (mul_le_mul e1 e2 (exp_pos _).le (by norm_num)) (by norm_num) s1
  have h2 := mul_le_mul k.le h1 (by positivity) (by norm_num)
  have h3 : 28.4 * 0.493 / π ^ 2 ≤ 28.4 * 0.493 / 9.8696 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  rw [Jm]; norm_num at h2 h3 ⊢; linarith

theorem six_le {v : Fin n → ℝ} {m : ℝ} (h : ∀ i, v i ^ 2 ≤ m) : ∑ i, v i ^ 6 ≤ m * ∑ i, v i ^ 4 := by
  rw [mul_sum]; refine sum_le_sum fun i _ => ?_
  calc v i ^ 6 = v i ^ 2 * v i ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h i) (by positivity)

/-- For a unit vector. -/
theorem third_unit {u : Fin n → ℝ} (hu : ∑ i, u i ^ 2 = 1) (h1 : ∀ i, u i ^ 2 ≤ 0.493) (h2 : ∑ i, u i ^ 4 ≤ 0.243) :
    (Ex fun y => |lin u y| ^ 3) ≤ k0 * (2 - 0.33 * ∑ i, u i ^ 4) := by
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h] at hu; simp at hu
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |u i|) ne
  have hp : 0 < |u i| := by
    rcases (abs_nonneg (u i)).eq_or_lt with h | h
    · have : ∀ j, u j = 0 := fun j => abs_nonpos_iff.1 ((hi j (mem_univ j)).trans h.symm.le)
      rw [sum_eq_zero fun j _ => by rw [this j]; norm_num] at hu; norm_num at hu
    · exact h
  have h := abs3 hu hp (fun j => hi j (mem_univ j)) ⟨i, rfl⟩ (M := 0.493) (by rw [sq_abs]; exact h1 i) (by norm_num)
  have k := k0_gt
  rw [div_le_iff₀ (by linarith)] at h
  refine h.trans ?_
  rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have J := Jm_le
  have B0 : 0 ≤ ∑ i, u i ^ 4 := sum_nonneg fun i _ => by positivity
  have D0 : 0 ≤ ∑ i, u i ^ 6 := sum_nonneg fun i _ => by positivity
  have D1 := six_le h1
  generalize ∑ i, u i ^ 4 = B at *
  generalize ∑ i, u i ^ 6 = D at *
  have a1 := mul_le_mul_of_nonneg_right J D0
  have a2 := mul_le_mul_of_nonneg_right h2 B0
  norm_num at a1 a2 D1 ⊢; nlinarith

theorem third_gain : ThirdGain := fun n v hv hB hs => by
  intro a
  set s := √(B4 v) with hs'
  have s0 : 0 < s := sqrt_pos.2 hB
  have s2 : s ^ 2 = B4 v := sq_sqrt hB.le
  have b1 : ∀ i, v i ^ 2 ≤ s := fun i => by
    have h : (v i ^ 2) ^ 2 ≤ s ^ 2 := by
      rw [s2, B4, ← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
    exact le_of_sq_le_sq h s0.le
  have a0 : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 2 := fun i => ⟨by simp only [a]; positivity, by simp only [a]; rw [div_le_iff₀ (by positivity)]; linarith [b1 i]⟩
  have va : ∀ i, v i ^ 2 * a i = v i ^ 4 / (2 * s) := fun i => by simp only [a]; ring
  have M1 : 1 + s ≤ MM v a := by
    have : 1 + s = ∑ i, (v i ^ 2 + 2 * (v i ^ 2 * a i)) := by
      rw [sum_add_distrib, hv, ← mul_sum, sum_congr rfl fun i _ => va i, ← sum_div]; change 1 + s = 1 + 2 * (B4 v / (2 * s)); rw [← s2]; field_simp
    rw [this]; exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (sq_nonneg (v i)) (sq_nonneg (a i))]
  have M2 : MM v a ≤ 1 + 5 / 4 * s := by
    have : 1 + 5 / 4 * s = ∑ i, (v i ^ 2 + 5 / 2 * (v i ^ 2 * a i)) := by
      rw [sum_add_distrib, hv, ← mul_sum, sum_congr rfl fun i _ => va i, ← sum_div]; change 1 + 5 / 4 * s = 1 + 5 / 2 * (B4 v / (2 * s)); rw [← s2]; field_simp; ring
    rw [this]; exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (v i)) (a0 i).1) (sub_nonneg.2 (a0 i).2)]
  have M0 : 0 < MM v a := by linarith
  set N := √(MM v a) with hN
  have N0 : 0 < N := sqrt_pos.2 M0
  have N2 : N ^ 2 = MM v a := sq_sqrt M0.le
  have N1 : N ≤ 1.162 := by rw [hN, sqrt_le_left (by norm_num)]; norm_num; linarith
  set u : Fin n → ℝ := fun i => v i * (1 + a i) / N with hu
  have a4 : ∀ i, (1 + a i) ^ 2 ≤ 9 / 4 := fun i => by nlinarith [(a0 i).1, (a0 i).2]
  have u1 : ∑ i, u i ^ 2 = 1 := by
    have : ∑ i, u i ^ 2 = MM v a / N ^ 2 := by rw [MM, sum_div]; exact sum_congr rfl fun i _ => by simp only [hu]; ring
    rw [this, N2, div_self M0.ne']
  have e4 : ∑ i, u i ^ 4 = (∑ i, v i ^ 4 * (1 + a i) ^ 4) / N ^ 4 := by rw [sum_div]; exact sum_congr rfl fun i _ => by simp only [hu]; ring
  have Q0 : 0 ≤ ∑ i, v i ^ 4 * (1 + a i) ^ 4 := sum_nonneg fun i _ => by positivity
  have h := third_unit u1 (fun i => by
    have : u i ^ 2 = v i ^ 2 * (1 + a i) ^ 2 / MM v a := by simp only [hu]; rw [← N2]; ring
    rw [this, div_le_iff₀ M0]
    have := mul_le_mul (b1 i) (a4 i) (sq_nonneg _) s0.le
    norm_num at hs ⊢; linarith) (by
    rw [e4, show N ^ 4 = MM v a ^ 2 by rw [← N2]; ring, div_le_iff₀ (by positivity)]
    have h1 : ∑ i, v i ^ 4 * (1 + a i) ^ 4 ≤ 81 / 16 * s ^ 2 := by
      rw [s2, B4, mul_sum]; refine sum_le_sum fun i _ => ?_
      have := mul_le_mul (a4 i) (a4 i) (sq_nonneg _) (by norm_num)
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ v i ^ 4 by positivity)
      linarith [show v i ^ 4 * ((1 + a i) ^ 2 * (1 + a i) ^ 2) = v i ^ 4 * (1 + a i) ^ 4 by ring]
    have h2 : (1 + s) ^ 2 ≤ MM v a ^ 2 := pow_le_pow_left₀ (by positivity) M1 2
    norm_num at hs ⊢; nlinarith)
  have e : (Ex fun y => |lin (fun i => v i * (1 + a i)) y| ^ 3) = N ^ 3 * Ex fun y => |lin u y| ^ 3 := by
    rw [← Ex_mul_left]; refine Ex_congr fun y => ?_
    have : lin (fun i => v i * (1 + a i)) y = N * lin u y := by
      rw [lin, lin, mul_sum]; exact sum_congr rfl fun i _ => by simp only [hu]; field_simp
    rw [this, abs_mul, abs_of_pos N0]; ring
  change (Ex fun y => |lin (fun i => v i * (1 + a i)) y| ^ 3) ≤ _
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have k := k0_gt
  have e5 : N ^ 3 * (k0 * (2 - 0.33 * ∑ i, u i ^ 4)) = k0 * (2 * N ^ 3 - 0.33 * (∑ i, v i ^ 4 * (1 + a i) ^ 4) / N) := by rw [e4]; field_simp
  rw [e5]; refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by linarith)
  rw [le_div_iff₀ N0]; nlinarith
end
end Every.Tilt
