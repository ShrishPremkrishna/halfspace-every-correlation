import Below.One.Normal
import Below.Small.Dis

/-! # The disagreement in the finite interval

Up to `|U| = 3.4` the nonlinear part of `Φ_j` against the sign is at most `L |U|`; beyond it `|U| ≤ |W|`, `|W| < .49`, and the moment of order 48 pays for all. -/
namespace Every.Band.Price
open Real Finset Noise Every.Erasure Every.Band.Small Every.One
open scoped Nat
noncomputable section
variable {n : ℕ}

/-- One point: `A ≤ 2` the disagreement, `u = |U|`, `y = |W|`. -/
theorem dis_pt {m : ℕ} (hm : m ≤ 23) {w : ℕ → ℝ} (w0 : ∀ h, 0 ≤ w h) {L C : ℝ} (L0 : 0 ≤ L)
    (hg : ∀ z : ℝ, 0 ≤ z → z ≤ 11.56 → -2 * ∑ h ∈ Icc 1 m, (-1) ^ h * w h * z ^ h ≤ L)
    (hC : ∑ h ∈ Icc 1 m, 4 * w h * 3.4 ^ (2 * h + 1) ≤ C) {A u y : ℝ} (A0 : 0 ≤ A) (A2 : A ≤ 2) (u0 : 0 ≤ u) (hu : 0 < A → u ≤ y) :
    -2 * ∑ h ∈ Icc 1 m, (-1) ^ h * w h * (A * u ^ (2 * h + 1)) ≤ L * (A * u) + C * (y / 3.4) ^ 48 := by
  have C0 : 0 ≤ C := (sum_nonneg fun h _ => by have := w0 h; positivity).trans hC
  rcases A0.eq_or_lt with c | c
  · rw [← c]; simp only [zero_mul, mul_zero, sum_const_zero, zero_add]; positivity
  have uy := hu c
  rcases le_or_gt u 3.4 with b | b
  · have h1 := mul_le_mul_of_nonneg_left (hg (u ^ 2) (sq_nonneg u) (by nlinarith)) (mul_nonneg A0 u0)
    have e : A * u * (-2 * ∑ h ∈ Icc 1 m, (-1) ^ h * w h * (u ^ 2) ^ h) = -2 * ∑ h ∈ Icc 1 m, (-1) ^ h * w h * (A * u ^ (2 * h + 1)) := by
      rw [mul_left_comm, mul_sum]; congr 1
      exact sum_congr rfl fun h _ => by rw [← pow_mul, pow_succ]; ring
    rw [← e]
    have : 0 ≤ C * (y / 3.4) ^ 48 := by positivity
    linarith
  · have y1 : 1 ≤ y / 3.4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : -2 * ∑ h ∈ Icc 1 m, (-1) ^ h * w h * (A * u ^ (2 * h + 1)) ≤ ∑ h ∈ Icc 1 m, 4 * w h * 3.4 ^ (2 * h + 1) * (y / 3.4) ^ 48 := by
      rw [mul_sum]
      refine sum_le_sum fun h hh => ?_
      have hm2 := (mem_Icc.1 hh).2
      have w1 := w0 h
      have p1 : u ^ (2 * h + 1) ≤ 3.4 ^ (2 * h + 1) * (y / 3.4) ^ 48 := by
        calc u ^ (2 * h + 1) ≤ y ^ (2 * h + 1) := pow_le_pow_left₀ u0 uy _
          _ = 3.4 ^ (2 * h + 1) * (y / 3.4) ^ (2 * h + 1) := by rw [← mul_pow]; congr 1; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 (by omega)) (by positivity)
      have p2 : A * u ^ (2 * h + 1) ≤ 2 * (3.4 ^ (2 * h + 1) * (y / 3.4) ^ 48) := mul_le_mul A2 p1 (by positivity) (by norm_num)
      have p3 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 2 * w h by positivity)
      have p4 : 0 ≤ w h * (A * u ^ (2 * h + 1)) := by positivity
      rcases neg_one_pow_eq_or ℝ h with e | e <;> rw [e] <;> linarith
    rw [← sum_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (y / 3.4) ^ 48 by positivity)
    have : 0 ≤ L * (A * u) := by positivity
    linarith

theorem dis_gen (a : Fin n → ℝ) (ha : Strict a) (hk : k0 ≤ nx a) (s1 : √(BB a) ≤ 0.13) (hE : (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a)
    {m : ℕ} (hm : m ≤ 23) {L C : ℝ} (L0 : 0 ≤ L)
    (hg : ∀ z : ℝ, 0 ≤ z → z ≤ 11.56 → -2 * ∑ h ∈ Icc 1 m, (-1) ^ h * (Wm m h / ((2 * h + 1)! : ℝ)) * z ^ h ≤ L)
    (hC : ∑ h ∈ Icc 1 m, 4 * (Wm m h / ((2 * h + 1)! : ℝ)) * 3.4 ^ (2 * h + 1) ≤ C) :
    -2 * k0 * ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * AM (sgn a) (dir a) h ≤ k0 * (L * (0.27 * BB a) + C * (dbl 24 * (0.49 / 3.4) ^ 48)) := by
  have k00 : 0 < k0 := by unfold k0; positivity
  have x0 : 0 < nx a := k00.trans_le hk
  have C0 : 0 ≤ C := (sum_nonneg fun h _ => by have := Wm_pos m h; positivity).trans hC
  obtain ⟨α, hα⟩ := normal n a ha x0
  have g49 := (normal_far n a α hα hk).2.2 s1 hE
  obtain ⟨d1, d2⟩ := disagree n a α hα x0
  set w : Fin n → ℝ := fun i => α i - dir a i with hw
  have ww : dot w w ≤ 0.49 ^ 2 := by
    have e : dot w w = gapv a α ^ 2 := by rw [gapv_sq]; exact sum_congr rfl fun i _ => by rw [hw]; ring
    rw [e]; exact pow_le_pow_left₀ (gapv_nonneg a α) g49.le 2
  have w0 : 0 ≤ dot w w := sum_nonneg fun i _ => mul_self_nonneg _
  have M : (Ex fun x => (|lin w x| / 3.4) ^ 48) ≤ dbl 24 * (0.49 / 3.4) ^ 48 := by
    have h1 := (even_mom w 24).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 ww 24) (dbl_pos 24).le)
    have e : (fun x : Cube n => (|lin w x| / 3.4) ^ 48) = fun x => (1 / 3.4) ^ 48 * lin w x ^ (2 * 24) := by
      funext x; rw [div_pow, Even.pow_abs (by decide)]; ring
    rw [e, Ex_mul_left]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [div_pow 0.49 3.4, ← pow_mul]; ring
  have P : (Ex fun x => -2 * ∑ h ∈ Icc 1 m, (-1) ^ h * (Wm m h / ((2 * h + 1)! : ℝ)) * (Af (sgn a) (dir a) x * |lin (dir a) x| ^ (2 * h + 1))) ≤
      Ex fun x => L * (Af (sgn a) (dir a) x * |lin (dir a) x|) + C * (|lin w x| / 3.4) ^ 48 :=
    Ex_mono fun x => dis_pt hm (fun h => by have := Wm_pos m h; positivity) L0 hg hC (d2 x).1 (d2 x).2.1 (abs_nonneg _) (d2 x).2.2
  rw [Ex_add, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_sum] at P
  have e2 : ∑ h ∈ Icc 1 m, (Ex fun x => (-1) ^ h * (Wm m h / ((2 * h + 1)! : ℝ)) * (Af (sgn a) (dir a) x * |lin (dir a) x| ^ (2 * h + 1))) =
      ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * AM (sgn a) (dir a) h := sum_congr rfl fun h _ => by rw [Ex_mul_left, AM]; ring
  rw [e2] at P
  have D : (Ex fun x => Af (sgn a) (dir a) x * |lin (dir a) x|) ≤ 0.27 * BB a := by
    have : (Ex fun x => Af (sgn a) (dir a) x * |lin (dir a) x|) = (Ex fun x => |lin (dir a) x|) - nx a := d1
    rw [this]; linarith
  have h1 := mul_le_mul_of_nonneg_left D L0
  have h2 := mul_le_mul_of_nonneg_left M C0
  have h3 := mul_le_mul_of_nonneg_left (P.trans (add_le_add h1 h2)) k00.le
  refine (le_of_eq ?_).trans h3; ring

theorem k0_le : k0 ≤ 0.7979 := by
  rw [k0]; exact (sqrt_le_left (by norm_num)).2 (by rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d4])

/-- The end: numbers. -/
theorem dis_num {L C c B X : ℝ} (hB : 0.0004 ≤ B) (L0 : 0 ≤ L) (C0 : 0 ≤ C) (h : X ≤ k0 * (L * (0.27 * B) + C * (dbl 24 * (0.49 / 3.4) ^ 48)))
    (hc : 0.7979 * (L * 0.27 + C * 0.000000125) ≤ c) : X ≤ c * B := by
  have e : dbl 24 * (0.49 / 3.4) ^ 48 ≤ 0.00000000005 := by norm_num [dbl]
  have p : 0 ≤ dbl 24 * (0.49 / 3.4) ^ 48 := mul_nonneg (dbl_pos 24).le (by positivity)
  have h1 : C * (dbl 24 * (0.49 / 3.4) ^ 48) ≤ C * (0.000000125 * B) := mul_le_mul_of_nonneg_left (e.trans (by linarith)) C0
  have B0 : 0 ≤ B := by linarith
  calc X ≤ k0 * (L * (0.27 * B) + C * (0.000000125 * B)) := h.trans (mul_le_mul_of_nonneg_left (by linarith) (by unfold k0; positivity))
    _ ≤ 0.7979 * (L * (0.27 * B) + C * (0.000000125 * B)) := mul_le_mul_of_nonneg_right k0_le (by positivity)
    _ = 0.7979 * (L * 0.27 + C * 0.000000125) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc B0

theorem BB_ge {a : Fin n → ℝ} (s0 : 0.02 ≤ √(BB a)) : 0.0004 ≤ BB a := by
  have := (le_sqrt' (by norm_num)).1 s0; norm_num at this ⊢; exact this

theorem dis3 (a : Fin n → ℝ) (ha : Strict a) (hk : k0 ≤ nx a) (s0 : 0.02 ≤ √(BB a)) (s1 : √(BB a) ≤ 0.13) (hE : (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a) :
    -2 * k0 * ∑ h ∈ Icc 1 3, (-1) ^ h * Wm 3 h / ((2 * h + 1)! : ℝ) * AM (sgn a) (dir a) h ≤ 0.1973 * BB a := by
  refine dis_num (BB_ge s0) (L := 0.9153) (C := 300) (by norm_num) (by norm_num) (dis_gen a ha hk s1 hE (by norm_num) (by norm_num) (fun z z0 z1 => ?_) ?_) (by norm_num)
  · norm_num [sum_Icc_succ_top, Wm, dbl, Nat.factorial]
    nlinarith [mul_nonneg (sub_nonneg.2 z1) (sq_nonneg (z - 3.2583)), sq_nonneg (z - 3.2583)]
  · norm_num [sum_Icc_succ_top, Wm, dbl, Nat.factorial]

theorem dis4 (a : Fin n → ℝ) (ha : Strict a) (hk : k0 ≤ nx a) (s0 : 0.02 ≤ √(BB a)) (s1 : √(BB a) ≤ 0.13) (hE : (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a) :
    -2 * k0 * ∑ h ∈ Icc 1 4, (-1) ^ h * Wm 4 h / ((2 * h + 1)! : ℝ) * AM (sgn a) (dir a) h ≤ 0.2256 * BB a := by
  refine dis_num (BB_ge s0) (L := 1.0459) (C := 600) (by norm_num) (by norm_num) (dis_gen a ha hk s1 hE (by norm_num) (by norm_num) (fun z z0 z1 => ?_) ?_) (by norm_num)
  · norm_num [sum_Icc_succ_top, Wm, dbl, Nat.factorial]
    have q : 0 ≤ 0.0904 - 0.0553 * z + 0.0141 * z ^ 2 - 0.0005788 * z ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 z1) (sq_nonneg (z - 2.3)), sq_nonneg (z - 2.3)]
    have r : 0 ≤ (35 / 48 : ℝ) - 7 / 32 * (z + 11.56) + 1 / 48 * (z ^ 2 + 11.56 * z + 11.56 ^ 2) - 1 / 1728 * (z ^ 3 + 11.56 * z ^ 2 + 11.56 ^ 2 * z + 11.56 ^ 3) := by
      nlinarith [pow_nonneg z0 3, sq_nonneg z]
    nlinarith [mul_nonneg (sub_nonneg.2 z1) r]
  · norm_num [sum_Icc_succ_top, Wm, dbl, Nat.factorial]

theorem dis5 (a : Fin n → ℝ) (ha : Strict a) (hk : k0 ≤ nx a) (s0 : 0.02 ≤ √(BB a)) (s1 : √(BB a) ≤ 0.13) (hE : (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a) :
    -2 * k0 * ∑ h ∈ Icc 1 5, (-1) ^ h * Wm 5 h / ((2 * h + 1)! : ℝ) * AM (sgn a) (dir a) h ≤ 0.2845 * BB a := by
  refine dis_num (BB_ge s0) (L := 1.3167) (C := 1300) (by norm_num) (by norm_num) (dis_gen a ha hk s1 hE (by norm_num) (by norm_num) (fun z z0 z1 => ?_) ?_) (by norm_num)
  · norm_num [sum_Icc_succ_top, Wm, dbl, Nat.factorial]
    have q : 0 ≤ 0.1138 - 0.0612 * z + 0.0230 * z ^ 2 - 0.002057 * z ^ 3 + 0.0000473 * z ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 z1) (sq_nonneg (z - 1.8)), sq_nonneg (z * (z - 11.56)), sq_nonneg (z - 4)]
    have r : 0 ≤ (105 / 128 : ℝ) - 21 / 64 * (z + 11.56) + 3 / 64 * (z ^ 2 + 11.56 * z + 11.56 ^ 2) - 1 / 384 * (z ^ 3 + 11.56 * z ^ 2 + 11.56 ^ 2 * z + 11.56 ^ 3) +
        1 / 21120 * (z ^ 4 + 11.56 * z ^ 3 + 11.56 ^ 2 * z ^ 2 + 11.56 ^ 3 * z + 11.56 ^ 4) := by
      nlinarith [pow_nonneg z0 3, sq_nonneg z, pow_nonneg z0 4]
    nlinarith [mul_nonneg (sub_nonneg.2 z1) r]
  · norm_num [sum_Icc_succ_top, Wm, dbl, Nat.factorial]

end
end Every.Band.Price
