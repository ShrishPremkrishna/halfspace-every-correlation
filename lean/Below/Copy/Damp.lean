import Below.Copy.Square
import Wide.StarDamp

/-! # The damping of the noisy copy

`Sc (x²) = (sin x / x)²` for `x ≤ π`, zero beyond, is convex and decreasing as a function of `x²`: it is the limit of the products `Qf` of Wide/StarDamp at `4 x²`.
Jensen with the weights `b_i = v_i²`, or `b_i (1 - b_i / M)`. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure OP Wide Filter Topology
noncomputable section
variable {n : ℕ}

theorem Sc_nn (y : ℝ) : 0 ≤ Sc y := by unfold Sc; split_ifs <;> positivity

theorem Sc_lim {y : ℝ} (hy : 0 ≤ y) : Tendsto (fun N => Qf N (4 * y)) atTop (𝓝 (Sc y)) := by
  have hq := sq_sqrt hy
  obtain ⟨L, h1, h2, h3⟩ := Qf_lim (x := 2 * √y) (by positivity)
  have e : (2 * √y) ^ 2 = 4 * y := by rw [mul_pow, hq]; norm_num
  rw [e] at h1 h2 h3
  convert h1 using 2
  have e2 : 2 * (1 - cos (2 * √y)) = 4 * sin √y ^ 2 := by rw [cos_two_mul, ← sin_sq_add_cos_sq √y]; ring
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    have h4 : Tendsto (fun N => Qf N (4 * 0)) atTop (𝓝 1) := tendsto_const_nhds.congr fun N => by simp [Qf, qf]
    rw [Sc, ite_eq_left (by positivity), sqrt_zero, sinc_zero, tendsto_nhds_unique h1 h4]; norm_num
  · have hs : 0 < √y := sqrt_pos.2 h0
    rw [Sc]; split_ifs with h
    · have h5 : 2 * √y ≤ 2 * π := by have := sqrt_le_sqrt h; rw [sqrt_sq pi_pos.le] at this; linarith
      have h6 := h3 h5
      rw [e2] at h6
      rw [sinc_of_ne_zero hs.ne', div_pow, hq, div_eq_iff h0.ne']; linarith
    · push Not at h
      have h5 : ¬ 2 * √y ≤ 2 * π := fun h' => by
        have : √y ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ hs.le (by linarith) 2
        rw [hq] at this; linarith
      have h7 : Tendsto (fun N => Qf N (4 * y)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        refine (prod_eq_zero (mem_range.2 hN) ?_).symm
        rw [qf, max_eq_right]
        · simp
        · rw [sub_nonpos, ← div_eq_mul_inv, one_le_div (by positivity)]; norm_num; linarith
      exact tendsto_nhds_unique h7 h1

theorem Sc_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Sc y ≤ Sc x :=
  le_of_tendsto_of_tendsto' (Sc_lim (hx.trans h)) (Sc_lim hx) fun N => (Qf_all N).2.1 (by linarith)

/-- Jensen with any weights: `W = ∑ w_i` does not have to be one. -/
theorem Sc_jensen {ι : Type*} (s : Finset ι) {w y : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hy : ∀ i ∈ s, 0 ≤ y i) {W z : ℝ} (hW : ∑ i ∈ s, w i = W) (W0 : 0 < W)
    (hz : ∑ i ∈ s, w i * y i ≤ W * z) : W * Sc z ≤ ∑ i ∈ s, w i * Sc (y i) := by
  have z0 : 0 ≤ (∑ i ∈ s, w i * y i) / W := div_nonneg (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hy i hi)) W0.le
  have h1 : Sc z ≤ Sc ((∑ i ∈ s, w i * y i) / W) := Sc_anti z0 (by rw [div_le_iff₀ W0]; linarith)
  have h2 : W * Sc ((∑ i ∈ s, w i * y i) / W) ≤ ∑ i ∈ s, w i * Sc (y i) := by
    refine le_of_tendsto_of_tendsto' ((Sc_lim z0).const_mul W) (tendsto_finsetSum s fun i hi => (Sc_lim (hy i hi)).const_mul (w i)) fun N => ?_
    have h := (Qf_all N).1.map_sum_le (t := s) (w := fun i => w i / W) (p := fun i => 4 * y i) (fun i hi => div_nonneg (hw i hi) W0.le) (by rw [← sum_div, hW, div_self W0.ne']) (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    have e1 : ∑ i ∈ s, w i / W * (4 * y i) = 4 * ((∑ i ∈ s, w i * y i) / W) := by rw [sum_div, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e2 : W * ∑ i ∈ s, w i / W * Qf N (4 * y i) = ∑ i ∈ s, w i * Qf N (4 * y i) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by field_simp
    rw [e1] at h
    rw [← e2]; exact mul_le_mul_of_nonneg_left h W0.le
  exact (mul_le_mul_of_nonneg_left h1 W0.le).trans h2

/-- One coordinate. -/
theorem sin_sq_ge (x : ℝ) : x ^ 2 * Sc (x ^ 2) ≤ sin x ^ 2 := by
  rw [Sc]; split_ifs
  · rw [sqrt_sq_eq_abs]
    rcases eq_or_ne x 0 with h | h
    · subst h; simp
    · rw [sinc_of_ne_zero (abs_ne_zero.2 h), div_pow, sq_abs, mul_div_cancel₀ _ (by positivity)]
      rcases abs_choice x with h | h
      · rw [h]
      · rw [h, sin_neg, neg_sq]
  · rw [mul_zero]; positivity

/-- General weights `v_i² c_i` with `c_i ≤ 1`. -/
theorem mus_weight (v c : Fin n → ℝ) (c0 : ∀ i, 0 ≤ c i) (c1 : ∀ i, c i ≤ 1) {W h2 : ℝ} (hW : ∑ i, v i ^ 2 * c i = W) (W0 : 0 < W) (hh : ∑ i, v i ^ 4 * c i ≤ W * h2) (t : ℝ) :
    W * t ^ 2 * Sc (h2 * t ^ 2) ≤ mus v t := by
  have h := Sc_jensen univ (w := fun i => v i ^ 2 * c i) (y := fun i => (t * v i) ^ 2) (fun i _ => mul_nonneg (sq_nonneg _) (c0 i)) (fun i _ => sq_nonneg _) hW W0
    (z := h2 * t ^ 2) (by
      have e : ∑ i, v i ^ 2 * c i * (t * v i) ^ 2 = (∑ i, v i ^ 4 * c i) * t ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      rw [e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg t))
  have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [mul_sum] at h3
  refine (le_of_eq (by ring)).trans (h3.trans (sum_le_sum fun i _ => ?_))
  calc _ = c i * ((t * v i) ^ 2 * Sc ((t * v i) ^ 2)) := by ring
    _ ≤ c i * sin (t * v i) ^ 2 := mul_le_mul_of_nonneg_left (sin_sq_ge _) (c0 i)
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (c1 i)

/-- The first bound. -/
theorem mus_ge {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : t ^ 2 * Sc (B4 v * t ^ 2) ≤ mus v t := by
  have h := mus_weight v (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) (W := 1) (by simpa using hv) one_pos (h2 := B4 v) (by simp [B4]) t
  linarith

/-- The second bound: `M s` of the paper is `M` here, `D = ∑ v_i ^ 6`. -/
theorem mus_ge2 {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {M : ℝ} (hM : ∀ i, v i ^ 2 ≤ M) (hB : B4 v < M) (t : ℝ) :
    (1 - B4 v / M) * t ^ 2 * Sc ((B4 v * M - ∑ i, v i ^ 6) / (M - B4 v) * t ^ 2) ≤ mus v t := by
  have B0 : 0 ≤ B4 v := B4_nonneg v
  have M0 : 0 < M := by linarith
  have h1 : 0 < M - B4 v := by linarith
  have e1 : ∑ i, v i ^ 2 * (1 - v i ^ 2 / M) = 1 - B4 v / M := by
    have : ∑ i, v i ^ 2 * (1 - v i ^ 2 / M) = ∑ i, v i ^ 2 - ∑ i, v i ^ 4 / M := by rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, hv, B4, sum_div]
  have e2 : ∑ i, v i ^ 4 * (1 - v i ^ 2 / M) = B4 v - (∑ i, v i ^ 6) / M := by
    rw [B4, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  refine mus_weight v (fun i => 1 - v i ^ 2 / M) (fun i => ?_) (fun i => ?_) e1 ?_ ?_ t
  · rw [sub_nonneg, div_le_one M0]; exact hM i
  · have : 0 ≤ v i ^ 2 / M := by positivity
    linarith
  · rw [sub_pos, div_lt_one M0]; exact hB
  · rw [e2]; refine le_of_eq ?_; field_simp

/-- The second bound with `B = s²`, `D = s³ d`, and any `H² ≥ (1 - d) / (1 - s)`. -/
theorem mus_ge3 {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {s d h : ℝ} (s0 : 0 < s) (s1 : s < 1) (hB : B4 v = s ^ 2) (hD : ∑ i, v i ^ 6 = s ^ 3 * d)
    (hh : (1 - d) / (1 - s) ≤ h) (t : ℝ) : (1 - s) * t ^ 2 * Sc (h * s ^ 2 * t ^ 2) ≤ mus v t := by
  have h1 : 0 < 1 - s := by linarith
  have hM : ∀ i, v i ^ 2 ≤ s := fun i => by
    have : v i ^ 4 ≤ B4 v := single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
    rw [hB] at this
    exact le_of_sq_le_sq (by rw [← pow_mul]; exact this) s0.le
  have hd : d ≤ 1 := by
    have h2 : ∑ i, v i ^ 6 ≤ s * B4 v := by
      rw [B4, mul_sum]; exact sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_right (hM i) (show 0 ≤ v i ^ 4 by positivity)
        linarith [show v i ^ 2 * v i ^ 4 = v i ^ 6 by ring]
    rw [hD, hB] at h2
    exact le_of_mul_le_mul_left (by linarith) (pow_pos s0 3)
  have h := mus_ge2 hv hM (by rw [hB]; nlinarith) t
  have e1 : 1 - B4 v / s = 1 - s := by rw [hB]; field_simp
  have e2 : (B4 v * s - ∑ i, v i ^ 6) / (s - B4 v) = (1 - d) / (1 - s) * s ^ 2 := by
    rw [hB, hD]
    have : s - s ^ 2 ≠ 0 := by have : 0 < s * (1 - s) := by positivity
                               intro h; nlinarith
    field_simp
  rw [e1, e2] at h
  refine le_trans (mul_le_mul_of_nonneg_left (Sc_anti ?_ ?_) (by positivity)) h
  · have : 0 ≤ 1 - d := by linarith
    positivity
  · gcongr

end
end Every.Band.Copy
