import Below.Small.ScalD

/-! # The collisions, the higher corrections and the first degree summed over the levels; the scalar part -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure Every.Band.Copy
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem sum3 {N : ℕ} (hs : 0 < s) : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * er3 s (M - 2) ≤ 2 / π * s ^ 3 / 6 * (0.7902 + 1.681 * s) := by
  have e : ∀ M ∈ Ico 3 N, (1 / 4) ^ M * er3 s (M - 2) = (fun l : ℕ => 2 / π * s ^ 3 / 6 * (gl l * ((2 * l + 1) ^ 2 * (2 * l)) + s / 2 * (gl l * ((2 * l + 1) ^ 2 * (2 * l) * (2 * l - 1))))) (M - 1) := fun M hM => by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by have := (mem_Ico.1 hM).1; omega⟩
    have d := (dbl_pos (m + 1)).ne'
    have g := gl_eq (m + 1)
    have r : (1 / 4) ^ (m + 2) * Rm (m + 2) (m + 1) = 1 / 4 * (2 / π * gl (m + 1)) * (2 * m + 3) := by
      rw [← g, Rm, dbl, pow_succ]; push_cast; field_simp; ring
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
    rw [er3]; push_cast
    linear_combination (2 / 3 * (2 * (m : ℝ) + 3) * s ^ 2 * ((2 * m + 2) * s + (2 * m + 2) * (2 * m + 1) / 2 * s ^ 2)) * r
  rw [sum_congr rfl e]
  have e2 : ∑ M ∈ Ico 3 N, (fun l : ℕ => 2 / π * s ^ 3 / 6 * (gl l * ((2 * l + 1) ^ 2 * (2 * l)) + s / 2 * (gl l * ((2 * l + 1) ^ 2 * (2 * l) * (2 * l - 1))))) (M - 1) =
      ∑ l ∈ Ico 2 (N - 1), 2 / π * s ^ 3 / 6 * (gl l * ((2 * l + 1) ^ 2 * (2 * l)) + s / 2 * (gl l * ((2 * l + 1) ^ 2 * (2 * l) * (2 * l - 1)))) := by
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show N - 1 - 2 = N - 3 by omega]
    exact sum_congr rfl fun i _ => by rw [show 3 + i - 1 = 2 + i by omega]
  rw [e2, ← mul_sum, sum_add_distrib, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left (num2' (N - 1)) (show 0 ≤ s / 2 by positivity)
  linarith [num1' (N - 1)]

theorem sum4 {N : ℕ} (hs : 0 < s) (hN : 2 * N * s ≤ 0.4) : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * er4 s (M - 2) ≤ 2 / π * s ^ 3 * 0.2995 := by
  have e : ∀ M ∈ Ico 3 N, (1 / 4) ^ M * er4 s (M - 2) = ∑ l ∈ range N, if l + 3 ≤ M then 2 * ((1 / 4) ^ M * (Rm M l * (0.4 * s ^ (M - l)))) else 0 := fun M hM => by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by have := (mem_Ico.1 hM).1; omega⟩
    have hM2 := (mem_Ico.1 hM).2
    rw [Nat.add_sub_cancel, er4, ← sum_filter]
    have : (range N).filter (fun l => l + 3 ≤ m + 2) = range m := by ext l; simp only [mem_filter, mem_range]; omega
    rw [this, mul_left_comm, mul_sum, mul_sum]
  rw [sum_congr rfl e, sum_comm]
  have b : ∀ l ∈ range N, ∑ M ∈ Ico 3 N, (if l + 3 ≤ M then 2 * ((1 / 4) ^ M * (Rm M l * (0.4 * s ^ (M - l)))) else 0) ≤
      2 / π * s ^ 3 * (0.8 / 64 / 0.9) * (gl l * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5))) := fun l _ => by
    rw [← sum_filter]
    have : (Ico 3 N).filter (fun M => l + 3 ≤ M) = Ico (l + 3) N := by ext M; simp only [mem_filter, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range]
    have c : ∀ i ∈ range (N - (l + 3)), 2 * ((1 / 4) ^ (l + 3 + i) * (Rm (l + 3 + i) l * (0.4 * s ^ (l + 3 + i - l)))) ≤
        2 / π * s ^ 3 * (0.8 / 64) * (gl l * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5))) * (1 / 10) ^ i := fun i hi => by
      have hi' : l + 3 + i ≤ N := by have := mem_range.1 hi; omega
      have r := dbl_ratio (σ := 2 * N) (l + 3) i (by exact_mod_cast (by omega : 2 * (l + 3 + i) ≤ 2 * N))
      have d3 : dbl (l + 3) = (2 * l + 1) * (2 * l + 3) * (2 * l + 5) * dbl l := by rw [dbl, dbl, dbl]; push_cast; ring
      rw [d3] at r
      have d0 := dbl_pos l
      have g := gl_eq l
      have r2 : dbl (l + 3 + i) / dbl l ≤ (2 * N) ^ i * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5)) := by rw [div_le_iff₀ d0]; linarith
      have a0 := aj_nonneg (2 * l + 1)
      have g0 := gl_pos l
      rw [show l + 3 + i - l = 3 + i by omega, Rm]
      have w : 2 * (N : ℝ) * s / 4 ≤ 1 / 10 := by linarith
      have w2 := pow_le_pow_left₀ (show 0 ≤ 2 * (N : ℝ) * s / 4 by positivity) w i
      have w3 : (2 * (N : ℝ) * s / 4) ^ i = (2 * N) ^ i * ((1 / 4) ^ i * s ^ i) := by rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc _ = 0.8 / 64 * s ^ 3 * ((1 / 4) ^ l * aj (2 * l + 1)) * ((1 / 4) ^ i * s ^ i * (dbl (l + 3 + i) / dbl l)) := by
            rw [pow_add (1 / 4 : ℝ), pow_add (1 / 4 : ℝ), pow_add s]; ring
        _ ≤ 0.8 / 64 * s ^ 3 * ((1 / 4) ^ l * aj (2 * l + 1)) * ((1 / 4) ^ i * s ^ i * ((2 * N) ^ i * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5)))) := by gcongr
        _ = 2 / π * s ^ 3 * (0.8 / 64) * (gl l * ((2 * l + 1) * (2 * l + 3) * (2 * l + 5))) * (2 * N * s / 4) ^ i := by
            rw [g, w3]; generalize (2 * (N : ℝ)) ^ i = A; generalize (1 / 4 : ℝ) ^ i = A'; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left w2 (by positivity)
    refine (sum_le_sum c).trans ?_
    rw [← mul_sum]
    have q := sum_geo (u := fun i => (1 / 10 : ℝ) ^ i) (r := 1 / 10) (fun i => by positivity) (by norm_num) (by norm_num) (fun i => by rw [pow_succ]; linarith) (N - (l + 3))
    refine (mul_le_mul_of_nonneg_left q (by have := gl_pos l; positivity)).trans (le_of_eq ?_)
    norm_num; ring
  refine (sum_le_sum b).trans ?_
  rw [← mul_sum]
  have c0 : 0 ≤ 2 / π * s ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left (num3 N) (show 0 ≤ 2 / π * s ^ 3 * (0.8 / 64 / 0.9) by positivity)
  refine this.trans ?_
  norm_num; linarith

theorem sum5 {N : ℕ} (hN3 : 3 ≤ N) (hs : 0 < s) (s1 : s ≤ 0.02) (hN : 2 * N * s ≤ 0.4) : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * (Wm M 0 + dbl M * (0.4 * s ^ M)) ≤ 0.0065 := by
  simp only [mul_add]; rw [sum_add_distrib]
  have a := phi0 hN3
  have b : ∑ M ∈ Ico 3 N, (1 / 4) ^ M * (dbl M * (0.4 * s ^ M)) ≤ 0.00001 := by
    rw [sum_Ico_eq_sum_range]
    have c : ∀ i ∈ range (N - 3), (1 / 4) ^ (3 + i) * (dbl (3 + i) * (0.4 * s ^ (3 + i))) ≤ 0.000001 * (1 / 10) ^ i := fun i hi => by
      have hi' : 3 + i ≤ N := by have := mem_range.1 hi; omega
      have r := dbl_ratio (σ := 2 * N) 3 i (by exact_mod_cast (by omega : 2 * (3 + i) ≤ 2 * N))
      have d3 : dbl 3 = 15 := by norm_num [dbl]
      rw [d3] at r
      have w : 2 * (N : ℝ) * s / 4 ≤ 1 / 10 := by linarith
      have w2 := pow_le_pow_left₀ (show 0 ≤ 2 * (N : ℝ) * s / 4 by positivity) w i
      have w3 : (2 * (N : ℝ) * s / 4) ^ i = (2 * N) ^ i * ((1 / 4) ^ i * s ^ i) := by rw [← mul_pow, ← mul_pow]; congr 1; ring
      have s3 : s ^ 3 ≤ 0.02 ^ 3 := pow_le_pow_left₀ hs.le s1 3
      calc (1 / 4) ^ (3 + i) * (dbl (3 + i) * (0.4 * s ^ (3 + i))) ≤ (1 / 4) ^ (3 + i) * ((2 * N) ^ i * 15 * (0.4 * s ^ (3 + i))) := by gcongr
        _ = 6 / 64 * s ^ 3 * (2 * N * s / 4) ^ i := by rw [pow_add, pow_add s, w3]; generalize (2 * (N : ℝ)) ^ i = A; generalize (1 / 4 : ℝ) ^ i = A'; ring
        _ ≤ 6 / 64 * 0.02 ^ 3 * (1 / 10) ^ i := mul_le_mul (mul_le_mul_of_nonneg_left s3 (by norm_num)) w2 (by positivity) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine (sum_le_sum c).trans ?_
    rw [← mul_sum]
    have q := sum_geo (u := fun i => (1 / 10 : ℝ) ^ i) (r := 1 / 10) (fun i => by positivity) (by norm_num) (by norm_num) (fun i => by rw [pow_succ]; linarith) (N - 3)
    norm_num at q ⊢; linarith
  linarith

/-- The scalar part of all the levels `7 ≤ 2 M + 1 < 2 N`; `θ` between zero and one. -/
theorem scalar_part {f : Cube n → ℝ} {x : ℝ} (H : Setup f v s x) {N : ℕ} (hN3 : 3 ≤ N) (hN : 2 * N * s ≤ 0.4) {θ : ℕ → ℝ} (h0 : ∀ M ∈ Ico 3 N, 0 ≤ θ M) (h1 : ∀ M ∈ Ico 3 N, θ M ≤ 1)
    {α d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 0.06) (hα : AM f v 1 ≤ α) (hh : ∀ h, 3 ≤ h → AM f v h ≤ 2 * (d ^ (2 * h + 1) * dbl (h + 1))) :
    ∑ M ∈ Ico 3 N, (1 / 4) ^ M * θ M * (scal f v (2 * M + 1) - aj (2 * M + 1)) ≤
      2 / π * s ^ 3 * (0.66 + 0.2802 * s) + 2 * k0 * (0.0412 / 6 * α + 0.09 * d ^ 7) + 2 * k0 * (x - k0) * 0.0065 := by
  have k00 : 0 < k0 := by unfold k0; positivity
  have hs := H.pos
  have E : ∀ M ∈ Ico 3 N, (1 / 4) ^ M * θ M * (scal f v (2 * M + 1) - aj (2 * M + 1)) ≤
      (1 / 4) ^ M * er1 s M + (1 / 4) ^ M * er2 f v M + (1 / 4) ^ M * er3 s (M - 2) + (1 / 4) ^ M * er4 s (M - 2) + 2 * k0 * (x - k0) * ((1 / 4) ^ M * (Wm M 0 + dbl M * (0.4 * s ^ M))) := fun M hM => by
    obtain ⟨M3, MN⟩ := mem_Ico.1 hM
    obtain ⟨m, hm⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
    have l := lev_le H (m := m) (by
      have : (2 * m + 5 : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : 2 * m + 5 ≤ 2 * N)
      nlinarith)
    have t0 := h0 M hM
    have t1 := h1 M hM
    have p1 : 0 ≤ er1 s M := by unfold er1; exact mul_nonneg (by positivity) (sum_nonneg fun h _ => div_nonneg (Wm_pos M h).le (dbl_pos _).le)
    have p2 : 0 ≤ er2 f v M := by unfold er2; exact mul_nonneg (by positivity) (sum_nonneg fun h _ => mul_nonneg (div_nonneg (Wm_pos M h).le (by positivity)) (H.AM_nonneg h))
    have p3 : 0 ≤ er3 s m := by unfold er3; have := Rm_nonneg (m + 2) (m + 1); positivity
    have p4 : 0 ≤ er4 s m := by unfold er4; exact mul_nonneg (by norm_num) (sum_nonneg fun l _ => mul_nonneg (Rm_nonneg _ _) (by positivity))
    have p5 : 0 ≤ 2 * k0 * (x - k0) * (Wm M 0 + dbl M * (0.4 * s ^ M)) := by
      have := sub_nonneg.2 H.low; have := Wm_pos M 0; have := dbl_pos M; positivity
    rw [show M - 2 = m by omega]
    subst hm
    calc _ = (1 / 4) ^ (m + 2) * (θ (m + 2) * (scal f v (2 * (m + 2) + 1) - aj (2 * (m + 2) + 1))) := by ring
      _ ≤ (1 / 4) ^ (m + 2) * (θ (m + 2) * (er1 s (m + 2) + er2 f v (m + 2) + er3 s m + er4 s m + 2 * k0 * (x - k0) * (Wm (m + 2) 0 + dbl (m + 2) * (0.4 * s ^ (m + 2))))) := by gcongr
      _ ≤ (1 / 4) ^ (m + 2) * (1 * (er1 s (m + 2) + er2 f v (m + 2) + er3 s m + er4 s m + 2 * k0 * (x - k0) * (Wm (m + 2) 0 + dbl (m + 2) * (0.4 * s ^ (m + 2))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t1 (by linarith)) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum E).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have a1 := sum1 hN3 hs
  have a2 := sum2 H hN3 hd hd1 hα hh
  have a3 := sum3 (N := N) hs
  have a4 := sum4 hs hN
  have a5 := mul_le_mul_of_nonneg_left (sum5 hN3 hs H.le hN) (show 0 ≤ 2 * k0 * (x - k0) by have := sub_nonneg.2 H.low; positivity)
  have c0 : 0 ≤ 2 / π * s ^ 3 := by positivity
  have c1 : 0 ≤ 2 / π * s ^ 3 * s := by positivity
  linarith

end
end Every.Band.Small
