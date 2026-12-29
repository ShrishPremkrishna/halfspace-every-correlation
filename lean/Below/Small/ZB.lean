import Below.Small.Brak
import Below.Small.ScalA
import Below.One.Interfaces

/-! # The linear terms `z_S` of the levels above `|S| = 2 l + 1` -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem sum_JJ (N : ℕ) (F : ℕ → ℝ) : ∑ j ∈ One.JJ N, F j = ∑ M ∈ Ico 3 N, F (2 * M + 1) := by
  symm
  refine sum_nbij (fun M => 2 * M + 1) (fun M hM => ?_) (fun a _ b _ h => by simpa using h) (fun j hj => ?_) fun _ _ => rfl
  · have := mem_Ico.1 hM
    simp only [One.JJ, mem_filter, mem_range]; exact ⟨by omega, ⟨M, rfl⟩, by omega⟩
  · simp only [One.JJ, coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨h1, ⟨c, rfl⟩, h3⟩ := hj
    exact ⟨c, by simp only [coe_Ico, Set.mem_Ico]; omega, rfl⟩

/-- `z_S` at `t = 1/2`. -/
abbrev zz (v : Fin n → ℝ) (N : ℕ) (θ : ℕ → ℝ) (S : Finset (Fin n)) : ℝ := zS v (One.JJ N) (fun j => (1 / 2) ^ (j - 1) * θ j) (fun k => (1 / 2) ^ (k - 1)) S

theorem zz_eq (N : ℕ) (θ : ℕ → ℝ) {l : ℕ} {S : Finset (Fin n)} (hS : S.card = 2 * l + 1) :
    zz v N θ S = ∑ M ∈ (Ico 3 N).filter (fun M => l < M), (1 / 4) ^ (M - l) * θ (2 * M + 1) * (dbl M / dbl l) * PowerSeries.coeff (M - l) (Cs v S) := by
  have e : ∀ (F : ℕ → ℝ), ∑ j ∈ (One.JJ N).filter (fun j => S.card < j), F j = ∑ M ∈ (Ico 3 N).filter (fun M => l < M), F (2 * M + 1) := fun F => by
    rw [sum_filter, sum_JJ, sum_filter]; refine sum_congr rfl fun M _ => ?_
    rw [hS]; congr 1; exact propext (by omega)
  rw [zz, zS, e]
  refine sum_congr rfl fun M hM => ?_
  have hl := (mem_filter.1 hM).2
  have h4 : ∀ k, (1 / 2 : ℝ) ^ (2 * k + 1 - 1) = (1 / 4) ^ k := fun k => by rw [Nat.add_sub_cancel, pow_mul]; norm_num
  rw [hS, h4, h4, show 2 * M + 1 - 2 = 2 * M - 1 by omega, show 2 * l + 1 - 2 = 2 * l - 1 by omega, show (2 * M + 1 - (2 * l + 1)) / 2 = M - l by omega, dbl_nat, dbl_nat,
    show (1 / 4 : ℝ) ^ M = (1 / 4) ^ l * (1 / 4) ^ (M - l) by rw [← pow_add]; congr 1; omega]
  field_simp

/-- `|z_S| ≤ 1_{k ≥ 5} k a / 12 + k (k+2) s² Y / 14.4`. -/
theorem zz_le (hs : 0 < s) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) {N : ℕ} (hN : 2 * N * s ≤ 0.4) {θ : ℕ → ℝ} (h0 : ∀ j ∈ One.JJ N, 0 ≤ θ j) (h1 : ∀ j ∈ One.JJ N, θ j ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) {S : Finset (Fin n)} (hS : S.card = 2 * l + 1) :
    |zz v N θ S| ≤ (if 2 ≤ l then (2 * l + 1) / 12 * aS v S else 0) + (2 * l + 1) * (2 * l + 3) / 14.4 * s ^ 2 * YS v s S := by
  have Y0 := YS_nonneg (v := v) hs S
  have a0 := aS_nonneg v S
  have d0 := dbl_pos l
  rw [zz_eq N θ hS]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ M ∈ (Ico 3 N).filter (fun M => l < M), |(1 / 4) ^ (M - l) * θ (2 * M + 1) * (dbl M / dbl l) * PowerSeries.coeff (M - l) (Cs v S)| ≤
      (if M = l + 1 then (if 2 ≤ l then (2 * l + 1) / 12 * aS v S else 0) else 0) + (if l + 2 ≤ M then (2 * l + 1) * (2 * l + 3) / 16 * s ^ 2 * YS v s S * (1 / 10) ^ (M - (l + 2)) else 0) := fun M hM => by
    obtain ⟨hM1, hM2⟩ := mem_filter.1 hM
    obtain ⟨hM3, hM4⟩ := mem_Ico.1 hM1
    have hJ : 2 * M + 1 ∈ One.JJ N := by simp only [One.JJ, mem_filter, mem_range]; exact ⟨by omega, ⟨M, rfl⟩, by omega⟩
    have t0 := h0 _ hJ
    have t1 := h1 _ hJ
    have d1 := dbl_pos M
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ (M - l) * θ (2 * M + 1) * (dbl M / dbl l))]
    have r1 : (1 / 4 : ℝ) ^ (M - l) * θ (2 * M + 1) * (dbl M / dbl l) ≤ (1 / 4) ^ (M - l) * 1 * (dbl M / dbl l) := by gcongr
    refine (mul_le_mul_of_nonneg_right r1 (abs_nonneg _)).trans ?_
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · rw [ite_eq_right (by omega), zero_add, ite_eq_left (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, M = l + 2 + i := ⟨M - (l + 2), by omega⟩
      have r := dbl_ratio (σ := 2 * N) (l + 2) i (by exact_mod_cast (by omega : 2 * (l + 2 + i) ≤ 2 * N))
      have d3 : dbl (l + 2) = (2 * l + 1) * (2 * l + 3) * dbl l := by rw [dbl, dbl]; push_cast; ring
      rw [d3] at r
      have r2 : dbl (l + 2 + i) / dbl l ≤ (2 * N) ^ i * ((2 * l + 1) * (2 * l + 3)) := by rw [div_le_iff₀ d0]; linarith
      have c := cS_le hs hB hvs S (h := l + 2 + i - l) (by omega)
      rw [show l + 2 + i - l = 2 + i by omega] at c ⊢
      rw [show l + 2 + i - (l + 2) = i by omega]
      have w : 2 * (N : ℝ) * s / 4 ≤ 1 / 10 := by linarith
      have w2 := pow_le_pow_left₀ (show 0 ≤ 2 * (N : ℝ) * s / 4 by positivity) w i
      have w3 : (2 * (N : ℝ) * s / 4) ^ i = (2 * N) ^ i * ((1 / 4) ^ i * s ^ i) := by rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc _ ≤ (1 / 4) ^ (2 + i) * 1 * ((2 * N) ^ i * ((2 * l + 1) * (2 * l + 3))) * (s ^ (2 + i) * YS v s S) := by unfold YS at Y0 ⊢; gcongr
        _ = (2 * l + 1) * (2 * l + 3) / 16 * s ^ 2 * YS v s S * (2 * N * s / 4) ^ i := by
            rw [w3, pow_add, pow_add]; generalize (2 * (N : ℝ)) ^ i = A; generalize (1 / 4 : ℝ) ^ i = A'; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left w2 (by positivity)
    · have hM5 : M = l + 1 := by omega
      subst hM5
      rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), add_zero, Nat.add_sub_cancel_left, (cS012 v S).2.1, abs_of_nonneg (by positivity), dbl]
      refine le_of_eq ?_; field_simp; ring
  refine (sum_le_sum b).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_ite_eq']
    have : 0 ≤ (if 2 ≤ l then (2 * l + 1) / 12 * aS v S else 0) := by split_ifs <;> positivity
    split_ifs at this ⊢ <;> first | exact le_rfl | exact this
  · rw [← sum_filter, filter_filter]
    have e : (Ico 3 N).filter (fun M => l < M ∧ l + 2 ≤ M) = Ico (l + 2) N := by ext M; simp only [mem_filter, mem_Ico]; omega
    rw [e, ← mul_sum, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have q := sum_geo (u := fun i => (1 / 10 : ℝ) ^ i) (r := 1 / 10) (fun i => by positivity) (by norm_num) (by norm_num) (fun i => by rw [pow_succ]; linarith) (N - (l + 2))
    refine (mul_le_mul_of_nonneg_left q (by positivity)).trans (le_of_eq ?_)
    norm_num; ring

end
end Every.Band.Small
