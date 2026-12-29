import Below.Copy.Secant
import Band.Basic
import Band.Dual.Signed.Series

/-! # The secant for an odd function, and for a strict homogeneous sign that fails at `r` -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Dual.Sig
noncomputable section
variable {n : ℕ}

theorem lev_nn (f : Cube n → ℝ) (j : ℕ) : 0 ≤ lev f j := sum_nonneg fun _ _ => sq_nonneg _

/-- `S_z (f) / z` by the odd levels. -/
theorem stab_levels {f : Cube n → ℝ} (ho : ∀ x, f (opp x) = -f x) {z : ℝ} (hz : z ≠ 0) :
    HasSum (fun i : ℕ => lev f (2 * i + 1) * (z ^ 2) ^ i) (stab z f / z) := by
  have h : ∀ A : Finset (Fin n), HasSum (fun i : ℕ => (if A.card = 2 * i + 1 then coeff f A ^ 2 else 0) * (z ^ 2) ^ i) (z ^ A.card * coeff f A ^ 2 / z) := fun A => by
    rcases Nat.even_or_odd A.card with hA | ⟨k, hk⟩
    · rw [coeff_odd ho hA]; simp
    · have h1 := hasSum_ite_eq k (z ^ A.card * coeff f A ^ 2 / z)
      refine h1.congr_fun fun i => ?_
      by_cases h2 : i = k
      · subst h2; rw [ite_eq_left hk, ite_eq_left rfl, hk]; field_simp; ring
      · rw [ite_eq_right h2, ite_eq_right (by omega), zero_mul]
  have h3 := hasSum_sum fun A (_ : A ∈ (univ : Finset (Finset (Fin n)))) => h A
  rw [stab, sum_div]
  refine h3.congr_fun fun i => ?_
  rw [lev, sum_filter, sum_mul]

/-- The arcsine series up to `z = 1` included. -/
theorem aj_sum' {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) : HasSum (fun l : ℕ => aj (2 * l + 1) * (z ^ 2) ^ l) (G z / z) := by
  rcases h1.lt_or_eq with h | rfl
  · exact aj_sum h0 h
  simp only [one_pow, mul_one, div_one]
  have p : ∀ M : ℕ, ∑ i ∈ range M, aj (2 * i + 1) ≤ G 1 := fun M => by
    rcases M with _ | M
    · rw [range_zero, sum_empty, G_one]; exact zero_le_one
    · have h := ser_le M (t := 1) zero_le_one le_rfl
      rw [ser] at h; simpa using h
  have s := summable_of_sum_range_le (fun i => aj_nonneg (2 * i + 1)) p
  have u : ∑' i, aj (2 * i + 1) ≤ G 1 := Real.tsum_le_of_sum_range_le (fun i => aj_nonneg _) p
  have l : ∀ z ∈ Set.Ioo (0 : ℝ) 1, G z / z ≤ ∑' i, aj (2 * i + 1) := fun z hz => by
    have g := aj_sum hz.1 hz.2
    rw [← g.tsum_eq]
    exact g.summable.tsum_le_tsum (fun i => mul_le_of_le_one_right (aj_nonneg _) (pow_le_one₀ (sq_nonneg z) (pow_le_one₀ hz.1.le hz.2.le))) s
  have c : Filter.Tendsto (fun z => G z / z) (nhdsWithin 1 (Set.Iio 1)) (nhds (G 1)) := by
    have : ContinuousAt (fun z => G z / z) 1 := by
      unfold G; exact ((continuous_arcsin.continuousAt).const_mul _).div continuousAt_id one_ne_zero
    have h := this.tendsto; rw [div_one] at h; exact h.mono_left nhdsWithin_le_nhds
  have w : G 1 ≤ ∑' i, aj (2 * i + 1) := le_of_tendsto c (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz using l z hz)
  rw [← le_antisymm u w]; exact s.hasSum

/-- The interpolation for an odd `f` with both bounds of (1.1) and failure at `r`; `t = 1/2` in the paper, `n = 2 N`. -/
theorem secant_odd {f : Cube n → ℝ} (ho : ∀ x, f (opp x) = -f x) (L : aj 1 ≤ lev f 1) (C : aj 1 + aj 3 ≤ lev f 1 + lev f 3) {r t q : ℝ} (h0 : 0 < r) (h1 : r < t) (h2 : t < q) (h3 : q ≤ 1)
    (hf : stab r f ≤ G r) {N : ℕ} (hN : 3 ≤ N) {Dq : ℝ} (hq0 : 0 ≤ Dq) (hq : stab q f / q - G q / q ≤ Dq) :
    stab t f / t - G t / t ≤ (t / q) ^ (2 * N) * Dq + (∑' i : ℕ, ((t / q) ^ (2 * N) * q ^ (2 * (N + i)) - t ^ (2 * (N + i))) * aj (2 * (N + i) + 1)) +
      ∑ i ∈ Ico 3 N, (1 - (t / q) ^ (2 * (N - i))) * t ^ (2 * i) * max (lev f (2 * i + 1) - aj (2 * i + 1)) 0 := by
  have t0 : 0 < t := h0.trans h1
  have q0 : 0 < q := t0.trans h2
  have s1 : t ^ 2 < q ^ 2 := pow_lt_pow_left₀ h2 t0.le (by norm_num)
  have s2 : q ^ 2 ≤ 1 := pow_le_one₀ q0.le h3
  have wq := stab_levels ho q0.ne'
  have gq := aj_sum' q0 h3
  have h := secant_seq (ρ := r ^ 2) (τ := t ^ 2) (θ := q ^ 2) (by positivity) (pow_lt_pow_left₀ h1 h0.le (by norm_num)) s1 s2 hN
    (W := fun i => lev f (2 * i + 1)) (G := fun i => aj (2 * i + 1)) (fun i => lev_nn f _) (fun i => aj_nonneg _) wq.summable gq.summable L C hq0
    (by rw [wq.tsum_eq, gq.tsum_eq]; exact hq) (by
      rw [(stab_levels ho h0.ne').tsum_eq, (aj_sum h0 (by linarith)).tsum_eq]; gcongr)
  rw [(stab_levels ho t0.ne').tsum_eq, (aj_sum t0 (by linarith)).tsum_eq] at h
  refine h.trans (le_of_eq ?_)
  have e : (t ^ 2 / q ^ 2) ^ N = (t / q) ^ (2 * N) := by rw [← div_pow, ← pow_mul]
  rw [e]
  congr 1
  · congr 1; exact tsum_congr fun i => by rw [← pow_mul, ← pow_mul]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨g1, g2⟩ := mem_Ico.1 hi
    congr 1
    obtain ⟨c, rfl⟩ : ∃ c, N = i + c := ⟨N - i, by omega⟩
    rw [show i + c - i = c by omega, ← pow_mul, ← pow_mul, mul_add 2 i c, pow_add (t / q), div_pow t q (2 * i)]
    field_simp

/-- (1.1) for the sign, in the form of the two cumulative theorems: `W_1 ≥ 2/π`, `W_1 + W_3 ≥ 7/(3π)`. -/
theorem secant_sign {a : Fin n → ℝ} (L : k0 ≤ nx a) (C : 7 / (3 * π) ≤ nx a ^ 2 + lev (sgn a) 3) {r t q : ℝ} (h0 : 0 < r) (h1 : r < t) (h2 : t < q) (h3 : q ≤ 1)
    (hf : stab r (sgn a) ≤ G r) {N : ℕ} (hN : 3 ≤ N) {Dq : ℝ} (hq0 : 0 ≤ Dq) (hq : stab q (sgn a) / q - G q / q ≤ Dq) :
    stab t (sgn a) / t - G t / t ≤ (t / q) ^ (2 * N) * Dq + (∑' i : ℕ, ((t / q) ^ (2 * N) * q ^ (2 * (N + i)) - t ^ (2 * (N + i))) * aj (2 * (N + i) + 1)) +
      ∑ i ∈ Ico 3 N, (1 - (t / q) ^ (2 * (N - i))) * t ^ (2 * i) * max (lev (sgn a) (2 * i + 1) - aj (2 * i + 1)) 0 := by
  have e1 : lev (sgn a) 1 = nx a ^ 2 := by
    have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
      ext A; simp [card_eq_one, eq_comm]
    rw [lev, e, sum_image (by intro i _ j _ h; simpa using h), nx_sq]
  have e3 : aj 1 + aj 3 = 7 / (3 * π) := by rw [show (3 : ℕ) = 1 + 2 by norm_num, aj_step, aj_one]; push_cast; field_simp; ring
  refine secant_odd (sgn_opp a) ?_ (by rw [e3, e1]; exact C) h0 h1 h2 h3 hf hN hq0 hq
  rw [aj_one, e1, ← Every.k0_sq]; exact pow_le_pow_left₀ k0_pos.le L 2

end
end Every.Band.Copy
