import Below.Copy.Complete
import Below.Copy.SecantSign

/-! # The interpolation, and all degrees together

`n = 2 N` there is the cutoff; the dimension of the cube is `n` here. `t = 1/2`. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual OP Wide MeasureTheory
open scoped Nat
noncomputable section
variable {n : ℕ} {m : ℝ → ℝ} {T l : ℝ}

/-! ## The interpolation -/

theorem mem_Jn {N j : ℕ} : j ∈ Jn N ↔ Odd j ∧ 7 ≤ j ∧ j < 2 * N := by
  rw [Jn, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := mem_Ico.1 hi
    exact ⟨⟨i, rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨i, rfl⟩, h1, h2⟩
    exact ⟨i, mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩
theorem sum_Jn (N : ℕ) (F : ℕ → ℝ) : ∑ j ∈ Jn N, F j = ∑ i ∈ Ico 3 N, F (2 * i + 1) :=
  sum_image fun i _ j _ h => by simpa using h

theorem bet_pos {q : ℝ} (h : 1 / 2 < q) {N j : ℕ} (hj : j ∈ Jn N) : 0 < bet q N j ∧ bet q N j ≤ 1 := by
  have h1 := (mem_Jn.1 hj).2.2
  have q0 : 0 < q := by linarith
  have h2 : 1 / 2 / q < 1 := by rw [div_lt_one q0]; exact h
  have h3 : (0 : ℝ) < 1 / 2 / q := by positivity
  exact ⟨sub_pos.2 (pow_lt_one₀ h3.le h2 (by omega)), by unfold bet; linarith [pow_pos h3 (2 * N + 1 - j)]⟩

theorem bst_nn {q : ℝ} (h : 1 / 2 < q) (N j : ℕ) : 0 ≤ bst q N j := by
  unfold bst; split_ifs with hj
  · have h7 : 7 ∈ Jn N := by have := mem_Jn.1 hj; exact mem_Jn.2 ⟨⟨3, rfl⟩, le_rfl, by omega⟩
    exact div_nonneg (bet_pos h hj).1.le (bet_pos h h7).1.le
  · exact le_rfl

/-- `b_j^* ≤ 1`: the powers decrease. -/
theorem bst_le {q : ℝ} (h : 1 / 2 < q) (N j : ℕ) : bst q N j ≤ 1 := by
  unfold bst; split_ifs with hj
  · have h1 := mem_Jn.1 hj
    have h7 : 7 ∈ Jn N := mem_Jn.2 ⟨⟨3, rfl⟩, le_rfl, by omega⟩
    have q0 : 0 < q := by linarith
    rw [div_le_one (bet_pos h h7).1]
    exact sub_le_sub_left (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one q0]; exact h.le) (by omega)) 1
  · exact zero_le_one

/-- Under failure there are multipliers `0 ≤ θ ≤ b^*` with `δ ≤ R_n + β_7 P_n`. For `n = 6` the sum `P_n` is empty. -/
theorem secant_pick {a : Fin n → ℝ} (L : k0 ≤ nx a) (C : 7 / (3 * π) ≤ nx a ^ 2 + lev (sgn a) 3) {r q : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) (h2 : 1 / 2 < q) (h3 : q ≤ 1)
    (hf : stab r (sgn a) ≤ G r) {N : ℕ} (hN : 3 ≤ N) {E : ℝ} (hE : 0 ≤ E) (hq : stab q (sgn a) / q - G q / q ≤ E) :
    ∃ θ : ℕ → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ bst q N j) ∧ stab (1 / 2) (sgn a) / (1 / 2) - G (1 / 2) / (1 / 2) ≤ Rn q N E + bet q N 7 * Pn (sgn a) N θ := by
  have h := secant_sign L C h0 h1 h2 h3 hf hN hE hq
  refine ⟨fun j => if 0 < lev (sgn a) j - Erasure.aj j then bst q N j else 0, fun j => ?_, h.trans (le_of_eq ?_)⟩
  · have := bst_nn h2 N j; dsimp only; split_ifs
    · exact ⟨this, le_rfl⟩
    · exact ⟨le_rfl, this⟩
  have q0 : 0 < q := by linarith
  have sq' := aj_sum' q0 h3
  have st := aj_sum' (z := 1 / 2) (by norm_num) (by norm_num)
  have rest : ∑' i : ℕ, ((1 / 2 / q) ^ (2 * N) * q ^ (2 * (N + i)) - (1 / 2) ^ (2 * (N + i))) * Erasure.aj (2 * (N + i) + 1) =
      (1 / 2 / q) ^ (2 * N) * (G q / q - ∑ i ∈ range N, Erasure.aj (2 * i + 1) * q ^ (2 * i)) - (G (1 / 2) / (1 / 2) - ∑ i ∈ range N, Erasure.aj (2 * i + 1) * (1 / 2) ^ (2 * i)) := by
    have k1 : ∀ z : ℝ, 0 < z → z ≤ 1 → HasSum (fun i : ℕ => Erasure.aj (2 * (N + i) + 1) * z ^ (2 * (N + i))) (G z / z - ∑ i ∈ range N, Erasure.aj (2 * i + 1) * z ^ (2 * i)) := fun z z0 z1 => by
      have := (hasSum_nat_add_iff' (f := fun l : ℕ => Erasure.aj (2 * l + 1) * (z ^ 2) ^ l) N).2 (aj_sum' z0 z1)
      simp only [← pow_mul] at this
      simpa only [add_comm _ N] using this
    have k2 := ((k1 q q0 h3).mul_left ((1 / 2 / q) ^ (2 * N))).sub (k1 (1 / 2) (by norm_num) (by norm_num))
    rw [← k2.tsum_eq]; exact tsum_congr fun i => by ring
  rw [rest, Rn, Pn, sum_Jn, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hj : 2 * i + 1 ∈ Jn N := mem_image_of_mem _ hi
  obtain ⟨i3, iN⟩ := mem_Ico.1 hi
  have h7 : 7 ∈ Jn N := mem_Jn.2 ⟨⟨3, rfl⟩, le_rfl, by omega⟩
  have b7 := (bet_pos h2 h7).1.ne'
  have e1 : bet q N (2 * i + 1) = 1 - (1 / 2 / q) ^ (2 * (N - i)) := by rw [bet]; congr 2; omega
  rw [Nat.add_sub_cancel, ← e1, bst, ite_eq_left hj]
  split_ifs with hp
  · rw [max_eq_left hp.le]; field_simp
  · rw [max_eq_right (not_lt.1 hp)]; ring

/-! ## All degrees together -/

theorem gam_odd (i : ℕ) : Erasure.gam (2 * i + 1) = k0 * (-1) ^ i * ((2 * i - 1)‼ : ℕ) := by
  induction i with
  | zero => simp [Erasure.gam]
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, Erasure.gam, ih, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
    have : (2 * i + 1)‼ = (2 * i + 1) * (2 * i - 1)‼ := by
      rcases i with _ | i
      · simp
      · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, Nat.doubleFactorial_add_two, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
    rw [this]; push_cast; ring

theorem Hr_Hc (v : Fin n → ℝ) (S : Finset (Fin n)) : Hr v S = Hc v S := by
  rcases Nat.even_or_odd S.card with h | ⟨i, h⟩
  · rw [Hr, ite_eq_right (Nat.not_odd_iff_even.2 h), Hc_even v h]
  · rw [Hr, ite_eq_left ⟨i, h⟩, Hc, h, gam_odd, show (2 * i + 1 - 1) / 2 = i by omega, show 2 * i + 1 - 2 = 2 * i - 1 by omega]

/-- `H_S² = G_k k! ∏ b_i`, summed. -/
theorem Hr_draws (v : Fin n → ℝ) (k : ℕ) (F : Finset (Fin n) → ℝ) : ∑ S ∈ Erasure.lev n k, Hr v S ^ 2 * F S = Erasure.aj k * Ek v k F := by
  rw [Ek, mul_sum, mul_sum]; exact sum_congr rfl fun S hS => by rw [Hr_Hc, Hc_sq v hS]; ring

/-- The sets with `3 ≤ |S| < 2 N` by their odd degrees; the even ones do not count. -/
theorem sum_Mid (N : ℕ) (F : Finset (Fin n) → ℝ) (h0 : ∀ S, Even S.card → F S = 0) : ∑ S ∈ Mid n (2 * N), F S = ∑ i ∈ Ico 1 N, ∑ S ∈ Erasure.lev n (2 * i + 1), F S := by
  have e : ∀ i, ∑ S ∈ Erasure.lev n (2 * i + 1), F S = ∑ S, if S.card = 2 * i + 1 then F S else 0 := fun i => by
    rw [← sum_filter]; exact sum_congr (by ext S; simp) fun _ _ => rfl
  rw [sum_congr rfl fun i _ => e i, sum_comm, Mid, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rcases Nat.even_or_odd S.card with h | ⟨c, hc⟩
  · rw [h0 S h]; simp
  · have e2 : ∀ i, (S.card = 2 * i + 1) = (i = c) := fun i => by rw [hc]; exact propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [e2, sum_ite_eq', mem_Ico]
    congr 1; rw [hc]; exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem zS_zP (v : Fin n → ℝ) (N : ℕ) (θ : ℕ → ℝ) {S : Finset (Fin n)} (hS : 1 ≤ S.card) :
    zS v (Jn N) (fun j => (1 / 2) ^ (j - 1) * θ j) (fun k => (1 / 2) ^ (k - 1)) S = zP v N θ S := by
  rw [zS, zP]; refine sum_congr rfl fun j hj => ?_
  have h := (mem_filter.1 hj).2
  have e : (1 / 2 : ℝ) ^ (j - 1) = (1 / 2) ^ (j - S.card) * (1 / 2) ^ (S.card - 1) := by rw [← pow_add]; congr 1; omega
  rw [e]; field_simp

theorem EM_ge (hm : Mult m) (hT : 0 < T) (v : Fin n → ℝ) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) : (Ex fun x => f x * lin v x) ≤ EM m T v := by
  have h := copy_test hm hT one_pos le_rfl v hf fun _ => 0
  simpa using h

/-- `V⁰ = (1 + e) H` is any predictor; `ξ = E f U - κ`. -/
theorem levels_from_copy (hm : Mult m) (hT : 0 < T) (hl : 0 < l) (hl1 : l ≤ 1) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {q : ℝ} (hq : 1 / 2 < q) {N : ℕ} {θ : ℕ → ℝ} (hθ : ∀ j ∈ Jn N, θ j ≤ bst q N j) {ρ ν m0 J0 Tt : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) (hJ0 : 0 ≤ J0)
    (hg : ∀ k, 3 ≤ k → k < 2 * N → bst q N k < gk l ρ ν k) (e : Finset (Fin n) → ℝ)
    (hM : EM m T v ≤ k0 + m0 * B4 v) (hJ : Jl m T l v ≤ J0)
    (hV : ∑ S ∈ Mid n (2 * N), (1 / 2) ^ (S.card - 1) * (VM m T v S - (1 + e S) * Hr v S) ^ 2 ≤ Tt ^ 2 * B4 v) :
    Pn f N θ ≤ (∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (scal f v j - Erasure.aj j)) +
      4 * ρ * J0 / (64 * l ^ 7) * (m0 * B4 v - ((Ex fun x => f x * lin v x) - k0)) + ν * Tt ^ 2 * B4 v +
      ∑ i ∈ Ico 1 N, (1 / 2) ^ (2 * i) * Erasure.aj (2 * i + 1) * Ek v (2 * i + 1) fun S => pk (bst q N S.card) (gk l ρ ν S.card) (e S) (zP v N θ S) := by
  have w0 : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ (k - 1) := fun k => by positivity
  have hJn : ∀ j ∈ Jn N, Odd j ∧ 3 ≤ j ∧ j < 2 * N := fun j hj => by obtain ⟨a, b, c⟩ := mem_Jn.1 hj; exact ⟨a, by omega, c⟩
  set α : ℕ → ℝ := fun k => ρ * ((2 * l) ^ k / (2 * l) ^ 7) with hα
  have α0 : ∀ k, 0 < α k := fun k => by rw [hα]; positivity
  have s1 := square_two hm hT hl hl1 v hf (c := 2 * N) (w := fun k => (1 / 2) ^ (k - 1)) (g := gk l ρ ν) (α := α) (ρ := ρ / (64 * l ^ 7)) w0 hν (by positivity) (fun k _ => α0 k)
    (fun k hk => by
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
      refine le_of_eq ?_
      simp only [hα]; rw [Nat.add_sub_cancel, mul_pow, mul_pow, one_div, inv_pow, pow_succ (2 : ℝ)]; field_simp; norm_num)
    (fun k _ => by
      have := α0 k
      have e : gk l ρ ν k = α k * ν / (α k + ν) := by
        rw [gk, show ρ * ((2 * l) ^ k / (2 * l) ^ 7) = α k from rfl]; field_simp; ring
      rw [e, div_mul_cancel₀ _ (by positivity)]) (fun S => (1 + e S) * Hr v S)
  have h := completion f hv hJn θ (fun k => (1 / 2) ^ (k - 1)) (bst q N) (gk l ρ ν) w0 (bst_nn hq N) hθ hg e s1
  -- the constants
  have hx := EM_ge hm hT v hf
  set x := Ex fun x => f x * lin v x
  have c1 : 4 * (ρ / (64 * l ^ 7)) * Jl m T l v * (EM m T v - x) ≤ 4 * ρ * J0 / (64 * l ^ 7) * (m0 * B4 v - (x - k0)) := by
    have a1 : Jl m T l v * (EM m T v - x) ≤ J0 * (m0 * B4 v - (x - k0)) :=
      (mul_le_mul_of_nonneg_right hJ (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) hJ0)
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 4 * (ρ / (64 * l ^ 7)) by positivity)
    calc _ = 4 * (ρ / (64 * l ^ 7)) * (Jl m T l v * (EM m T v - x)) := by ring
      _ ≤ _ := a2
      _ = _ := by ring
  have c2 := mul_le_mul_of_nonneg_left hV hν.le
  have c3 : ∑ S ∈ Mid n (2 * N), (1 / 2 : ℝ) ^ (S.card - 1) * (Hr v S ^ 2 * (bst q N S.card * e S ^ 2 - 2 * e S * zS v (Jn N) (fun j => (1 / 2) ^ (j - 1) * θ j) (fun k => (1 / 2) ^ (k - 1)) S +
      (bst q N S.card * e S - zS v (Jn N) (fun j => (1 / 2) ^ (j - 1) * θ j) (fun k => (1 / 2) ^ (k - 1)) S) ^ 2 / (gk l ρ ν S.card - bst q N S.card))) =
      ∑ i ∈ Ico 1 N, (1 / 2) ^ (2 * i) * Erasure.aj (2 * i + 1) * Ek v (2 * i + 1) fun S => pk (bst q N S.card) (gk l ρ ν S.card) (e S) (zP v N θ S) := by
    rw [sum_Mid N _ fun S hS => by rw [Hr_even v (Nat.not_odd_iff_even.2 hS)]; ring]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← Hr_draws, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hc := mem_lev.1 hS
    rw [zS_zP v N θ (by omega), pk, hc, Nat.add_sub_cancel]
  rw [c3] at h
  have c4 : Pn f N θ = (∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * lev f j) - ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * Erasure.aj j := by
    rw [Pn, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have c5 : ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (scal f v j - Erasure.aj j) = (∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * scal f v j) - ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * Erasure.aj j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [c4, c5]; linarith

end
end Every.Band.Copy
