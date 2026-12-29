import Band.Fifteen.Fix
import Band.Basic

/-! # The constants, the exponential and the arcsine as intervals -/
namespace Every.Band.Fix
open Real Finset Noise

def piI : Iv := ⟨3141592653589, 3141592653590⟩
def K2 : Iv := ⟨636619772367, 636619772368⟩
def K1 : Iv := ⟨797884560802, 797884560804⟩
def R6 : Iv := ⟨2449489742783, 2449489742784⟩

theorem pi_mem : Mem π piI := by
  constructor <;> norm_num [piI] <;> linarith [pi_gt_d20, pi_lt_d20]
theorem K2_mem : Mem (2 / π) K2 := by
  have h := pi_pos
  constructor <;> norm_num [K2]
  · rw [div_mul_eq_mul_div, le_div_iff₀ h]; linarith [pi_lt_d20]
  · rw [div_mul_eq_mul_div, div_le_iff₀ h]; linarith [pi_gt_d20]
theorem K1_mem : Mem k0 K1 := root_mem K2_mem (by decide +kernel)
theorem R6_mem : Mem √6 R6 := by
  have h := root_mem (rat_mem 6 one_pos) (R := R6) (by decide +kernel)
  simpa using h

/-! ## The exponential -/

/-- `s + t (1 + x/k + x^2/(k(k+1)) + …)`, `m` terms, rounded down. -/
def expGo (x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | m + 1, k, t, s => expGo x m (Nat.succ k) (Nat.div (Nat.mul t x) (Nat.mul D (Nat.succ k))) (Nat.add s t)

theorem expGo_le {z : ℝ} (hz : 0 ≤ z) {x : ℕ} (hx : (x : ℝ) ≤ z * 10 ^ 12) (m : ℕ) : ∀ k t s : ℕ, (t : ℝ) ≤ z ^ k / k.factorial * 10 ^ 12 →
    (s : ℝ) ≤ (∑ i ∈ range k, z ^ i / i.factorial) * 10 ^ 12 → ((expGo x m k t s : ℕ) : ℝ) ≤ exp z * 10 ^ 12 := by
  induction m with
  | zero => exact fun k t s _ hs => hs.trans (mul_le_mul_of_nonneg_right (sum_le_exp_of_nonneg hz k) (by positivity))
  | succ m ih =>
    intro k t s ht hs
    refine ih (k + 1) _ _ ((div_lo _ _).trans ?_) ?_
    · change ((t * x : ℕ) : ℝ) / ((D * (k + 1) : ℕ) : ℝ) ≤ _
      push_cast; rw [Dr, Nat.factorial_succ, div_le_iff₀ (by positivity)]; push_cast
      have hf : (0 : ℝ) < k.factorial := by positivity
      rw [show z ^ (k + 1) / ((k + 1) * k.factorial) * 10 ^ 12 * (10 ^ 12 * ((k : ℝ) + 1)) = z ^ k / k.factorial * 10 ^ 12 * (z * 10 ^ 12) by rw [pow_succ]; field_simp]
      exact mul_le_mul ht hx (Nat.cast_nonneg _) (by positivity)
    · change ((s + t : ℕ) : ℝ) ≤ _
      rw [sum_range_succ, add_mul]; push_cast; exact add_le_add hs ht

/-- Upper bound of `exp (-x)`. -/
def expN (I : Iv) : Iv := ⟨0, Nat.succ (Nat.div (Nat.mul D D) (expGo (Nat.min I.lo (Nat.mul 20 D)) 45 0 D 0))⟩

theorem expN_mem {x : ℝ} {I : Iv} (hx : Mem x I) (h : 0 < expGo (Nat.min I.lo (Nat.mul 20 D)) 45 0 D 0) : Mem (exp (-x)) (expN I) := by
  refine ⟨by simpa [expN] using (exp_pos _).le, le_trans ?_ (div_hi _ h)⟩
  have h1 : ((expGo (Nat.min I.lo (Nat.mul 20 D)) 45 0 D 0 : ℕ) : ℝ) ≤ exp x * 10 ^ 12 := by
    refine expGo_le (nonneg hx) (le_trans ?_ hx.1) 45 0 D 0 (by simp [Dr]) (by simp)
    exact_mod_cast Nat.min_le_left _ _
  change _ ≤ ((D * D : ℕ) : ℝ) / _
  have h0 : (0 : ℝ) < ((expGo (Nat.min I.lo (Nat.mul 20 D)) 45 0 D 0 : ℕ) : ℝ) := by exact_mod_cast h
  rw [exp_neg, le_div_iff₀ h0]; push_cast; rw [Dr]
  have := exp_pos x
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ this]
  nlinarith

/-! ## The arcsine -/

/-- Denominator of the points of the table. -/
def NN : ℕ := 128000
def EN : ℕ := 10 ^ 9
/-- `sin (Y/10^9) ≤ n/128000`, by the Taylor sum with seven terms. -/
def sinU (n Y : ℕ) : Bool :=
  Nat.ble (NN * (Y * (6227020800 * EN ^ 12 + 51891840 * Y ^ 4 * EN ^ 8 + 17160 * Y ^ 8 * EN ^ 4 + Y ^ 12)))
    (n * 6227020800 * EN ^ 13 + NN * (Y * (1037836800 * Y ^ 2 * EN ^ 10 + 1235520 * Y ^ 6 * EN ^ 6 + 156 * Y ^ 10 * EN ^ 2)))
/-- `n/128000 ≤ sin (Y/10^9)`, by the Taylor sum with six terms. -/
def sinL (n Y : ℕ) : Bool :=
  Nat.ble (n * 39916800 * EN ^ 11 + NN * (Y * (6652800 * Y ^ 2 * EN ^ 8 + 7920 * Y ^ 6 * EN ^ 4 + Y ^ 10)))
    (NN * (Y * (39916800 * EN ^ 10 + 332640 * Y ^ 4 * EN ^ 6 + 110 * Y ^ 8 * EN ^ 2)))

theorem sin_up7 {z : ℝ} (hz : 0 ≤ z) : sin z ≤ z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 - z ^ 11 / 39916800 + z ^ 13 / 6227020800 := by
  have h := (Erasure.Wide.taylor 6).2 z hz
  norm_num [Erasure.Wide.Sp, sum_range_succ, Nat.factorial] at h
  linarith
theorem sin_low6 {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040 + z ^ 9 / 362880 - z ^ 11 / 39916800 ≤ sin z := by
  have h := (Erasure.Wide.taylor 5).2 z hz
  norm_num [Erasure.Wide.Sp, sum_range_succ, Nat.factorial] at h
  linarith

theorem sinU_sound {n Y : ℕ} (h : sinU n Y = true) : sin ((Y : ℝ) / 10 ^ 9) ≤ (n : ℝ) / 128000 := by
  refine (sin_up7 (by positivity)).trans ?_
  have h' := Nat.le_of_ble_eq_true h
  have h2 : ((NN * (Y * (6227020800 * EN ^ 12 + 51891840 * Y ^ 4 * EN ^ 8 + 17160 * Y ^ 8 * EN ^ 4 + Y ^ 12)) : ℕ) : ℝ) ≤
      ((n * 6227020800 * EN ^ 13 + NN * (Y * (1037836800 * Y ^ 2 * EN ^ 10 + 1235520 * Y ^ 6 * EN ^ 6 + 156 * Y ^ 10 * EN ^ 2)) : ℕ) : ℝ) := by exact_mod_cast h'
  have e : ((EN : ℕ) : ℝ) = 10 ^ 9 := by norm_num [EN]
  have e' : ((NN : ℕ) : ℝ) = 128000 := by norm_num [NN]
  push_cast at h2; rw [e, e'] at h2
  rw [← sub_nonneg] at h2 ⊢
  refine le_of_mul_le_mul_left (a := (128000 * 6227020800 * (10 ^ 9) ^ 13 : ℝ)) ?_ (by positivity)
  rw [mul_zero]; refine h2.trans_eq ?_
  field_simp; ring
theorem sinL_sound {n Y : ℕ} (h : sinL n Y = true) : (n : ℝ) / 128000 ≤ sin ((Y : ℝ) / 10 ^ 9) := by
  refine le_trans ?_ (sin_low6 (by positivity))
  have h' := Nat.le_of_ble_eq_true h
  have h2 : ((n * 39916800 * EN ^ 11 + NN * (Y * (6652800 * Y ^ 2 * EN ^ 8 + 7920 * Y ^ 6 * EN ^ 4 + Y ^ 10)) : ℕ) : ℝ) ≤
      ((NN * (Y * (39916800 * EN ^ 10 + 332640 * Y ^ 4 * EN ^ 6 + 110 * Y ^ 8 * EN ^ 2)) : ℕ) : ℝ) := by exact_mod_cast h'
  have e : ((EN : ℕ) : ℝ) = 10 ^ 9 := by norm_num [EN]
  have e' : ((NN : ℕ) : ℝ) = 128000 := by norm_num [NN]
  push_cast at h2; rw [e, e'] at h2
  rw [← sub_nonneg] at h2 ⊢
  refine le_of_mul_le_mul_left (a := (128000 * 39916800 * (10 ^ 9) ^ 11 : ℝ)) ?_ (by positivity)
  rw [mul_zero]; refine h2.trans_eq ?_
  field_simp; ring

/-- The arcsine of `n/128000` lies within `±4` units of `10^(-9)` of the hint `Y`. -/
def asinOk (n Y : ℕ) : Bool := Nat.ble 4 Y && Nat.ble Y 1570000000 && sinU n (Nat.sub Y 4) && sinL n (Nat.add Y 4)
def asinI (Y : ℕ) : Iv := ⟨Nat.mul (Nat.sub Y 4) 1000, Nat.mul (Nat.add Y 4) 1000⟩

theorem asin_mem {n Y : ℕ} (h : asinOk n Y = true) : Mem (arcsin ((n : ℝ) / 128000)) (asinI Y) := by
  simp only [asinOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h4, h1⟩, h2⟩, h3⟩ := h
  have a := sinU_sound h2
  have b := sinL_sound h3
  have p := pi_gt_d4
  have h1' : (Y : ℝ) ≤ 1570000000 := by exact_mod_cast h1
  have c1 : (((Nat.sub Y 4 : ℕ)) : ℝ) ≤ Y := by exact_mod_cast Nat.sub_le Y 4
  have c2 : (((Nat.add Y 4 : ℕ)) : ℝ) = Y + 4 := by change ((Y + 4 : ℕ) : ℝ) = _; push_cast; rfl
  have c0 : (0 : ℝ) ≤ ((Nat.sub Y 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ ((Nat.sub Y 4 : ℕ) : ℝ) / 10 ^ 9 := by positivity
  have d1 : ((Nat.sub Y 4 : ℕ) : ℝ) / 10 ^ 9 ≤ 1.57 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e0 : (0 : ℝ) ≤ ((Nat.add Y 4 : ℕ) : ℝ) / 10 ^ 9 := by positivity
  have e1 : ((Nat.add Y 4 : ℕ) : ℝ) / 10 ^ 9 ≤ 1.5701 := by rw [c2, div_le_iff₀ (by positivity)]; linarith
  have a' := (le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩).2 a
  have b' := (arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩).2 b
  constructor
  · change ((Nat.sub Y 4 * 1000 : ℕ) : ℝ) ≤ _
    rw [div_le_iff₀ (by positivity)] at a'; push_cast; linarith
  · change _ ≤ ((Nat.add Y 4 * 1000 : ℕ) : ℝ)
    rw [le_div_iff₀ (by positivity)] at b'; push_cast; linarith

end Every.Band.Fix
