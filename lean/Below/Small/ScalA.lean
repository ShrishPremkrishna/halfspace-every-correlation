import Below.Small.Mom
import Below.Small.HalfSer

/-! # The Hermite test against the sign: moments, disagreement, the first degree -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure Every.Band.Copy
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem dbl_nat : ∀ m : ℕ, ((2 * m - 1)‼ : ℝ) = dbl m
  | 0 => by simp [dbl]
  | m + 1 => by rw [dbl, ← dbl_nat m, Dual.Sig.dfac_succ]; push_cast; ring

/-- `Φ_{2m+1}` in the powers of `U`. -/
theorem Ph_pow (m : ℕ) (u : ℝ) : Ph (2 * m + 1) u = k0 * ∑ h ∈ range (m + 1), (-1) ^ h * Wm m h * (u ^ (2 * h + 1) / ((2 * h + 1)! : ℝ)) := by
  rw [Ph, hj, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega, dbl_nat,
    ← sum_range_reflect, mul_assoc, mul_assoc, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun h hh => ?_
  have hh' : h ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hh)
  rw [show m + 1 - 1 - h = m - h by omega, show 2 * m + 1 - 2 * (m - h) = 2 * h + 1 by omega, Wm]
  have : (-1 : ℝ) ^ m * (-1 / 2) ^ (m - h) = (-1) ^ h / 2 ^ (m - h) := by
    have e : (-1 : ℝ) ^ m = (-1) ^ h * (-1) ^ (m - h) := by rw [← pow_add]; congr 1; omega
    have e2 : ((-1 : ℝ) ^ (m - h)) * (-1) ^ (m - h) = 1 := by rw [← mul_pow]; norm_num
    rw [e, div_pow]; linear_combination ((-1) ^ h / 2 ^ (m - h) : ℝ) * e2
  linear_combination (dbl m / ((m - h)! : ℝ) * (u ^ (2 * h + 1) / ((2 * h + 1)! : ℝ))) * this

/-- The disagreement. -/
def Af (f : Cube n → ℝ) (v : Fin n → ℝ) (x : Cube n) : ℝ := 1 - f x * Real.sign (lin v x)
/-- `E A |U|^(2h+1)`. -/
def AM (f : Cube n → ℝ) (v : Fin n → ℝ) (h : ℕ) : ℝ := Ex fun x => Af f v x * |lin v x| ^ (2 * h + 1)

theorem mean_pow (f : Cube n → ℝ) (v : Fin n → ℝ) (h : ℕ) : (Ex fun x => f x * lin v x ^ (2 * h + 1)) = (Ex fun x => |lin v x| ^ (2 * h + 1)) - AM f v h := by
  rw [AM, ← Ex_sub]; refine Ex_congr fun x => ?_
  have e : Real.sign (lin v x) * |lin v x| ^ (2 * h + 1) = lin v x ^ (2 * h + 1) := by
    rcases lt_trichotomy (lin v x) 0 with c | c | c
    · rw [Real.sign_of_neg c, abs_of_neg c, Odd.neg_pow ⟨h, rfl⟩]; ring
    · rw [c]; simp
    · rw [Real.sign_of_pos c, abs_of_pos c, one_mul]
  rw [Af, ← e]; ring

/-- `a_{2m+1} = K (2m-1)!! / ((2m+1) 2^m m!)`. -/
theorem aj_dbl (m : ℕ) : aj (2 * m + 1) = 2 / π * (dbl m / ((2 * m + 1) * (2 ^ m * (m ! : ℝ)))) := by
  induction m with
  | zero => rw [aj_one]; simp [dbl]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, aj_step, ih, dbl, Nat.factorial_succ, pow_succ]
    push_cast; field_simp; ring

/-- The two exact sums. -/
theorem sumW0 (m : ℕ) : 2 / π * ∑ h ∈ range (m + 1), (-1) ^ h * Wm m h * (1 / dbl (h + 1)) = aj (2 * m + 1) := by
  rw [aj_dbl]; congr 1
  have := alt0 m
  have e : ∀ h ∈ range (m + 1), (-1 : ℝ) ^ h * Wm m h * (1 / dbl (h + 1)) = dbl m * ((-1) ^ h / (2 ^ (m - h) * ((m - h)! : ℝ) * dbl (h + 1))) := fun h _ => by
    have := (dbl_pos (h + 1)).ne'
    rw [Wm]; field_simp
  rw [sum_congr rfl e, ← mul_sum, this]; ring
theorem sumW2 (m : ℕ) : ∑ h ∈ Icc 1 (m + 1), (-1) ^ h * Wm (m + 1) h * (1 / dbl (h - 1)) = dbl (m + 1) / ((2 * m - 1) * (2 ^ m * (m ! : ℝ))) := by
  have := alt2 m
  rw [← Ico_succ_right_eq_Icc, Nat.succ_eq_succ, sum_Ico_eq_sum_range]
  have e : ∀ h ∈ range (m + 1), (-1 : ℝ) ^ (1 + h) * Wm (m + 1) (1 + h) * (1 / dbl (1 + h - 1)) = dbl (m + 1) * ((-1) ^ (h + 1) / (2 ^ (m - h) * ((m - h)! : ℝ) * dbl h)) := fun h _ => by
    have := (dbl_pos h).ne'
    rw [Wm, Nat.add_sub_cancel_left, show m + 1 - (1 + h) = m - h by omega, add_comm 1 h]; field_simp
  rw [show m + 1 + 1 - 1 = m + 1 by omega, sum_congr rfl e, ← mul_sum, this]; ring

theorem k0_mul (a : ℝ) : k0 * (k0 * a) = 2 / π * a := by rw [← mul_assoc, ← sq, k0_sq]

/-- The test against `f`. -/
theorem test_f {f : Cube n → ℝ} {ξ : ℝ} (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1)
    (hx : (Ex fun x => f x * lin v x) = k0 + ξ) (hA : ∀ h, 0 ≤ AM f v h) {m : ℕ} (hms : 2 * (m + 1 : ℕ) * s ≤ 1) :
    2 * (Ex fun x => f x * Ph (2 * (m + 1) + 1) (lin v x)) ≤ 2 * aj (2 * (m + 1) + 1) - s ^ 2 / 6 * (2 / π * (dbl (m + 1) / ((2 * m - 1) * (2 ^ m * (m ! : ℝ))))) +
      2 * (2 / π) * (0.058 * s ^ 3) * ∑ h ∈ Icc 1 (m + 1), Wm (m + 1) h / dbl (h - 2) +
      2 * k0 * ∑ h ∈ (Icc 1 (m + 1)).filter Odd, Wm (m + 1) h / ((2 * h + 1)! : ℝ) * AM f v h + 2 * k0 * ξ * Wm (m + 1) 0 := by
  have k00 : 0 < k0 := by unfold k0; positivity
  have e1 : (Ex fun x => f x * Ph (2 * (m + 1) + 1) (lin v x)) = k0 * ∑ h ∈ range (m + 1 + 1), (-1) ^ h * Wm (m + 1) h * ((Ex fun x => f x * lin v x ^ (2 * h + 1)) / ((2 * h + 1)! : ℝ)) := by
    have e0 : (fun x => f x * Ph (2 * (m + 1) + 1) (lin v x)) = fun x => k0 * ∑ h ∈ range (m + 1 + 1), ((-1) ^ h * Wm (m + 1) h / ((2 * h + 1)! : ℝ)) * (f x * lin v x ^ (2 * h + 1)) := by
      funext x; rw [Ph_pow, mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun h _ => by ring
    rw [e0, Ex_mul_left, Ex_sum]; congr 1
    exact sum_congr rfl fun h _ => by rw [Ex_mul_left]; ring
  have r1 : ∀ F : ℕ → ℝ, ∑ h ∈ range (m + 1 + 1), F h = F 0 + ∑ h ∈ Icc 1 (m + 1), F h := fun F => by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), ← Ico_succ_right_eq_Icc]; rfl
  have b : ∀ h ∈ Icc 1 (m + 1), k0 * ((-1) ^ h * Wm (m + 1) h * ((Ex fun x => f x * lin v x ^ (2 * h + 1)) / ((2 * h + 1)! : ℝ))) ≤
      2 / π * ((-1) ^ h * Wm (m + 1) h * (1 / dbl (h + 1))) - s ^ 2 / 12 * (2 / π * ((-1) ^ h * Wm (m + 1) h * (1 / dbl (h - 1)))) +
      2 / π * (0.058 * s ^ 3) * (Wm (m + 1) h / dbl (h - 2)) + k0 * (if Odd h then Wm (m + 1) h / ((2 * h + 1)! : ℝ) * AM f v h else 0) := fun h hh => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hh
    have w := Wm_pos (m + 1) h
    have M := mom hs s1 hB hvs hv h1 (by
      have : (h : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast h2
      nlinarith)
    rw [hB] at M
    have f0 : (0 : ℝ) < ((2 * h + 1)! : ℝ) := by positivity
    obtain ⟨X, hX⟩ : ∃ X, X = (Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) := ⟨_, rfl⟩
    have hX' : (Ex fun x => |lin v x| ^ (2 * h + 1)) / ((2 * h + 1)! : ℝ) = k0 * X := by rw [hX]; field_simp
    rw [← hX] at M
    have M2 := abs_le.1 M
    rw [mean_pow, sub_div, hX']
    have a0 : 0 ≤ Wm (m + 1) h / ((2 * h + 1)! : ℝ) * AM f v h := mul_nonneg (by positivity) (hA h)
    have e3 : k0 * ((-1) ^ h * Wm (m + 1) h * (k0 * X - AM f v h / ((2 * h + 1)! : ℝ))) = 2 / π * (Wm (m + 1) h * ((-1) ^ h * X)) - (-1) ^ h * (k0 * (Wm (m + 1) h / ((2 * h + 1)! : ℝ) * AM f v h)) := by
      rw [← k0_sq]; ring
    have c0 := mul_nonneg k00.le a0
    have pK : 0 < 2 / π := by positivity
    have c1 : (-1) ^ h * X ≤ (-1) ^ h * (1 / dbl (h + 1) - s ^ 2 / 12 / dbl (h - 1)) + 0.058 * s ^ 3 / dbl (h - 2) := by
      rcases neg_one_pow_eq_or ℝ h with c | c <;> rw [c] <;> linarith
    have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 w.le) pK.le
    have c3 : -((-1) ^ h * (k0 * (Wm (m + 1) h / ((2 * h + 1)! : ℝ) * AM f v h))) ≤ k0 * (if Odd h then Wm (m + 1) h / ((2 * h + 1)! : ℝ) * AM f v h else 0) := by
      by_cases c : Odd h
      · rw [ite_eq_left c, c.neg_one_pow]; linarith
      · rw [ite_eq_right c, (Nat.not_odd_iff_even.1 c).neg_one_pow]; linarith
    rw [e3]
    refine (add_le_add c2 c3).trans (le_of_eq ?_); ring
  have S := sum_le_sum b
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sumW2, ← mul_sum, ← sum_filter] at S
  have W0 := sumW0 (m + 1)
  rw [r1] at W0
  rw [e1, r1]
  simp only [mul_zero, zero_add, pow_one, pow_zero, one_mul, Nat.factorial_one, Nat.cast_one, div_one, hx, show dbl 1 = 1 by simp [dbl]] at W0 ⊢
  have e4 : k0 * (Wm (m + 1) 0 * (k0 + ξ)) = 2 / π * Wm (m + 1) 0 + k0 * ξ * Wm (m + 1) 0 := by rw [← k0_sq]; ring
  rw [mul_add k0, e4]; linarith

end
end Every.Band.Small
