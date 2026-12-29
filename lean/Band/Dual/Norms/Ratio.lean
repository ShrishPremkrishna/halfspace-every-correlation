import Band.Dual.Norms.Rec
import Band.Dual.Norms.Mink

/-! # The terms of `Pure` decrease geometrically from `j = 27` on -/
namespace Every.Band.Dual.Nrm
open Real Finset
noncomputable section
variable {m C q : ℝ} {M : Mo}

theorem fac_step (l : ℕ) : ((2 * (l + 1) + 1).factorial : ℝ) = (2 * l + 3) * (2 * l + 2) * ((2 * l + 1).factorial : ℝ) := by
  rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

theorem tO_nonneg (M : Mo) (hC : 0 ≤ C) (hq : 0 ≤ q) (l : ℕ) : 0 ≤ tO M C q l := by
  have A1 : 0 ≤ As √C := by
    have := Yo_pos
    have : 1 ≤ exp (2 * Yo * √C / 3) := one_le_exp (by positivity)
    rw [As]; nlinarith [sqrt_nonneg C]
  rw [tO]; positivity
theorem tS_nonneg (M : Mo) (hC : 0 ≤ C) (hq : 0 ≤ q) (l : ℕ) : 0 ≤ tS M m C q l := by rw [tS]; positivity

/-- From two factors to a term. -/
theorem ratio_of {a b a' b' Q Q' α β q : ℝ} (l : ℕ) (hQ' : 0 ≤ Q') (h1 : a' ^ 2 ≤ α ^ 2 * a ^ 2) (h2 : b' ^ 2 ≤ β ^ 2 * b ^ 2)
    (f1 : (q * α) ^ 2 ≤ 7 / 8 * ((2 * l + 3) * (2 * l + 2))) (f2 : (q * β) ^ 2 * Q' ≤ 7 / 8 * ((2 * l + 3) * (2 * l + 2)) * Q) :
    (8 * a' ^ 2 + 8 / 7 * b' ^ 2 * Q') * q ^ (2 * (l + 1)) / ((2 * (l + 1) + 1).factorial : ℝ) ≤ 7 / 8 * ((8 * a ^ 2 + 8 / 7 * b ^ 2 * Q) * q ^ (2 * l) / ((2 * l + 1).factorial : ℝ)) := by
  have f0 : (0 : ℝ) < ((2 * l + 1).factorial : ℝ) := by positivity
  rw [fac_step, div_le_iff₀ (by positivity)]
  have q0 : 0 ≤ q ^ (2 * l) := by rw [pow_mul]; positivity
  have e : 7 / 8 * ((8 * a ^ 2 + 8 / 7 * b ^ 2 * Q) * q ^ (2 * l) / ((2 * l + 1).factorial : ℝ)) * ((2 * l + 3) * (2 * l + 2) * ((2 * l + 1).factorial : ℝ)) =
      q ^ (2 * l) * (8 * (7 / 8 * ((2 * l + 3) * (2 * l + 2))) * a ^ 2 + 8 / 7 * b ^ 2 * (7 / 8 * ((2 * l + 3) * (2 * l + 2)) * Q)) := by field_simp
  rw [e, show 2 * (l + 1) = 2 * l + 2 by ring, pow_add, show (8 * a' ^ 2 + 8 / 7 * b' ^ 2 * Q') * (q ^ (2 * l) * q ^ 2) = q ^ (2 * l) * (8 * (q ^ 2 * a' ^ 2) + 8 / 7 * (q ^ 2 * b' ^ 2 * Q')) by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) q0
  · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg q)
    have := mul_le_mul_of_nonneg_right f1 (sq_nonneg a)
    nlinarith
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg q)) hQ'
    have := mul_le_mul_of_nonneg_left f2 (sq_nonneg b)
    nlinarith

theorem num1 {l : ℕ} (hl : 13 ≤ l) {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 0.72) : (u * (2 * l + 8)) ^ 2 ≤ 7 / 8 * ((2 * l + 3) * (2 * l + 2)) := by
  have k : (13 : ℝ) ≤ l := by exact_mod_cast hl
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow]
  calc _ ≤ 0.72 ^ 2 * (2 * (l : ℝ) + 8) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith
theorem num2 {l : ℕ} (hl : 13 ≤ l) {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 0.72) : (u * (2 * l + 6)) ^ 2 ≤ 7 / 8 * ((2 * l + 1) * (2 * l)) := by
  have k : (13 : ℝ) ≤ l := by exact_mod_cast hl
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow]
  calc _ ≤ 0.72 ^ 2 * (2 * (l : ℝ) + 6) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith

theorem ratO (h0 : Rec M 0) {q1 : ℝ} (hq1 : q1 = 4 * √C / 3) (h1 : Rec M q1) (Z0 : 0 ≤ M.Z) (hz : q1 * M.Z < 1) (hC : 0 ≤ C) (q0 : 0 ≤ q)
    (hρ : q * (M.Z / (1 - q1 * M.Z)) * As √C ≤ 0.72) {l : ℕ} (hl : 13 ≤ l) : tO M C q (l + 1) ≤ 7 / 8 * tO M C q l := by
  have A1 : 1 ≤ As √C := by
    have := Yo_pos
    have : 1 ≤ exp (2 * Yo * √C / 3) := one_le_exp (by positivity)
    rw [As]; nlinarith [sqrt_nonneg C]
  have l0 : (13 : ℝ) ≤ l := by exact_mod_cast hl
  have s0 := sqrt_nonneg C
  have q10 : 0 ≤ q1 := by rw [hq1]; positivity
  have d0 : 0 < 1 - q1 * M.Z := by linarith
  set ζ := M.Z / (1 - q1 * M.Z) with hζ
  have ζ0 : 0 ≤ ζ := by positivity
  have Zζ : M.Z ≤ ζ := by rw [hζ, le_div_iff₀ d0]; nlinarith [mul_nonneg (mul_nonneg q10 Z0) Z0]
  obtain ⟨a0, a1⟩ := h0 (l + 2) (by omega)
  obtain ⟨b0, b1⟩ := h1 (l + 1) (by omega)
  obtain ⟨a2, -⟩ := h0 (l + 2 + 1) (by omega)
  obtain ⟨b2, -⟩ := h1 (l + 1 + 1) (by omega)
  rw [zero_mul, sub_zero, div_one] at a1
  push_cast at a1 b1
  rw [tO, tO, ← hq1]
  have k := ratio_of (a := 0.17 * √C * M.ab 0 (l + 2)) (a' := 0.17 * √C * M.ab 0 (l + 1 + 2)) (b := M.ab q1 (l + 1) / 3) (b' := M.ab q1 (l + 1 + 1) / 3)
    (Q := (2 * l + 1) * √C * As √C ^ (2 * l) + (2 * l + 1) * (2 * l) * C * As √C ^ (2 * l - 1))
    (Q' := (2 * (l + 1 : ℕ) + 1) * √C * As √C ^ (2 * (l + 1)) + (2 * (l + 1 : ℕ) + 1) * (2 * (l + 1 : ℕ)) * C * As √C ^ (2 * (l + 1) - 1))
    (α := (2 * l + 8) * ζ) (β := (2 * l + 6) * ζ) (q := q) l (by positivity)
    (by rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [show l + 1 + 2 = l + 2 + 1 by ring]
        have : (2 * ((l : ℝ) + 2) + 4) * M.Z * M.ab 0 (l + 2) ≤ (2 * l + 8) * ζ * M.ab 0 (l + 2) := by
          refine mul_le_mul_of_nonneg_right ?_ a0
          have := mul_le_mul_of_nonneg_left Zζ (by positivity : 0 ≤ 2 * (l : ℝ) + 8); linarith
        have := mul_le_mul_of_nonneg_left (a1.trans this) (by positivity : 0 ≤ 0.17 * √C)
        linarith)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by have u : q * ζ ≤ 0.72 := le_trans (le_mul_of_one_le_right (by positivity) A1) hρ
        have := num1 hl (by positivity) u
        rwa [show q * ((2 * (l : ℝ) + 8) * ζ) = q * ζ * (2 * l + 8) by ring])
    (by have n := num2 hl (by positivity) hρ
        have e1 : As √C ^ (2 * (l + 1)) = As √C ^ 2 * As √C ^ (2 * l) := by rw [← pow_add]; congr 1; ring
        have e2 : As √C ^ (2 * (l + 1) - 1) = As √C ^ 2 * As √C ^ (2 * l - 1) := by rw [← pow_add]; congr 1; omega
        rw [e1, e2]; push_cast
        set P1 := √C * As √C ^ (2 * l) with hP1
        set P2 := C * As √C ^ (2 * l - 1) with hP2
        have p1 : 0 ≤ P1 := by positivity
        have p2 : 0 ≤ P2 := by positivity
        have n1 := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ (2 * (l : ℝ) + 3) * P1)
        have n2 := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ (2 * (l : ℝ) + 3) * (2 * l + 2) * P2)
        have n3 : 7 / 8 * ((2 * (l : ℝ) + 3) * P1 * ((2 * l + 1) * (2 * l))) ≤ 7 / 8 * ((2 * l + 3) * (2 * l + 2)) * ((2 * l + 1) * P1) := by
          have := mul_nonneg (by positivity : 0 ≤ (2 * (l : ℝ) + 3) * (2 * l + 1)) p1
          nlinarith
        have e3 : (q * ((2 * (l : ℝ) + 6) * ζ)) ^ 2 * ((2 * (l + 1) + 1) * √C * (As √C ^ 2 * As √C ^ (2 * l)) + (2 * (l + 1) + 1) * (2 * (l + 1)) * C * (As √C ^ 2 * As √C ^ (2 * l - 1))) =
            (2 * (l : ℝ) + 3) * P1 * (q * ζ * As √C * (2 * l + 6)) ^ 2 + (2 * (l : ℝ) + 3) * (2 * l + 2) * P2 * (q * ζ * As √C * (2 * l + 6)) ^ 2 := by rw [hP1, hP2]; ring
        have e4 : 7 / 8 * ((2 * (l : ℝ) + 3) * (2 * l + 2)) * ((2 * l + 1) * √C * As √C ^ (2 * l) + (2 * l + 1) * (2 * l) * C * As √C ^ (2 * l - 1)) =
            7 / 8 * ((2 * (l : ℝ) + 3) * (2 * l + 2)) * ((2 * l + 1) * P1) + 7 / 8 * ((2 * (l : ℝ) + 3) * (2 * l + 2) * P2 * ((2 * l + 1) * (2 * l))) := by rw [hP1, hP2]; ring
        rw [e3, e4]; linarith)
  exact k

theorem ratS (h0 : Rec M 0) (hm : 3 ≤ m) (Z0 : 0 ≤ M.Z) (hC : 0 ≤ C) (q0 : 0 ≤ q) (hρ : q * M.Z ≤ 0.6) {l : ℕ} (hl : 13 ≤ l) : tS M m C q (l + 1) ≤ 7 / 8 * tS M m C q l := by
  have l0 : (13 : ℝ) ≤ l := by exact_mod_cast hl
  have s0 := sqrt_nonneg C
  obtain ⟨a0, a1⟩ := h0 (l + 2) (by omega)
  obtain ⟨b0, b1⟩ := h0 (l + 1) (by omega)
  obtain ⟨a2, -⟩ := h0 (l + 2 + 1) (by omega)
  rw [zero_mul, sub_zero, div_one] at a1 b1
  push_cast at a1 b1
  rw [show l + 1 + 1 = l + 2 by ring] at b1
  have m0 : 0 ≤ (m - 3) / 6 := by linarith
  rw [tS, tS]
  have n : (q * M.Z * (2 * l + 8)) ^ 2 ≤ 7 / 8 * ((2 * l + 1) * (2 * l)) := by
    have := pow_le_pow_left₀ (by positivity) hρ 2
    rw [mul_pow]
    calc _ ≤ 0.6 ^ 2 * (2 * (l : ℝ) + 8) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith
  have n' : (q * M.Z * (2 * l + 8)) ^ 2 ≤ 7 / 8 * ((2 * l + 3) * (2 * l + 2)) := n.trans (by nlinarith)
  exact ratio_of (a := √C * m / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 2)) (a' := √C * m / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 1 + 2))
    (b := M.ab 0 (l + 1) * (m - 3) / 6 + M.ab 0 (l + 2) * 0.10 * √C) (b' := M.ab 0 (l + 1 + 1) * (m - 3) / 6 + M.ab 0 (l + 1 + 2) * 0.10 * √C)
    (Q := (2 * l + 1) * √C + (2 * l + 1) * (2 * l) * C) (Q' := (2 * (l + 1 : ℕ) + 1) * √C + (2 * (l + 1 : ℕ) + 1) * (2 * (l + 1 : ℕ)) * C)
    (α := (2 * l + 8) * M.Z) (β := (2 * l + 8) * M.Z) (q := q) l (by positivity)
    (by rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [show l + 1 + 2 = l + 2 + 1 by ring]
        have := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ √C * m / 24 * exp (m * C * Yo ^ 2 / 24))
        linarith)
    (by rw [← mul_pow, show l + 1 + 1 = l + 2 by ring, show l + 1 + 2 = l + 2 + 1 by ring]
        have k1 := mul_le_mul_of_nonneg_left b1 m0
        have k2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 0.10 * √C)
        have k3 := mul_nonneg m0 (mul_nonneg Z0 b0)
        refine pow_le_pow_left₀ ?_ ?_ 2
        · have := mul_nonneg a0 m0; have := mul_nonneg a2 s0; linarith
        · linarith)
    (by rwa [show q * ((2 * (l : ℝ) + 8) * M.Z) = q * M.Z * (2 * l + 8) by ring])
    (by push_cast
        have n1 := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ (2 * (l : ℝ) + 3) * √C)
        have n2 := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ (2 * (l : ℝ) + 3) * (2 * l + 2) * C)
        have n3 : 7 / 8 * ((2 * (l : ℝ) + 3) * √C * ((2 * l + 1) * (2 * l))) ≤ 7 / 8 * ((2 * l + 3) * (2 * l + 2)) * ((2 * l + 1) * √C) := by
          have := mul_nonneg (by positivity : 0 ≤ (2 * (l : ℝ) + 3) * (2 * l + 1)) s0
          nlinarith
        have e : q * ((2 * (l : ℝ) + 8) * M.Z) = q * M.Z * (2 * l + 8) := by ring
        rw [e]; linarith)

end
end Every.Band.Dual.Nrm
