import Mathlib

/-! # A polynomial of degree below `N` that is `O(y^N)` at zero vanishes -/
namespace Every.Band.Small
open Polynomial Filter Topology

theorem poly_zero (N : ℕ) : ∀ (P : ℝ[X]) (C : ℝ), P ∈ degreeLT ℝ N → (∀ y : ℝ, 0 < y → y ≤ 1 → |P.eval y| ≤ C * y ^ N) → P = 0 := by
  induction N with
  | zero => intro P C h _; rw [mem_degreeLT] at h; exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 (by simpa using h))
  | succ N ih =>
    intro P C h hb
    have h0 : P.eval 0 = 0 := by
      have t1 : Tendsto (fun y : ℝ => |P.eval y|) (𝓝[>] 0) (𝓝 |P.eval 0|) := (P.continuous.abs.tendsto 0).mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun y : ℝ => C * y ^ (N + 1)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun y : ℝ => C * y ^ (N + 1)) (𝓝 0) (𝓝 (C * 0 ^ (N + 1))) := (by fun_prop : Continuous fun y : ℝ => C * y ^ (N + 1)).tendsto 0
        simp at this; exact this.mono_left nhdsWithin_le_nhds
      have := le_of_tendsto_of_tendsto t1 t2 (by
        filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy using hb y hy.1 hy.2)
      exact abs_nonpos_iff.1 this
    have e : P = X * P.divX := by
      conv_lhs => rw [← P.X_mul_divX_add]
      rw [coeff_zero_eq_eval_zero, h0, C_0, add_zero]
    have hd : P.divX ∈ degreeLT ℝ N := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at h ⊢
      intro m hm; rw [coeff_divX]; exact h (m + 1) (by omega)
    have := ih P.divX C hd fun y y0 y1 => by
      have h1 := hb y y0 y1
      rw [e, eval_mul, eval_X, abs_mul, abs_of_pos y0, pow_succ] at h1
      exact le_of_mul_le_mul_left (by linarith) y0
    rw [e, this, mul_zero]

end Every.Band.Small
