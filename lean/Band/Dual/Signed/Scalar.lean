import Band.Dual.Signed.TailO

/-! # `ScalarA`, `ScalarD` -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure
noncomputable section
variable {r C : ℝ}

/-- `σ_r² - σ_d² = Δ (1+r)/(2(1-p)(1-r²))`. -/
theorem _root_.Every.Band.Dual.Dom.gapA (h : Dom r C) : r ^ 2 / (1 - r ^ 2) - dd r ^ 2 / (1 - dd r ^ 2) = Dl r * ((r + 1) / (2 * (1 - pp r) * (1 - r ^ 2))) := by
  have h1 : 1 - r ^ 2 ≠ 0 := by nlinarith [h.lo, h.hi]
  have h2 : 1 - pp r ≠ 0 := by linarith [h.pp_lt]
  rw [h.dd_sq]
  field_simp
  unfold pp Dl; ring
theorem _root_.Every.Band.Dual.Dom.gapT (h : Dom r C) : (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2) ^ 2) - dd r ^ 2 / (1 - dd r ^ 2) = Dl r / (3 * (1 - pp r)) := by
  have h2 : 1 - pp r ≠ 0 := by linarith [h.pp_lt]
  rw [h.dd_sq]
  field_simp
  unfold pp Dl; ring

theorem scalarA : ScalarA := by
  intro n v r C h hr hS
  have r1 : r < 1 := by linarith [h.hi]
  obtain ⟨M, hM, hJ, hb⟩ := ordinary hS.1 hS.2 h.cap
  have hd : dd r ≤ r := by
    refine (sq_le_sq₀ h.dd_pos.le (by linarith [h.lo])).1 ?_
    rw [h.dd_sq]; nlinarith [h.pp_lt, h.lo]
  have k := RA_two (c := 2 * dd r) h.dd_pos hd r1 (by rw [mul_assoc, h.dd_uz, h.uz_dd]; ring) (fun z a b => (xo_RA a b v).1) hM hJ hb
  rw [← (xo_RA h.dd_pos h.dd_lt v).2, ← (xo_RA (by linarith [h.lo]) r1 v).2, h.gapA, h.uz_dd] at k
  rw [fA, f0, Ko]
  linarith

theorem scalarD : ScalarD := by
  intro n v r C h hr hS
  obtain ⟨M, hM, hJ, hb⟩ := ordinary hS.1 hS.2 h.cap
  have k := RA_one h.dd_pos h.dd_lt (xo_RA h.dd_pos h.dd_lt v).1 hM hJ hb
  rw [← (xo_RA h.dd_pos h.dd_lt v).2, h.uz_dd, h.dd_sq] at k
  have p0 := h.pp_pos
  have q0 : 0 < 1 - pp r := by linarith [h.pp_lt]
  have u0 := h.ud_pos
  have k0' := k0_pos
  have C0 := h.pos
  have F : 0 ≤ f0 r C := by unfold f0 Ko ftl; positivity
  have F2 : 0 ≤ f0 r C * (pp r / (1 - pp r)) * B4 v := mul_nonneg (mul_nonneg F (by positivity)) (B4_nonneg v)
  rw [fD]
  have e : k0 * ud r * (2 / π * (2.25 * (pp r / (1 - pp r)) * (((0.035 * √C + 3 * C / 288) / k0 + ftl C) * B4 v))) = 2.25 * (f0 r C * (pp r / (1 - pp r)) * B4 v) := by
    rw [f0, Ko]; ring
  rw [e] at k
  linarith

end
end Every.Band.Dual.Sig
