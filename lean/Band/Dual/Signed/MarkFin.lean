import Band.Dual.Signed.Parts
import Band.Dual.Signed.TailAll

/-! # `PtMark` and `TailAll` -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure MeasureTheory
noncomputable section
variable {n : ℕ}

theorem ptMark (hF : Factors) : PtMark := by
  intro n v m C x h4 h20 hC hf hmC hS _
  have B0 := B4_nonneg v
  have C0 : 0 ≤ C := B0.trans hS.2
  have Y := Nrm.Yo_pos
  refine ⟨fun hx => ?_, fun hy => ?_⟩
  · have hx' : x ^ 2 * √(B4 v) ≤ Yo * √C := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, sq_sqrt B0, sq_sqrt C0]; linarith
    refine (mark_up hF.2 h4 h20 hS.1 hS.2 hC hf hmC hx').trans (le_of_eq ?_)
    rw [mt, Rf, upm]; ring
  · refine le_trans (le_of_eq ?_) (mark_low hF.2 h4 h20 hS.1 hS.2 hC hf hmC hy)
    rw [mt, Rf, lowm]; ring

/-- `F_0 ≤ N/(κ x)`: Cauchy at `n` equal weights, `n → ∞`. -/
theorem F0_tail {x : ℝ} (hx : 0 < x) : F0 x ≤ exp (x ^ 2 / 2) / (k0 * x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (x ^ 2 * exp (x ^ 2 / 2) / 2 / ε)
  have k0' : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  let v : Fin (k + 1) → ℝ := fun _ => √(1 / (k + 1 : ℕ))
  have v2 (i : Fin (k + 1)) : sq2 v i = 1 / (k + 1 : ℕ) := sq_sqrt (by positivity)
  have hv : ∑ i, v i ^ 2 = 1 := by
    rw [sum_congr rfl fun i _ => v2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel k0'.ne']
  have hB : ∑ i, sq2 v i ^ 2 = 1 / (k + 1 : ℕ) := by
    rw [sum_congr rfl fun i _ => by rw [v2 i], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have a := (AA_one (x := x) (b := sq2 v) (fun i => sq_nonneg _) hv).2
  have b := (le_abs_self _).trans (AA_GX_one hv hx)
  rw [hB] at a
  have c : 1 / ((k + 1 : ℕ) : ℝ) * (x ^ 2 * exp (x ^ 2 / 2)) / 2 ≤ ε := by
    rw [div_lt_iff₀ hε] at hk
    rw [mul_div_assoc, one_div_mul_eq_div, div_le_iff₀ k0']; push_cast; linarith
  linarith

theorem tailInt : TailInt := by
  intro r C a e M hD hM ha he
  have t := (tailS_all hD.lo hD.hi M hM).2 C a e hD.pos ha he
  have ex (x : ℝ) : tlg C a e x * exp (x ^ 2 / 2) * M.W x = M.W x * exp (x ^ 2 / 2) * tj C a e x := by rw [tlg, tj]; ring
  simpa only [ex] using t

theorem tailAll : TailAll := ⟨⟨fun _ _ _ _ hv hm hx => AA_GX hm hv hx, fun _ hx => F0_tail hx⟩, tailInt⟩

end
end Every.Band.Dual.Sig
