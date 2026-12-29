import Below.Tilt.Cert.TabA
import Below.Tilt.Cert.TabB0
import Below.Tilt.Cert.TabB1
import Below.Tilt.Cert.TabB2
import Below.Tilt.Cert.TabB3

/-! # The lower bound of `δ` at one half, in terms of the fourth sum of the first coefficients -/
namespace Every.Tilt
open Real Finset Noise Every.Erasure OP Band Band.Dual Cert
noncomputable section

/-- `x ≥ κ` is the level-one theorem. `s = √B`. -/
def DeltaLow : Prop := ∀ (n : ℕ) (α v : Fin n → ℝ) (x : ℝ), Strict α → (∀ i, coeff (sgn α) {i} = x * v i) → ∑ i, v i ^ 2 = 1 → k0 ≤ x →
  (√(B4 v) ≤ 0.002 → 0.057 * √(B4 v) ^ 2 < dl α) ∧
  (0.002 ≤ √(B4 v) → √(B4 v) ≤ 0.28 → (0.074 - 0.14 * max 0 (√(B4 v) - 0.13)) * √(B4 v) ^ 2 < dl α) ∧
  (0.28 ≤ √(B4 v) → 0.00274 < dl α)

theorem B4_pos {n : ℕ} {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) : 0 < B4 v := by
  refine lt_of_le_of_ne (sum_nonneg fun i _ => by positivity) fun h => ?_
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => (by positivity : 0 ≤ v i ^ 4)).1 h.symm
  rw [sum_eq_zero fun i hi => by rw [pow_eq_zero_iff (by norm_num)] at *; exact pow_eq_zero_iff (by norm_num) |>.1 (h2 i hi)] at hv
  norm_num at hv
theorem B4_le {n : ℕ} {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) : √(B4 v) ≤ 1 := by
  refine sqrt_le_one.2 (hv ▸ sum_le_sum fun i _ => ?_)
  have : v i ^ 2 ≤ 1 := by rw [← hv]; exact single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg (v i)]

theorem of_good {n : ℕ} {α v : Fin n → ℝ} {x : ℝ} (ha : Strict α) (h1 : ∀ i, coeff (sgn α) {i} = x * v i) (hv : ∑ i, v i ^ 2 = 1) (hx : k0 ≤ x) (k : ℕ)
    (hk : k = 1 → √(B4 v) ≤ 0.28) (hr : 0 < rateR k √(B4 v)) (hr1 : rateR k √(B4 v) * √(B4 v) ^ 2 ≤ 1) (h : Good k √(B4 v)) : rateR k √(B4 v) * √(B4 v) ^ 2 < dl α := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  have hB := B4_pos hv
  have s0 := sqrt_pos.2 hB
  have s1 := B4_le hv
  have L0 := Ls_pos s0
  have kp := k0_gt
  refine delta_of_gap ha h1 hv hx hB (by unfold cR; split_ifs <;> norm_num) ?_ hr hr1 (by linarith) g1 g2 ?_ g4 g5
  · by_cases e : k = 1
    · exact .inr (hk e)
    · left; unfold cR; rw [ite_eq_right e]
  · exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right g3 (by linarith)) (by linarith)

theorem delta_low : DeltaLow := fun n α v x ha h1 hv hx => by
  have hB := B4_pos hv
  have s0 := sqrt_pos.2 hB
  have s1 := B4_le hv
  have G := of_good ha h1 hv hx
  set s := √(B4 v) with hs
  have s2 : s ^ 2 ≤ 1 := pow_le_one₀ s0.le s1
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have e : rateR 0 s = 0.057 := by unfold rateR; norm_num
    have g := G 0 (by norm_num) (by rw [e]; norm_num) (by rw [e]; linarith) (of_runs rowsZ 0 (by simp [rowsZ]) rowsZ_end rowsZ_ok (by simpa using s0.le) (h.trans (by simp [rowsZ]; norm_num)))
    rwa [e] at g
  · have e : rateR 1 s = 0.074 - 0.14 * max 0 (s - 0.13) := by unfold rateR; norm_num
    have m0 : 0 ≤ max 0 (s - 0.13) := le_max_left _ _
    have m1 : max 0 (s - 0.13) ≤ 0.15 := max_le (by norm_num) (by linarith)
    have r0 : 0 < rateR 1 s := by rw [e]; linarith
    have r1 : rateR 1 s ≤ 1 := by rw [e]; linarith
    have hg : Good 1 s := by
      rcases le_total s (12869 / 100000) with k | k
      · exact of_runs rowsB0 200 (by simp [rowsB0]) rowsB0_end rowsB0_ok (by norm_num at h ⊢; linarith) (k.trans (by simp [rowsB0]))
      rcases le_total s (13501 / 100000) with k' | k'
      · exact of_runs rowsB1 12869 (by simp [rowsB1]) rowsB1_end rowsB1_ok (by push_cast; exact k) (k'.trans (by simp [rowsB1]))
      rcases le_total s (17382 / 100000) with k'' | k''
      · exact of_runs rowsB2 13501 (by simp [rowsB2]) rowsB2_end rowsB2_ok (by push_cast; exact k') (k''.trans (by simp [rowsB2]))
      · exact of_runs rowsB3 17382 (by simp [rowsB3]) rowsB3_end rowsB3_ok (by push_cast; exact k'') (h'.trans (by simp [rowsB3]; norm_num))
    have g := G 1 (fun _ => h') r0 ((mul_le_mul r1 s2 (sq_nonneg _) zero_le_one).trans (one_mul _).le) hg
    rwa [e] at g
  · have e : rateR 2 s * s ^ 2 = 0.00274 := by unfold rateR; norm_num; field_simp
    have g := G 2 (by norm_num) (by unfold rateR; norm_num; positivity) (by rw [e]; norm_num)
      (of_runs rowsH 28000 (by simp [rowsH]) rowsH_end rowsH_ok (by norm_num at h ⊢; linarith) (s1.trans (by simp [rowsH])))
    rwa [e] at g

/-! ## The form of the join: `TiltBound` of Below/One/Interfaces.lean, the same text -/

/-- `L_*(s)`. The same text as `One.Lst`. -/
def Lst (s : ℝ) : ℝ := if s < 0.002 then 0.057 * s ^ 2 else if s ≤ 0.28 then (0.074 - 0.14 * max 0 (s - 0.13)) * s ^ 2 else 0.00274

theorem tilt_bound {n : ℕ} (a : Fin n → ℝ) (ha : Strict a) (hx : k0 ≤ nx a) : Lst √(BB a) < dl a := by
  have h0 : 0 < nx a := by linarith [k0_gt]
  obtain ⟨g0, g1, g2⟩ := delta_low n a (dir a) (nx a) ha (fun i => by rw [dir]; field_simp) (dir_unit h0) hx
  unfold Lst BB
  split_ifs with h1 h2
  · exact g0 h1.le
  · exact g1 (not_lt.1 h1) h2
  · exact g2 (not_le.1 h2).le
end
end Every.Tilt
