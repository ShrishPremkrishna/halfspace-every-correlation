import Below.Small.Series
import Below.Small.Total
import Below.Small.RnTail
import Below.Small.ScalE
import Below.Small.Dis
import Below.One.Normal
import Below.One.Join
import Below.Copy.Final

/-! # The small range, from the four statements on the integrals (`Below/Small/Meet.lean`) -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure Every.Band Every.Band.Copy
open Every.Erasure.Wide (km kmult)
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ}

theorem bst_one (N j : ℕ) : One.bst 1 N j = bst 1 N j := by rw [One.bst, bst, JJ_Jn]; rfl
theorem Pn_one (f : Cube n → ℝ) (N : ℕ) (θ : ℕ → ℝ) : One.Pn f N θ = Pn f N θ := by rw [One.Pn, Pn, JJ_Jn]

/-- The mean of `|U|` is at most that of the majorant. -/
theorem abs_le_EM (hM : MeanSmall) {v : Fin n → ℝ} {s : ℝ} (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) :
    (Ex fun x => |lin v x|) ≤ k0 + 0.24 * B4 v := by
  refine le_trans ?_ (hM n v s hs s1 hB hv)
  have h := EM_ge kmult (T := Tw s) (by unfold Tw; positivity) v (f := fun x => Real.sign (lin v x)) fun x => by
    rcases Real.sign_apply_eq (lin v x) with h | h | h <;> rw [h] <;> simp
  refine le_trans (le_of_eq (Ex_congr fun x => ?_)) h
  rcases lt_trichotomy (lin v x) 0 with c | c | c
  · rw [Real.sign_of_neg c, abs_of_neg c]; ring
  · rw [c]; simp
  · rw [Real.sign_of_pos c, abs_of_pos c]; ring

/-- The setting of the scalar part and the moments of the disagreement. -/
theorem setup (hM : MeanSmall) (ha : Strict a) (hx : k0 ≤ nx a) (s1 : One.ss a ≤ 0.02) :
    Setup (sgn a) (dir a) (One.ss a) (nx a) ∧ AM (sgn a) (dir a) 1 ≤ 0.24 * One.ss a ^ 2 / 4 + 240 * (3 * One.ss a) ^ 6 ∧
      ∀ h, AM (sgn a) (dir a) h ≤ 2 * ((3 * One.ss a) ^ (2 * h + 1) * dbl (h + 1)) := by
  have x0 : 0 < nx a := (by unfold k0; positivity : 0 < k0).trans_le hx
  have s0 := One.ss_pos hx
  have hB : B4 (dir a) = One.ss a ^ 2 := (One.ss_sq a).symm
  have hv := dir_unit x0
  obtain ⟨α, hα⟩ := One.normal n a ha x0
  have m := abs_le_EM hM s0 s1 hB hv
  have g := One.normal_near n a α hα hx s1 m
  obtain ⟨d1, d2⟩ := One.disagree n a α hα x0
  refine ⟨⟨s0, s1, hB, sq_le_s s0 hB, hv, fun i => ?_, hx, fun y => (d2 y).1⟩, ?_⟩
  · rw [dir]; field_simp
  · have g2 : One.gapv a α ^ 2 ≤ (3 * One.ss a) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) g 2
    rw [One.gapv_sq] at g2
    refine AM_bounds (w := fun i => α i - dir a i) (by positivity) ((le_of_eq (sum_congr rfl fun i _ => (sq _).symm)).trans g2) (fun x => (d2 x).1) (fun x => (d2 x).2.1) (fun x => (d2 x).2.2) ?_
    have e : (Ex fun x => Af (sgn a) (dir a) x * |lin (dir a) x|) = (Ex fun x => |lin (dir a) x|) - nx a := d1
    rw [e, ← hB]; linarith

/-- The small range. -/
theorem small_top (hE : ESquare) (hM : MeanSmall) (hJ : JlSmall) (hT : TailSmall) : One.SmallTop := fun n a h ha hx h1 h2 => by
  have x0 : 0 < nx a := (by unfold k0; positivity : 0 < k0).trans_le hx
  have s0 := One.ss_pos hx
  have s1 : One.ss a ≤ 0.02 := by
    have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    nlinarith
  have hB : B4 (dir a) = One.ss a ^ 2 := (One.ss_sq a).symm
  have eB : BB a = One.ss a ^ 2 := hB
  have hv := dir_unit x0
  have r := Rn_small s0 h1
  have cN := cut_small s0 h2
  obtain ⟨S, A1, Ah⟩ := setup hM ha hx s1
  rw [eB]
  refine ⟨r, fun θ hθ => ?_⟩
  set N := 10 + h with hN
  set s := One.ss a with hs
  have t0 : ∀ j ∈ Jn N, 0 ≤ θ j := fun j hj => (hθ j (by rwa [JJ_Jn])).1
  have tb : ∀ j ∈ Jn N, θ j ≤ bst 1 N j := fun j hj => by rw [← bst_one]; exact (hθ j (by rwa [JJ_Jn])).2
  have t1 : ∀ j ∈ Jn N, θ j ≤ 1 := fun j hj => (tb j hj).trans (bst_le (by norm_num) N j)
  have mJ : ∀ M ∈ Ico 3 N, 2 * M + 1 ∈ Jn N := fun M hM => mem_image.2 ⟨M, hM, rfl⟩
  have p := levelsFromCopy km kmult (Tw s) 0.91 1 1.16 200 0.24 1.4 0.0001 N (by unfold Tw; positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k _ _ => gk_gt) n (dir a) hv (sgn a) (abs_sgn a) θ tb (fun S => Ev km (Tw s) (Rw s) (dir a) S - 1) (hM n _ s s0 s1 hB hv) (hJ n _ s s0 s1 hB hv) (hT n _ s s0 s1 hB hv _)
  have c9 := completion_cost hE s0 s1 hB hv (N := N) (by omega) cN t0 t1
  have c8 := scalar_part S (N := N) (by omega) cN (θ := fun M => θ (2 * M + 1)) (fun M hM => t0 _ (mJ M hM)) (fun M hM => t1 _ (mJ M hM)) (d := 3 * s) (by positivity) (by linarith) A1 fun h _ => Ah h
  have e8 : ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (scal (sgn a) (dir a) j - aj j) = ∑ M ∈ Ico 3 N, (1 / 4) ^ M * θ (2 * M + 1) * (scal (sgn a) (dir a) (2 * M + 1) - aj (2 * M + 1)) := by
    rw [sum_Jn]; refine sum_congr rfl fun M _ => ?_
    rw [Nat.add_sub_cancel, pow_mul]; norm_num
  rw [e8, mean_dir x0, hB] at p
  rw [Pn_one]
  have b := mul_lt_mul_of_pos_right (bud_le s0 s1) (pow_pos s0 2)
  have k00 : 0 < k0 := by unfold k0; positivity
  have ξ0 := sub_nonneg.2 hx
  have k1 := k0_le'
  have m0 : 2 * k0 * (nx a - k0) * 0.0065 ≤ 4 * 1.16 * 1.4 / (64 * 0.91 ^ 7) * (nx a - k0) := by
    have : 2 * k0 * 0.0065 ≤ 4 * 1.16 * 1.4 / (64 * 0.91 ^ 7) := by norm_num at k1 ⊢; linarith
    calc _ = 2 * k0 * 0.0065 * (nx a - k0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this ξ0
  have e : bud (2 / π) k0 s * s ^ 2 = 4 * 1.16 * 1.4 / (64 * 0.91 ^ 7) * (0.24 * s ^ 2) + 200 * 0.0001 ^ 2 * s ^ 2 + 2 / π * (0.86 * s ^ 3 + 13.65 * s ^ 4) + 2 / π * s ^ 3 * (0.66 + 0.2802 * s) +
      2 * k0 * (0.0412 / 6 * (0.24 * s ^ 2 / 4 + 240 * (3 * s) ^ 6) + 0.09 * (3 * s) ^ 7) + 0.0013 * s ^ 2 := by unfold bud; ring
  rw [e] at b
  rw [mul_sub (4 * 1.16 * 1.4 / (64 * 0.91 ^ 7)) (0.24 * s ^ 2)] at p
  linarith

end
end Every.Band.Small
