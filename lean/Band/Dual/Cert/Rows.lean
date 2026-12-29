import Band.Dual.Cert.SoundB
import Band.Dual.Interfaces

/-! # From the test of the cells to a row -/
namespace Every.Band.Dual.Cert
open Real

/-- The cells between the points of a list, in `1/2000`. -/
def F.run (up : Bool) (C c : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | l, u :: t => and (F.chk up C c l u) (F.run up C c u t)

noncomputable section
variable {r C c : ℝ} {C' c' l u : ℕ} {b : Bool}
theorem in_cell (h : (l : ℝ) / 2000 ≤ r) (h' : r ≤ (u : ℝ) / 2000) : In r (F.cell l u) := fun _ => by
  have n := N0
  have a := mul_le_mul_of_nonneg_right h n.le
  have a' := mul_le_mul_of_nonneg_right h' n.le
  constructor
  · refine (ndiv_lo (l * N) 2000).trans (le_trans (le_of_eq ?_) a); push_cast; ring
  · refine (a'.trans (le_of_eq ?_)).trans (ndiv_hi (u * N) 2000); push_cast; ring
theorem of_good {x : ℝ} {I : Iv} (h : In x I) (g : F.good I = true) : 0.001 < x := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 g
  have b := nn_iff.1 b
  change 0 ≤ I.lo * 1000 - ((N + 1 : ℕ) : ℤ) at b
  have b : ((N + 1 : ℕ) : ℝ) ≤ I.lo * 1000 := by exact_mod_cast sub_nonneg.1 b
  push_cast at b
  have n := N0
  refine lt_of_mul_lt_mul_right ?_ n.le
  linarith [(h a).1]
theorem of_chk (hC : C = (C' : ℝ) / (100000 : ℕ)) (hc : c = (c' : ℝ) / (1000000 : ℕ)) (g : F.chk b C' c' l u = true)
    (h : (l : ℝ) / 2000 ≤ r) (h' : r ≤ (u : ℝ) / 2000) : 0.001 < if b then gapH r C c else gapL r C c := by
  have R := in_cell h h'
  unfold F.chk at g
  cases b
  · exact of_good (in_gapL R (.rat hC) (.rat hc)) g
  · exact of_good (in_gapH R (.rat hC) (.rat hc)) g
theorem of_run (hC : C = (C' : ℝ) / (100000 : ℕ)) (hc : c = (c' : ℝ) / (1000000 : ℕ)) :
    ∀ (t : List ℕ) (l : ℕ), t ≠ [] → F.run b C' c' l t = true → (l : ℝ) / 2000 ≤ r → r ≤ ((l :: t).getLast (by simp) : ℕ) / (2000 : ℝ) →
      0.001 < if b then gapH r C c else gapL r C c
  | [], _, h, _, _, _ => absurd rfl h
  | [u], l, _, g, h, h' => of_chk hC hc (Bool.and_eq_true_iff.1 g).1 h (by simpa using h')
  | u :: v :: t, l, _, g, h, h' => by
    obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
    rcases le_total r ((u : ℝ) / 2000) with k | k
    · exact of_chk hC hc g1 h k
    · exact of_run hC hc (v :: t) u (by simp) g2 k (by simpa using h')
end
end Every.Band.Dual.Cert
