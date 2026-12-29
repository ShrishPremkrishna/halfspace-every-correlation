import Band.Fifteen.RunSound
import Band.Fifteen.Tab1
import Band.Fifteen.Tab2
import Band.Fifteen.Tab3
import Band.Fifteen.Tab4
import Band.Fifteen.Tab5
import Band.Fifteen.Tab6
import Band.Fifteen.Tab7

/-!
# The second cap

`cap2: Fifteen → Cap0 → PolarTab → ChiTab → Cap2`.
-/
namespace Every.Band
open Real Finset Noise Every.Erasure _root_.Every.Band.Fix

/-! ## Finding the cell -/

def cov : ℕ → ℕ → List Cell → Bool
  | a, b, [] => decide (a = b)
  | a, b, z :: zs => decide (z.l = a) && decide (a < z.u) && cov z.u b zs

theorem cov_find {b : ℕ} (zs : List Cell) : ∀ a, cov a b zs = true → a < b → ∀ r : ℝ, (a : ℝ) / 1000 ≤ r → r ≤ (b : ℝ) / 1000 → ∃ z ∈ zs, z.mem r := by
  induction zs with
  | nil => intro a h h1; simp only [cov, decide_eq_true_eq] at h; omega
  | cons z zs ih =>
    intro a h h1 r hr hr'
    simp only [cov, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    rcases le_total r ((z.u : ℝ) / 1000) with hc | hc
    · exact ⟨z, List.mem_cons_self, hr, hc⟩
    · rcases lt_or_ge z.u b with hb | hb
      · obtain ⟨w, hw, hm⟩ := ih _ h3 hb r hc hr'
        exact ⟨w, List.mem_cons_of_mem _ hw, hm⟩
      · refine ⟨z, List.mem_cons_self, hr, hr'.trans ?_⟩
        gcongr

/-- A row in whole numbers: ends, caps, slope, first cell, number of cells. -/
structure RowN where
  l : ℕ
  u : ℕ
  C0 : ℕ
  C1 : ℕ
  C2 : ℕ
  c : ℕ
  a : ℕ
  k : ℕ

def rowsN : List RowN := [⟨500, 600, 500, 500, 500, 77000, 0, 20⟩, ⟨600, 650, 1000, 480, 400, 112000, 20, 10⟩, ⟨650, 707, 1100, 480, 400, 112000, 30, 12⟩,
  ⟨707, 750, 1500, 480, 400, 112000, 42, 9⟩, ⟨750, 800, 2100, 480, 300, 114000, 51, 10⟩, ⟨800, 830, 2400, 450, 245, 123000, 61, 6⟩,
  ⟨830, 850, 2500, 390, 205, 123000, 67, 4⟩, ⟨850, 875, 2600, 330, 165, 123000, 71, 5⟩, ⟨875, 890, 2600, 280, 130, 123000, 76, 3⟩,
  ⟨890, 900, 2600, 250, 110, 123000, 79, 2⟩]

def RowN.same (m : RowN) (w : Row) : Prop := w.l = (m.l : ℚ) / 1000 ∧ w.u = (m.u : ℚ) / 1000 ∧ w.C0 = (m.C0 : ℚ) / 10 ^ 5 ∧ w.C1 = (m.C1 : ℚ) / 10 ^ 5 ∧
  w.C2 = (m.C2 : ℚ) / 10 ^ 5 ∧ w.c = (m.c : ℚ) / 10 ^ 7

theorem same_of {w : Row} (hw : w ∈ rows) : ∃ m ∈ rowsN, m.same w := by
  have h : List.Forall₂ (fun w m => RowN.same m w) rows rowsN := by
    unfold rows rowsN
    repeat' constructor
    all_goals norm_num
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
  have := h.length_eq
  exact ⟨rowsN[i], List.getElem_mem _, h.get hi (by omega)⟩

/-- Everything finite about the rows and the cells. -/
def cellTest (m : RowN) (z : Cell) : Bool :=
  decide (z.c0 = m.C0) && decide (z.c1 = m.C1) && decide (z.c2 = m.C2) && decide (z.l < z.u) && decide (z.u ≤ 900) && decide (1 ≤ z.l) && decide (z.X2 < m.c) &&
    decide (z.R2 ^ 2 * (1000000 - z.l ^ 2) * 10000 < 25464 * z.l ^ 2 * (m.c - z.X2) ^ 2)
theorem rows_ok : rowsN.all (fun m => cov m.l m.u ((cells.drop m.a).take m.k) && decide (m.l < m.u) && ((cells.drop m.a).take m.k).all (cellTest m)) = true := by decide +kernel
theorem tabs_ok : (rowsN.drop 1).all (fun m => decide (20 ≤ m.a) && decide (600 ≤ m.l)) = true := by decide +kernel
theorem low_cells : (cells.drop 20).all (fun z => decide (600 ≤ z.l)) = true := by decide +kernel

theorem find {m : RowN} (hm : m ∈ rowsN) {r : ℝ} (h1 : (m.l : ℝ) / 1000 ≤ r) (h2 : r ≤ (m.u : ℝ) / 1000) :
    ∃ z ∈ (cells.drop m.a).take m.k, z.mem r ∧ cellTest m z = true := by
  have h := List.all_eq_true.1 rows_ok m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨z, hz, hr⟩ := cov_find _ _ h.1.1 h.1.2 r h1 h2
  exact ⟨z, hz, hr, List.all_eq_true.1 h.2 z hz⟩

/-! ## The second cap -/

theorem table {z : Cell} (hz : z ∈ cells.drop 20) (i : Bool) : ∃ Y l, rowOk z i Y l = true := by
  have e : cells.drop 20 = (cells.drop 20).take 9 ++ ((cells.drop 29).take 9 ++ ((cells.drop 38).take 9 ++ ((cells.drop 47).take 9 ++ ((cells.drop 56).take 9 ++
    ((cells.drop 65).take 9 ++ (cells.drop 74).take 7))))) := rfl
  rw [e] at hz
  simp only [List.mem_append] at hz
  rcases hz with h | h | h | h | h | h | h
  exacts [all2_row tab1 z h i, all2_row tab2 z h i, all2_row tab3 z h i, all2_row tab4 z h i, all2_row tab5 z h i, all2_row tab6 z h i, all2_row tab7 z h i]

/-- One use of `Fifteen`. -/
theorem step (hF : Fifteen) (hP : PolarTab) (hX : ChiTab) {z : Cell} (hz : z ∈ cells.drop 20) (hu : z.l < z.u) (hu9 : z.u ≤ 900) (i : Bool) {r : ℝ} (hr : z.mem r)
    {n : ℕ} {a : Fin n → ℝ} (ha : Failure r a) (hB : BB a ≤ (cC z i : ℝ) / 10 ^ 5) : BB a ≤ (cN z i : ℝ) / 10 ^ 5 := by
  have l6 : 600 ≤ z.l := by simpa using List.all_eq_true.1 low_cells z hz
  obtain ⟨Y, l, h⟩ := table hz i
  obtain ⟨p1, p2, p3, P, q1, q2, q3, q4, q5, q6⟩ := row_sound h l6 hu hu9 hr
  have hz' : z ∈ cells := List.mem_of_mem_drop hz
  have l6' : (600 : ℝ) ≤ z.l := by exact_mod_cast l6
  have u9' : (z.u : ℝ) ≤ 900 := by exact_mod_cast hu9
  have r0 : 3 / 5 ≤ r := le_trans (by linarith) hr.1
  have r1 : r ≤ 9 / 10 := hr.2.trans (by linarith)
  have hJ : Joint r ((cC z i : ℝ) / 10 ^ 5) ((cR z i : ℝ) / 10 ^ 7 + 2 * k0 * sig r * ((cX z i : ℝ) / 10 ^ 7)) := by
    cases i
    · exact joint_of (hP z hz' r hr).1 (hX z hz' r hr).1
    · exact joint_of (hP z hz' r hr).2.1 (hX z hz' r hr).2.1
  have h4 : √√((cC z i : ℝ) / 10 ^ 5) ^ 4 = (cC z i : ℝ) / 10 ^ 5 := by
    rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity)]
  have := hF n a r _ _ P _ r0 r1 ha hB p1 h4 p2 q1 hJ p3 q2 q3 q4
  rw [mul_comm] at this
  exact le_of_mul_le_mul_right (this.trans q6) q5

theorem cap2 (hF : Fifteen) (h0 : Cap0) (hP : PolarTab) (hX : ChiTab) : Cap2 := by
  intro w hw n a r hr hl hu ha
  have hB := h0 w hw n a r hr hl hu ha
  obtain ⟨m, hm, e1, e2, e3, e4, e5, -⟩ := same_of hw
  rw [e1] at hl; rw [e2] at hu
  push_cast at hl hu
  rw [e3] at hB; rw [e5]
  push_cast at hB ⊢
  obtain ⟨z, hz, hz2, ht⟩ := find hm hl hu
  simp only [cellTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, -⟩, -⟩, -⟩ := ht
  rcases List.mem_cons.1 (show m ∈ _ :: rowsN.drop 1 from hm) with rfl | hm'
  · exact hB
  · have h20 := List.all_eq_true.1 tabs_ok m hm'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h20
    have hz3 : z ∈ cells.drop 20 := by
      have := List.mem_of_mem_take hz
      rw [show m.a = 20 + (m.a - 20) by omega, ← List.drop_drop] at this
      exact List.mem_of_mem_drop this
    rw [← t0] at hB; rw [← t2]
    exact step hF hP hX hz3 t3 t4 true hz2 ha (step hF hP hX hz3 t3 t4 false hz2 ha hB)

end Every.Band
