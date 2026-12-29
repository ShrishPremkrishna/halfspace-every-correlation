import Band.Dual.Interfaces
import Band.Cells
import Band.Basic

/-! # The last slopes of the eleven rows, from the table of cells -/
namespace Every.Band.Dual
open Real Finset Noise Every.Erasure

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

/-- A row in whole numbers: ends (1/1000), cap (1/10^5), slope (1/10^7), first cell, number of cells. -/
structure RowN where
  l : ℕ
  u : ℕ
  C : ℕ
  c : ℕ
  a : ℕ
  k : ℕ
def rowsN : List RowN := [⟨500, 600, 500, 74750, 0, 20⟩, ⟨600, 635, 400, 76710, 20, 7⟩, ⟨635, 650, 400, 76710, 27, 3⟩, ⟨650, 707, 400, 92200, 30, 12⟩,
  ⟨707, 750, 400, 111210, 42, 9⟩, ⟨750, 800, 300, 113700, 51, 10⟩, ⟨800, 830, 245, 122580, 61, 6⟩, ⟨830, 850, 205, 120570, 67, 4⟩,
  ⟨850, 875, 165, 120860, 71, 5⟩, ⟨875, 890, 130, 115460, 76, 3⟩, ⟨890, 900, 110, 112420, 79, 2⟩]
def RowN.same (m : RowN) (w : DRow) : Prop := w.l = (m.l : ℚ) / 1000 ∧ w.u = (m.u : ℚ) / 1000 ∧ w.C = (m.C : ℚ) / 10 ^ 5 ∧ w.c = (m.c : ℚ) / 10 ^ 7

theorem same_of {w : DRow} (hw : w ∈ drows) : ∃ m ∈ rowsN, m.same w := by
  have h : List.Forall₂ (fun w m => RowN.same m w) drows rowsN := by
    unfold drows rowsN
    repeat' constructor
    all_goals norm_num
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
  have := h.length_eq
  exact ⟨rowsN[i], List.getElem_mem _, h.get hi (by omega)⟩

def cellTest (m : RowN) (z : Cell) : Bool :=
  decide (z.c2 = m.C) && decide (z.l < z.u) && decide (z.u ≤ 900) && decide (1 ≤ z.l) && decide (z.X2 < m.c) &&
    decide (z.R2 ^ 2 * (1000000 - z.l ^ 2) * 10000 < 25464 * z.l ^ 2 * (m.c - z.X2) ^ 2)
theorem rows_ok : rowsN.all (fun m => cov m.l m.u ((cells.drop m.a).take m.k) && decide (m.l < m.u) && ((cells.drop m.a).take m.k).all (cellTest m)) = true := by decide +kernel

theorem slopeD (hP : PolarTab) (hX : ChiTab) : SlopeD := by
  intro w hw r hl hu
  obtain ⟨m, hm, e1, e2, e5, e6⟩ := same_of hw
  rw [e1] at hl; rw [e2] at hu
  push_cast at hl hu
  have h := List.all_eq_true.1 rows_ok m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨z, hz, hr⟩ := cov_find _ _ h.1.1 h.1.2 r hl hu
  have ht := List.all_eq_true.1 h.2 z hz
  have hz' : z ∈ cells := List.mem_of_mem_drop (List.mem_of_mem_take hz)
  simp only [cellTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨t2, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩ := ht
  refine ⟨(z.R2 : ℝ) / 10 ^ 7 + 2 * k0 * sig r * ((z.X2 : ℝ) / 10 ^ 7), ?_, ?_⟩
  · have := joint_of (hP z hz' r hr).2.2 (hX z hz' r hr).2.2
    rw [e5, ← t2]; push_cast; exact this
  · have l1 : (1 : ℝ) ≤ z.l := by exact_mod_cast t5
    have u1 : (z.u : ℝ) ≤ 900 := by exact_mod_cast t4
    have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    have r1 : r ≤ 0.9 := hr.2.trans (by rw [div_le_iff₀ (by norm_num)]; linarith)
    have hc : (z.X2 : ℝ) < m.c := by exact_mod_cast t6
    have hs : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith only [r0, r1])
    have hs2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith only [r0, r1])
    have hk : (0.6366 : ℝ) ≤ k0 ^ 2 := by
      rw [k0_sq, le_div_iff₀ pi_pos]; linarith [pi_lt_d4]
    have k0' : 0 < k0 := sqrt_pos.2 (by positivity)
    have ln : z.l ^ 2 ≤ 1000000 := by nlinarith only [t3, t4]
    have h7 : (z.R2 : ℝ) ^ 2 * (1000000 - z.l ^ 2) * 10000 < 25464 * z.l ^ 2 * (m.c - z.X2) ^ 2 := by
      have := (Nat.cast_lt (α := ℝ)).2 t7
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ln, Nat.cast_sub t6.le] at this
      push_cast at this; exact this
    have hrl : (z.l : ℝ) ^ 2 ≤ 1000000 * r ^ 2 := by
      have := hr.1; rw [div_le_iff₀ (by norm_num)] at this; nlinarith only [this, l1]
    set y : ℝ := m.c - z.X2
    have y0 : 0 < y := sub_pos.2 hc
    have key : (z.R2 : ℝ) * √(1 - r ^ 2) < 2 * k0 * r * y := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, hs2, show (2 * k0 * r * y) ^ 2 = 4 * k0 ^ 2 * (r ^ 2 * y ^ 2) by ring]
      have a1 : (z.R2 : ℝ) ^ 2 * (1000000 - 1000000 * r ^ 2) * 10000 ≤ (z.R2 : ℝ) ^ 2 * (1000000 - z.l ^ 2) * 10000 := by gcongr
      have a2 : 25464 * (z.l : ℝ) ^ 2 * y ^ 2 ≤ 25464 * (1000000 * r ^ 2) * y ^ 2 := by gcongr
      have a3 := mul_le_mul_of_nonneg_right hk (show 0 ≤ r ^ 2 * y ^ 2 by positivity)
      nlinarith only [h7, a1, a2, a3]
    have key2 : (z.R2 : ℝ) < 2 * k0 * sig r * y := by
      rw [show 2 * k0 * sig r * y = 2 * k0 * r * y / √(1 - r ^ 2) by unfold sig; ring, lt_div_iff₀ hs]; exact key
    rw [e6]; push_cast
    have : (z.R2 : ℝ) + 2 * k0 * sig r * z.X2 < 2 * k0 * sig r * m.c := by
      have : 2 * k0 * sig r * y = 2 * k0 * sig r * m.c - 2 * k0 * sig r * z.X2 := by simp only [y]; ring
      linarith
    linarith
end Every.Band.Dual
