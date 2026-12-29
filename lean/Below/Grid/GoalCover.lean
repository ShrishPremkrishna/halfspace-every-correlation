import Below.Grid.Meet
import Below.Grid.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The covering of `.02 ≤ s ≤ .13`, `s ≤ d ≤ 1` by the rows

Between two neighbouring ends in `s` the rows that contain the whole interval are followed upwards in `d`, from below `s` to `1`. -/
namespace Every.Band.Grid.K

/-- One step upwards from `x`: the largest `e` of a row that contains `[p, q]` and begins at or below `x`. -/
def up1 (L : List Row) (p q x : ℕ) : ℕ :=
  L.foldr (fun r m => cond (and (and (Nat.ble r.a p) (Nat.ble q r.b)) (and (Nat.ble r.c x) (Nat.ble m r.e))) r.e m) x
def climb (L : List Row) (p q : ℕ) : ℕ → ℕ := Nat.rec (Nat.div p 10) fun _ x => up1 L p q x
/-- A row that contains `[p, q]` and `d = 1`. -/
def topOk (L : List Row) (p q : ℕ) : Bool := L.any fun r => and (and (Nat.ble r.a p) (Nat.ble q r.b)) (and (Nat.ble r.c 1000) (Nat.ble 1000 r.e))
/-- The ends in `s`, one after another. -/
def coverOk (L : List Row) : ℕ → List ℕ → Bool
  | _, [] => true
  | p, q :: t => and (and (Nat.ble 1000 (climb L p q 12)) (topOk L p q)) (coverOk L q t)

theorem up1_sound {L : List Row} {p q x : ℕ} {s d : ℝ} (h0 : (p : ℝ) / 10000 ≤ s) (h1 : s ≤ (q : ℝ) / 10000)
    (hx : d < (x : ℝ) / 1000 → ∃ r ∈ L, r.Mem s d) : ∀ L' : List Row, (∀ r ∈ L', r ∈ L) → d < (up1 L' p q x : ℝ) / 1000 → ∃ r ∈ L, r.Mem s d
  | [], _, h => hx h
  | r :: t, hL, h => by
    have ih := up1_sound h0 h1 hx t fun r' hr => hL r' (List.mem_cons_of_mem _ hr)
    change d < ((cond (and (and (Nat.ble r.a p) (Nat.ble q r.b)) (and (Nat.ble r.c x) (Nat.ble (up1 t p q x) r.e))) r.e (up1 t p q x) : ℕ) : ℝ) / 1000 at h
    cases c : and (and (Nat.ble r.a p) (Nat.ble q r.b)) (and (Nat.ble r.c x) (Nat.ble (up1 t p q x) r.e))
    · rw [c] at h; exact ih h
    · rw [c] at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at c
      obtain ⟨⟨c1, c2⟩, c3, -⟩ := c
      rcases lt_or_ge d ((x : ℝ) / 1000) with g | g
      · exact hx g
      · have c1 : (r.a : ℝ) ≤ p := by exact_mod_cast c1
        have c2 : (q : ℝ) ≤ r.b := by exact_mod_cast c2
        have c3 : (r.c : ℝ) ≤ x := by exact_mod_cast c3
        exact ⟨r, hL r List.mem_cons_self, by linarith, by linarith, by linarith, h.le⟩

theorem climb_sound {L : List Row} {p q : ℕ} {s d : ℝ} (h0 : (p : ℝ) / 10000 ≤ s) (h1 : s ≤ (q : ℝ) / 10000) (hd : s ≤ d) :
    ∀ m : ℕ, d < (climb L p q m : ℝ) / 1000 → ∃ r ∈ L, r.Mem s d
  | 0, h => by
    exfalso
    have : ((p / 10 : ℕ) : ℝ) * 10 ≤ p := by exact_mod_cast Nat.div_mul_le_self p 10
    change d < ((p / 10 : ℕ) : ℝ) / 1000 at h
    linarith
  | m + 1, h => up1_sound h0 h1 (climb_sound h0 h1 hd m) L (fun _ h => h) h

theorem cover_sound {L : List Row} : ∀ (t : List ℕ) (p : ℕ), coverOk L p t = true → ∀ {s d : ℝ}, (p : ℝ) / 10000 ≤ s → (∃ q ∈ t.getLast?, s ≤ (q : ℝ) / 10000) →
    s ≤ d → d ≤ 1 → ∃ r ∈ L, r.Mem s d
  | [], _, _, _, _, _, ⟨q, hq, _⟩, _, _ => by simp at hq
  | q :: t, p, h, s, d, h0, ⟨q', hq, h1⟩, hd, d1 => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a, a'⟩ := Bool.and_eq_true_iff.1 a
    rcases le_or_gt s ((q : ℝ) / 10000) with c | c
    · rcases d1.lt_or_eq with e | e
      · have a : (1000 : ℝ) ≤ climb L p q 12 := by exact_mod_cast Nat.le_of_ble_eq_true a
        exact climb_sound h0 c hd 12 (by linarith)
      · obtain ⟨r, hr, k⟩ := List.any_eq_true.1 a'
        simp only [Bool.and_eq_true, Nat.ble_eq] at k
        obtain ⟨⟨c1, c2⟩, c3, c4⟩ := k
        have c1 : (r.a : ℝ) ≤ p := by exact_mod_cast c1
        have c2 : (q : ℝ) ≤ r.b := by exact_mod_cast c2
        have c3 : (r.c : ℝ) ≤ 1000 := by exact_mod_cast c3
        have c4 : (1000 : ℝ) ≤ r.e := by exact_mod_cast c4
        exact ⟨r, hr, by linarith, by linarith, by linarith, by linarith⟩
    · rcases t with _ | ⟨q2, t⟩
      · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hq
        rw [hq] at c; exact absurd h1 (not_le.2 c)
      · exact cover_sound (q2 :: t) q b c.le ⟨q', by simpa using hq, h1⟩ hd d1

theorem rows_ok : coverOk rows 200 [231, 262, 293, 325, 387, 450, 487, 525, 600, 675, 750, 812, 875, 937, 1000, 1050, 1075, 1100, 1125, 1150, 1175, 1200, 1225, 1250, 1275, 1287, 1300] = true := by
  decide +kernel

/-- **The covering.** -/
theorem covering : Covering rows := fun _ _ s0 s1 h d1 =>
  cover_sound _ 200 rows_ok (by norm_num at s0 ⊢; exact s0) ⟨1300, by simp, by norm_num at s1 ⊢; exact s1⟩ h d1

end Every.Band.Grid.K
