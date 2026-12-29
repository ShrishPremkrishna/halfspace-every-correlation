import Below.Price.Rec

/-! # Polynomials in the power sums as lists, for the kernel. A monomial is the list of its indices, `p_1 = 1` is left out -/
namespace Every.Band.Price
open Finset
abbrev Pol := List (List ℕ × ℚ)
def insP (e : ℕ) : List ℕ → List ℕ
  | [] => [e]
  | a :: l => bif Nat.ble a e then e :: a :: l else a :: insP e l
def mulp (e : ℕ) (l : List ℕ) : List ℕ := bif Nat.beq e 1 then l else insP e l
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => and (Nat.beq a b) (eqL l m)
  | _, _ => false
def add1 (m : List ℕ) (a : ℚ) : Pol → Pol
  | [] => [(m, a)]
  | t :: q => bif eqL m t.1 then (t.1, t.2 + a) :: q else t :: add1 m a q
/-- `r + c p_e q`. -/
def acc (c : ℚ) (e : ℕ) : Pol → Pol → Pol
  | [], r => r
  | t :: q, r => acc c e q (add1 (mulp e t.1) (c * t.2) r)
def isZ (q : Pol) : Bool := q.all fun t => decide (t.2 = 0)
def sm (F : ℕ → Pol → Pol) : ℕ → Pol → Pol
  | 0, r => r
  | n + 1, r => sm F n (F n r)

noncomputable section
def mon (p : ℕ → ℝ) (l : List ℕ) : ℝ := (l.map p).prod
def ev (p : ℕ → ℝ) (q : Pol) : ℝ := (q.map fun t => (t.2 : ℝ) * mon p t.1).sum
variable {p : ℕ → ℝ}

theorem ev_nil : ev p [] = 0 := rfl
theorem ev_cons (t : List ℕ × ℚ) (q : Pol) : ev p (t :: q) = (t.2 : ℝ) * mon p t.1 + ev p q := by simp [ev]
theorem mon_ins (e : ℕ) : ∀ l, mon p (insP e l) = p e * mon p l
  | [] => by simp [insP, mon]
  | a :: l => by
    have ih := mon_ins e l
    rw [insP]; cases Nat.ble a e
    · simp only [Bool.cond_false, mon, List.map_cons, List.prod_cons] at ih ⊢; rw [ih]; ring
    · simp only [Bool.cond_true, mon, List.map_cons, List.prod_cons]
theorem mon_mulp (h1 : p 1 = 1) (e : ℕ) (l : List ℕ) : mon p (mulp e l) = p e * mon p l := by
  rw [mulp]; cases h : Nat.beq e 1
  · exact mon_ins e l
  · rw [Nat.eq_of_beq_eq_true h, h1, one_mul]; rfl
theorem eqL_eq : ∀ l m, eqL l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [Nat.eq_of_beq_eq_true h1, eqL_eq l m h2]
theorem ev_add1 (m : List ℕ) (a : ℚ) : ∀ q, ev p (add1 m a q) = a * mon p m + ev p q
  | [] => by rw [add1, ev_cons]
  | t :: q => by
    rw [add1]; cases h : eqL m t.1
    · rw [Bool.cond_false, ev_cons, ev_cons, ev_add1 m a q]; ring
    · rw [Bool.cond_true, ev_cons, ev_cons, eqL_eq _ _ h]; push_cast; ring
theorem ev_acc (h1 : p 1 = 1) (c : ℚ) (e : ℕ) : ∀ q r, ev p (acc c e q r) = c * (p e * ev p q) + ev p r
  | [], r => by rw [acc, ev_nil]; ring
  | t :: q, r => by rw [acc, ev_acc h1 c e q, ev_add1, mon_mulp h1, ev_cons]; push_cast; ring
theorem ev_isZ : ∀ q, isZ q = true → ev p q = 0
  | [], _ => rfl
  | t :: q, h => by
    rw [isZ, List.all_cons, Bool.and_eq_true_iff] at h
    rw [ev_cons, of_decide_eq_true h.1, ev_isZ q h.2]; simp
theorem ev_sm {F : ℕ → Pol → Pol} {g : ℕ → ℝ} : ∀ n r, (∀ i < n, ∀ r, ev p (F i r) = g i + ev p r) → ev p (sm F n r) = ∑ i ∈ range n, g i + ev p r
  | 0, r, _ => by simp [sm]
  | n + 1, r, h => by rw [sm, ev_sm n _ fun i hi => h i (by omega), h n (by omega), sum_range_succ]; ring

/-! ## Bounds -/
def pos (σ : ℚ) (q : Pol) : ℚ := (q.map fun t => bif decide (t.2 ≤ 0) then 0 else t.2 * σ ^ (t.1.sum - 2)).sum
def wt2 (q : Pol) : Bool := q.all fun t => or (decide (t.2 ≤ 0)) (Nat.ble 2 t.1.sum)
def okm (q : Pol) : Bool := q.all fun t => t.1.all fun e => Nat.ble 2 e

theorem mon_bd {s : ℝ} (hs : 0 ≤ s) (hp : ∀ e, 2 ≤ e → 0 ≤ p e ∧ p e ≤ s ^ e) : ∀ l : List ℕ, (l.all fun e => Nat.ble 2 e) = true → 0 ≤ mon p l ∧ mon p l ≤ s ^ l.sum
  | [], _ => by simp [mon]
  | a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true_iff] at h
    have ih := mon_bd hs hp l h.2
    have ha := hp a (Nat.le_of_ble_eq_true h.1)
    simp only [mon, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    exact ⟨mul_nonneg ha.1 ih.1, by rw [pow_add]; exact mul_le_mul ha.2 ih.2 ih.1 (by positivity)⟩

theorem ev_pos {s : ℝ} {σ : ℚ} (hs : 0 ≤ s) (hσ : s ≤ σ) (hp : ∀ e, 2 ≤ e → 0 ≤ p e ∧ p e ≤ s ^ e) : ∀ q, okm q = true → wt2 q = true → ev p q ≤ pos σ q * s ^ 2
  | [], _, _ => by simp [ev, pos]
  | t :: q, h, h' => by
    rw [okm, List.all_cons, Bool.and_eq_true_iff] at h
    rw [wt2, List.all_cons, Bool.and_eq_true_iff] at h'
    have ih := ev_pos hs hσ hp q h.2 h'.2
    have m := mon_bd hs hp t.1 h.1
    have e : pos σ (t :: q) = (bif decide (t.2 ≤ 0) then 0 else t.2 * σ ^ (t.1.sum - 2)) + pos σ q := by simp [pos]
    rw [ev_cons, e]
    have key : (t.2 : ℝ) * mon p t.1 ≤ ((bif decide (t.2 ≤ 0) then 0 else t.2 * σ ^ (t.1.sum - 2) : ℚ) : ℝ) * s ^ 2 := by
      by_cases c : t.2 ≤ 0
      · rw [decide_eq_true c, Bool.cond_true, Rat.cast_zero, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast c) m.1
      · have h2 : 2 ≤ t.1.sum := by
          have := h'.1; rw [decide_eq_false c, Bool.false_or] at this; exact Nat.le_of_ble_eq_true this
        have c0 : (0 : ℝ) ≤ t.2 := by exact_mod_cast (not_le.1 c).le
        rw [decide_eq_false c, Bool.cond_false]; push_cast
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (m.2.trans ?_) c0
        rw [show s ^ t.1.sum = s ^ (t.1.sum - 2) * s ^ 2 by rw [← pow_add]; congr 1; omega]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hσ _) (sq_nonneg _)
    push_cast at key ⊢; linarith

/-! ## Truncated series -/
end
def conv (l m : List ℚ) : List ℚ := (List.range 6).map fun i => ((List.range (i + 1)).map fun j => l.getD j 0 * m.getD (i - j) 0).sum
noncomputable section
def Rep (l : List ℚ) (f : PowerSeries ℝ) : Prop := ∀ i < 6, PowerSeries.coeff i f = ((l.getD i 0 : ℚ) : ℝ)
theorem Rep.mul {l m : List ℚ} {f g : PowerSeries ℝ} (h : Rep l f) (h' : Rep m g) : Rep (conv l m) (f * g) := fun i hi => by
  rw [conv, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : ∀ (F : ℕ → ℚ) k, ((List.range k).map F).sum = ∑ j ∈ range k, F j := fun F k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [e]; push_cast
  exact sum_congr rfl fun j hj => by have := mem_range.1 hj; rw [h j (by omega), h' (i - j) (by omega)]
end
end Every.Band.Price
