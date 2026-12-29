import Band.Mask.Main

/-! # The section of a sign at one bit: weights, norm and the identity of Peres -/
namespace Every.Band
open Real Finset Noise Every.Erasure OP
noncomputable section
variable {n : ℕ} {p r : ℝ} {a : Fin n → ℝ} {i : Fin n}

/-- The weights without `i`, the section at `x_i = 1`. -/
def bb (a : Fin n → ℝ) (i : Fin n) : Fin n → ℝ := restr a (univ.erase i)
def sec (a : Fin n → ℝ) (i : Fin n) (x : Cube n) : ℝ := Real.sign (a i + lin (bb a i) x)
/-- The coefficients of the odd part of the section, and of the even part. -/
def hc (a : Fin n → ℝ) (i : Fin n) (A : Finset (Fin n)) : ℝ := if i ∈ A then 0 else coeff (sgn a) A
def ec (a : Fin n → ℝ) (i : Fin n) (A : Finset (Fin n)) : ℝ := if i ∈ A then 0 else coeff (sgn a) (insert i A)

theorem lin_split (a : Fin n → ℝ) (i : Fin n) (x : Cube n) : lin a x = a i * sg (x i) + lin (bb a i) x := by
  have h : ∀ j, bb a i j * sg (x j) = if j ∈ univ.erase i then a j * sg (x j) else 0 := fun j => by simp only [bb, restr]; split_ifs <;> simp
  simp only [lin, h]; rw [← sum_filter, filter_mem_eq_inter, univ_inter, add_sum_erase univ (fun j => a j * sg (x j)) (mem_univ i)]

theorem bb_fl (a : Fin n → ℝ) (i : Fin n) (x : Cube n) : lin (bb a i) (fl i x) = lin (bb a i) x := by
  rw [lin_fl]; simp [bb, restr]

theorem sec_eq (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    sec a i x = (sgn a x + sgn a (fl i x)) / 2 + sg (x i) * (sgn a x - sgn a (fl i x)) / 2 := by
  have h : lin a (fl i x) = -(a i * sg (x i)) + lin (bb a i) x := by rw [lin_split a i, sg_fl, bb_fl]; simp
  rw [sgn, sgn, h, lin_split a i x, sec]
  cases x i <;> simp [sg] <;> ring

theorem coeff_fl (f : Cube n → ℝ) (A : Finset (Fin n)) : coeff (fun x => f (fl i x)) A = if i ∈ A then -coeff f A else coeff f A := by
  have h1 : coeff f A = Ex fun x => f (fl i x) * walsh A (fl i x) := (Ex_equiv (fl i) fun x => f x * walsh A x).symm
  split_ifs with h
  · rw [h1, ← Ex_neg]; exact Ex_congr fun x => by rw [walsh_fl h]; ring
  · rw [h1]; refine Ex_congr fun x => ?_
    congr 1; exact prod_congr rfl fun j hj => by rw [sg_fl, ite_eq_right (show j ≠ i from fun e => h (e ▸ hj))]

theorem coeff_h (a : Fin n → ℝ) (i : Fin n) (A : Finset (Fin n)) : coeff (fun x => (sgn a x + sgn a (fl i x)) / 2) A = hc a i A := by
  have h : coeff (fun x => (sgn a x + sgn a (fl i x)) / 2) A = 1 / 2 * coeff (sgn a) A + 1 / 2 * coeff (fun x => sgn a (fl i x)) A := by
    simp only [coeff]; rw [← Ex_mul_left, ← Ex_mul_left, ← Ex_add]; exact Ex_congr fun x => by ring
  rw [h, coeff_fl, hc]; split_ifs <;> ring

theorem coeff_sec (a : Fin n → ℝ) (i : Fin n) (A : Finset (Fin n)) : coeff (sec a i) A = hc a i A + ec a i A := by
  have h1 : coeff (sec a i) A = coeff (fun x => (sgn a x + sgn a (fl i x)) / 2) A + coeff (fun x => sg (x i) * (sgn a x - sgn a (fl i x)) / 2) A := by
    simp only [coeff]; rw [← Ex_add]; exact Ex_congr fun x => by rw [sec_eq]; ring
  rw [h1, coeff_h]; congr 1
  have h2 := Ex_equiv (fl i) fun x => sg (x i) * (sgn a x - sgn a (fl i x)) / 2 * walsh A x
  have hff : ∀ x, fl i (fl i x) = x := fun x => (fl i).left_inv x
  by_cases h : i ∈ A
  · rw [ec, ite_eq_left h]
    have h3 : ∀ x, sg (fl i x i) * (sgn a (fl i x) - sgn a (fl i (fl i x))) / 2 * walsh A (fl i x) = -(sg (x i) * (sgn a x - sgn a (fl i x)) / 2 * walsh A x) := fun x => by
      rw [walsh_fl h, hff, sg_fl, ite_eq_left rfl]; ring
    rw [Ex_congr h3, Ex_neg] at h2
    change Ex _ = 0; linarith
  · have h4 : ∀ x, sg (x i) * (sgn a x - sgn a (fl i x)) / 2 * walsh A x = 1 / 2 * (sgn a x * walsh (insert i A) x) - 1 / 2 * (sgn a (fl i x) * walsh (insert i A) x) := fun x => by
      rw [walsh, walsh, prod_insert h]; ring
    have h5 := coeff_fl (i := i) (sgn a) (insert i A)
    rw [ite_eq_left (mem_insert_self i A)] at h5
    rw [coeff, Ex_congr h4, Ex_sub, Ex_mul_left, Ex_mul_left]
    change 1 / 2 * coeff (sgn a) (insert i A) - 1 / 2 * coeff (fun x => sgn a (fl i x)) (insert i A) = _
    rw [h5, ec, ite_eq_right h]; ring

theorem pair_sum (i : Fin n) (F : Finset (Fin n) → ℝ) : ∑ A, F A = ∑ A, if i ∈ A then 0 else F A + F (insert i A) := by
  have k : ∀ F : Finset (Fin n) → ℝ, ∑ A, F A = ∑ t ∈ (univ.erase i).powerset, F t + ∑ t ∈ (univ.erase i).powerset, F (insert i t) := fun F => by
    have h := sum_powerset_insert (notMem_erase i univ) F
    rwa [insert_erase (mem_univ i), powerset_univ] at h
  rw [k, k fun A => if i ∈ A then 0 else F A + F (insert i A), ← sum_add_distrib]
  simp only [mem_insert_self, ite_true, sum_const_zero, add_zero]
  exact sum_congr rfl fun t ht => (ite_eq_right fun h => (mem_erase.1 (mem_powerset.1 ht h)).1 rfl).symm

theorem hc_even (a : Fin n → ℝ) (i : Fin n) {A : Finset (Fin n)} (h : Even A.card) : hc a i A = 0 := by
  rw [hc]; split_ifs
  · rfl
  · exact coeff_odd (sgn_opp a) h

theorem ec_odd (a : Fin n → ℝ) (i : Fin n) {A : Finset (Fin n)} (h : ¬ Even A.card) : ec a i A = 0 := by
  rw [ec]; split_ifs with hi
  · rfl
  · exact coeff_odd (sgn_opp a) (by rw [card_insert_of_notMem hi]; exact (Nat.not_even_iff_odd.1 h).add_one)

/-- `S_r(f) = r S_r(F) + (1-r) S_r(h)`. -/
theorem stab_sec (r : ℝ) (a : Fin n → ℝ) (i : Fin n) :
    stab r (sgn a) = r * stab r (sec a i) + (1 - r) * ∑ A : Finset (Fin n), r ^ A.card * hc a i A ^ 2 := by
  rw [stab, pair_sum i, stab, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  have h0 : hc a i A * ec a i A = 0 := by
    by_cases h : Even A.card
    · rw [hc_even a i h, zero_mul]
    · rw [ec_odd a i h, mul_zero]
  rw [coeff_sec, show (hc a i A + ec a i A) ^ 2 = hc a i A ^ 2 + ec a i A ^ 2 by linear_combination 2 * h0]
  by_cases h : i ∈ A
  · simp [hc, ec, h]
  · simp only [hc, ec, h, ite_false, card_insert_of_notMem h]; ring

/-- The odd part of the section has little energy. -/
theorem h_energy (ha : Strict a) (i : Fin n) (h : 1 / 2 ≤ |coeff (sgn a) {i}|) : ∑ A, hc a i A ^ 2 ≤ 1 / 2 := by
  have h1 : ∑ A, hc a i A ^ 2 = Ex fun x => ((sgn a x + sgn a (fl i x)) / 2) * ((sgn a x + sgn a (fl i x)) / 2) := by
    rw [parseval]; exact sum_congr rfl fun A _ => by rw [coeff_h]; ring
  have one : ∀ x, sgn a x = -1 ∨ sgn a x = 1 := fun x => by
    rcases lt_or_gt_of_ne (ha x) with h | h
    · exact .inl (Real.sign_of_neg h)
    · exact .inr (Real.sign_of_pos h)
  have h2 : ∀ s : ℝ, s = 1 ∨ s = -1 → ∑ A, hc a i A ^ 2 ≤ 1 - s * coeff (sgn a) {i} := fun s hs => by
    have e : 1 - s * coeff (sgn a) {i} = Ex fun x => 1 - s * (1 / 2 * (sgn a x * sg (x i)) - 1 / 2 * (sgn a (fl i x) * sg (x i))) := by
      have h5 := coeff_fl (i := i) (sgn a) {i}
      rw [ite_eq_left (mem_singleton_self i), coeff_single, coeff_single] at h5
      rw [Ex_sub, Ex_const, Ex_mul_left, Ex_sub, Ex_mul_left, Ex_mul_left, h5, coeff_single]; ring
    rw [h1, e]; refine Ex_mono fun x => ?_
    rcases one x with h | h <;> rcases one (fl i x) with h' | h' <;> rw [h, h'] <;> rcases hs with rfl | rfl <;> cases x i <;> norm_num [sg]
  rcases abs_cases (coeff (sgn a) {i}) with ⟨h3, _⟩ | ⟨h3, _⟩
  · have := h2 1 (.inl rfl); rw [h3] at h; linarith
  · have := h2 (-1) (.inr rfl); rw [h3] at h; linarith

/-- Peres for the section, with the visible sign of its linear part. -/
theorem peres_sec (p : ℝ) (ha : Strict a) (i : Fin n) : 1 - stab (1 - 2 * p) (sec a i) = 2 * EQ p fun I x => sec a i x * vis (bb a i) I x := by
  have h0 : ∀ x, a i + lin (bb a i) x ≠ 0 := fun x h => by
    cases hx : x i
    · refine ha (fl i x) ?_
      rw [lin_split a i, sg_fl, bb_fl]; simp only [hx, sg, ite_true, Bool.false_eq_true, ite_false]; linarith
    · refine ha x ?_
      rw [lin_split a i]; simp only [hx, sg, ite_true]; linarith
  rw [← stab_flip, ← EI_const (n := n) (p := p) 1, ← EI_sub, EQ, ← EI_mul_left]
  refine EI_congr fun I => ?_
  have hflip : ∀ x, vis (bb a i) I (flip I x) = -vis (bb a i) I x := fun x => by
    have e : restr (restr (bb a i) I) I = restr (bb a i) I := by funext j; simp only [restr]; split_ifs <;> rfl
    simp only [vis]; rw [lin_flip, e, show ∀ y : ℝ, y - 2 * y = -y by intro; ring, Real.sign_neg]
  have e : ∀ x, 1 - sec a i x * sec a i (flip I x) = sec a i x * vis (bb a i) I x - sec a i (flip I x) * vis (bb a i) I x := fun x => by
    have h := h0 (flip I x)
    simp only [sec, vis]; rw [lin_flip, ← add_sub_assoc] at h ⊢; rw [← sub_mul]; exact sign_flip_identity _ _ (h0 x) h
  have h := Ex_congr e
  have h' := Ex_equiv (flip I) fun x => sec a i x * vis (bb a i) I x
  simp only [hflip, mul_neg, Ex_neg] at h'
  rw [Ex_sub, Ex_const, Ex_sub] at h
  linarith
end
end Every.Band
