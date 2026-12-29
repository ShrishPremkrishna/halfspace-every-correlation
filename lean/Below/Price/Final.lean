import Below.Price.Lev
import Below.Price.Mom5
import Below.Price.Dis
import Below.Grid.Interfaces

/-! # The finite scalar price -/
namespace Every.Band.Price
open Real Finset Noise Every.Erasure Every.Band.Copy Every.Band.Small Every.Band.Grid
open scoped Nat
/-- The errors of the moments, `em` of Mom5. -/
def emq (h : ℕ) : ℚ := [0, 335 / 10000, 14 / 1000, 65 / 10000, 45 / 10000, 25 / 10000].getD h 0
/-- The price of a level over `(2 / π) B` without the disagreement, for `s ≤ σ`; and the weight of `x - κ`. -/
def prq (m : ℕ) (σ : ℚ) : ℚ := pos σ (scp m) + 2 * ((List.range m).map fun h => Wq m (h + 1) * (emq (h + 1) * σ ^ min (h + 1) 4)).sum
def abq (q : Pol) : ℚ := (q.map fun t => |t.2| * (13 / 100) ^ t.1.sum).sum
def xiq (m : ℕ) : ℚ := Wq m 0 + dq m * abq (tb 1 m)

theorem oks : ∀ m < 6, 3 ≤ m → (okm (scp m) && wt2 (scp m) && okm (tb 1 m)) = true := by decide +kernel
theorem prq_ok : prq 3 (13 / 100) ≤ 0.0722 ∧ prq 3 (1 / 10) ≤ 0.0511 ∧ prq 4 (1 / 10) ≤ 0.1589 ∧ prq 3 (45 / 1000) ≤ 0.0204 ∧ prq 4 (45 / 1000) ≤ 0.0523 ∧ prq 5 (45 / 1000) ≤ 0.0988 := by decide +kernel
theorem xiq_ok : xiq 3 ≤ 0.4 ∧ xiq 4 ≤ 0.4 ∧ xiq 5 ≤ 0.4 := by decide +kernel

noncomputable section
variable {n : ℕ}

theorem ev_abq {p : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (s1 : s ≤ 0.13) (hp : ∀ e, 2 ≤ e → 0 ≤ p e ∧ p e ≤ s ^ e) : ∀ q, okm q = true → |ev p q| ≤ abq q
  | [], _ => by simp [ev, abq]
  | t :: q, h => by
    rw [okm, List.all_cons, Bool.and_eq_true_iff] at h
    have ih := ev_abq hs s1 hp q h.2
    have m := mon_bd hs hp t.1 h.1
    have e : abq (t :: q) = |t.2| * (13 / 100) ^ t.1.sum + abq q := by simp [abq]
    rw [ev_cons, e]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg m.1]
    exact mul_le_mul_of_nonneg_left (m.2.trans (pow_le_pow_left₀ hs (by norm_num at s1 ⊢; exact s1) _)) (abs_nonneg _)

theorem gm_eq {h k : ℕ} : gm h k = (gq h k : ℝ) := by
  rw [gm, gq]
  by_cases c : k ≤ h + 1
  · rw [ite_eq_left c, Nat.ble_eq_true_of_le c, Bool.cond_true]; push_cast; rw [sg_eq, dq_eq]
  · rw [ite_eq_right c, show Nat.ble k (h + 1) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact c, Bool.cond_false]; push_cast; rw [sg_eq, dq_eq]
theorem em_eq {h : ℕ} (h1 : 1 ≤ h) (h5 : h ≤ 5) : em h = (emq h : ℝ) := by
  interval_cases h <;> norm_num [em, emq]

/-- What is used of the direction. -/
theorem ps_bd {v : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s) (hvs : ∀ i, v i ^ 2 ≤ s) (hB : B4 v = s ^ 2) (e : ℕ) (he : 2 ≤ e) : 0 ≤ ps v e ∧ ps v e ≤ s ^ e := by
  refine ⟨sum_nonneg fun i _ => by positivity, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 2 := ⟨e - 2, by omega⟩
  calc ps v (j + 2) ≤ ∑ i, s ^ j * v i ^ 4 := sum_le_sum fun i _ => by
        rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hvs i) j) (le_of_eq (by ring)) (by positivity) (by positivity)
    _ = s ^ (j + 2) := by rw [← mul_sum, pow_add, ← hB, B4]

/-- One level in numbers. -/
theorem lev_num {f : Cube n → ℝ} {v : Fin n → ℝ} {s x : ℝ} (hv : ∑ i, v i ^ 2 = 1) (s0 : 0 < s) (s1 : s ≤ 0.13) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s)
    (hf : ∀ i, Noise.coeff f {i} = x * v i) (hx : k0 ≤ x) {m : ℕ} (h3 : 3 ≤ m) (h5 : m ≤ 5) {σ u : ℚ} (hσ : s ≤ σ) (hu : prq m σ ≤ u) (hX : xiq m ≤ 0.4) {c : ℝ} (hc : DisM f v m ≤ c * s ^ 2) :
    scal f v (2 * m + 1) - aj (2 * m + 1) ≤ (0.63662 * u + c) * s ^ 2 + 0.64 * (x - k0) := by
  have hp := ps_bd s0.le hvs hB
  obtain ⟨o12, o3⟩ := Bool.and_eq_true_iff.1 (oks m (by omega) h3)
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 o12
  have L := level (η := fun h => (emq h : ℝ) * s ^ min h 4 * s ^ 2) hv hf hx h3 h5 fun h hh => by
    have hh' := mem_Icc.1 hh
    have := mom5 s0 s1 hB hvs hv hh'.1 (hh'.2.trans h5)
    simp only [gm_eq, em_eq hh'.1 (hh'.2.trans h5)] at this
    exact this
  have a1 := ev_pos s0.le hσ hp _ o1 o2
  have eq0 : ∀ h, 0 ≤ emq h := fun h => by
    rcases Nat.lt_or_ge h 6 with c | c
    · interval_cases h <;> norm_num [emq]
    · rw [emq, List.getD_eq_default _ _ (by simpa using c)]
  have a2 : ∑ h ∈ Icc 1 m, Wm m h * ((emq h : ℝ) * s ^ min h 4 * s ^ 2) ≤ ((((List.range m).map fun h => Wq m (h + 1) * (emq (h + 1) * σ ^ min (h + 1) 4)).sum : ℚ) : ℝ) * s ^ 2 := by
    have e : ∀ (F : ℕ → ℚ) k, ((List.range k).map F).sum = ∑ j ∈ range k, F j := fun F k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
    rw [e, show Icc 1 m = Ico 1 (m + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel, Rat.cast_sum, sum_mul]
    refine sum_le_sum fun h _ => ?_
    have w := Wm_pos m (h + 1)
    have e0 : (0 : ℝ) ≤ emq (h + 1) := by exact_mod_cast eq0 _
    push_cast
    rw [Wq_eq, add_comm 1 h, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le hσ _) e0) w.le) (sq_nonneg _)
  have a3 : ev (ps v) (scp m) + 2 * ∑ h ∈ Icc 1 m, Wm m h * ((emq h : ℝ) * s ^ min h 4 * s ^ 2) ≤ u * s ^ 2 := by
    have h1 : ((prq m σ : ℚ) : ℝ) ≤ u := by exact_mod_cast hu
    rw [prq] at h1; push_cast at h1
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    push_cast at a2 this; linarith
  have K1 : 2 / π ≤ 0.63662 := by rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d6]
  have u0 : (0 : ℝ) ≤ u := by
    have : 0 ≤ prq m σ := by
      have σ0 : 0 ≤ σ := by exact_mod_cast s0.le.trans hσ
      refine add_nonneg (List.sum_nonneg fun a ha => ?_) (mul_nonneg (by norm_num) (List.sum_nonneg fun a ha => ?_))
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
        by_cases c : t.2 ≤ 0
        · rw [decide_eq_true c, Bool.cond_true]
        · rw [decide_eq_false c, Bool.cond_false]; exact mul_nonneg (not_le.1 c).le (by positivity)
      · obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha
        have w : (0 : ℚ) ≤ Wq m (h + 1) := by exact_mod_cast (Wq_eq m (h + 1)).symm ▸ (Wm_pos m (h + 1)).le
        have := eq0 (h + 1); positivity
    exact_mod_cast this.trans hu
  have a4 : 2 / π * (ev (ps v) (scp m) + 2 * ∑ h ∈ Icc 1 m, Wm m h * ((emq h : ℝ) * s ^ min h 4 * s ^ 2)) ≤ 0.63662 * (u * s ^ 2) :=
    (mul_le_mul_of_nonneg_left a3 (by positivity)).trans (mul_le_mul_of_nonneg_right K1 (by positivity))
  have a5 : Wm m 0 + dbl m * |Cg v 1 m| ≤ 0.4 := by
    have h1 := ev_abq s0.le s1 hp _ o3
    rw [← tb_ok hv _ 1 m rfl (by omega)] at h1
    have h2 : ((xiq m : ℚ) : ℝ) ≤ 0.4 := by have : ((xiq m : ℚ) : ℝ) ≤ ((0.4 : ℚ) : ℝ) := by exact_mod_cast hX
                                            norm_num at this ⊢; exact this
    rw [xiq] at h2; push_cast at h2; rw [Wq_eq, dq_eq] at h2
    have := mul_le_mul_of_nonneg_left h1 (dbl_pos m).le
    linarith
  have a6 : 2 * k0 * (x - k0) * (Wm m 0 + dbl m * |Cg v 1 m|) ≤ 0.64 * (x - k0) := by
    have x0 := sub_nonneg.2 hx
    have k00 : 0 < k0 := by unfold k0; positivity
    calc _ ≤ 2 * k0 * (x - k0) * 0.4 := mul_le_mul_of_nonneg_left a5 (by positivity)
      _ = 0.8 * k0 * (x - k0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [k0_le]) x0
  linarith

end
end Every.Band.Price

namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small Every.Band.Price
noncomputable section

/-- For `0.02 ≤ s`: `ScalarPrice` with this one hypothesis more. -/
def ScalarPrice' : Prop := ∀ (n : ℕ) (a : Fin n → ℝ) (d : ℝ), Strict a → k0 ≤ nx a → 0.02 ≤ √(BB a) → Dir (dir a) (√(BB a)) d → (Ex fun x => |lin (dir a) x|) ≤ k0 + 0.27 * BB a →
  ∀ (N : ℕ) (P : ℝ), (N = 4 ∧ P = 0.00382 ∨ N = 5 ∧ √(BB a) ≤ 0.1 ∧ P = 0.0046 ∨ N = 6 ∧ √(BB a) ≤ 0.045 ∧ P = 0.0046) →
  ∀ θ : ℕ → ℝ, (∀ j ∈ Jn N, 0 ≤ θ j ∧ θ j ≤ bst 0.9 N j) →
  ∑ j ∈ Jn N, (1 / 2) ^ (j - 1) * θ j * (scal (sgn a) (dir a) j - Erasure.aj j) ≤ P * BB a + 0.05 * (nx a - k0)

theorem scalar_price : ScalarPrice' := fun n a d ha hk s0 D hE N P hN θ hθ => by
  have hx : 0 < nx a := lt_of_lt_of_le (by unfold k0; positivity) hk
  have hB : √(BB a) ^ 2 = BB a := by rw [← D.B]; rfl
  have hvs : ∀ i, dir a i ^ 2 ≤ √(BB a) := fun i => by
    have h1 : (dir a i ^ 2) ^ 2 ≤ √(BB a) ^ 2 := by rw [← D.B, B4, ← pow_mul]; exact single_le_sum (f := fun i => dir a i ^ 4) (fun i _ => by positivity) (mem_univ i)
    exact le_of_sq_le_sq h1 D.s0.le
  have hf : ∀ i, Noise.coeff (sgn a) {i} = nx a * dir a i := fun i => by rw [dir]; field_simp
  have ξ0 := sub_nonneg.2 hk
  have B0 : 0 ≤ BB a := by rw [← hB]; positivity
  have T := fun m h3 h5 (σ u : ℚ) hσ hu hX c hc => lev_num (m := m) (σ := σ) (u := u) (c := c) D.unit D.s0 D.s1 D.B hvs hf hk h3 h5 hσ hu hX hc
  simp only [hB] at T
  have d3 := dis3 a ha hk s0 D.s1 hE
  have d4 := dis4 a ha hk s0 D.s1 hE
  have d5 := dis5 a ha hk s0 D.s1 hE
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := prq_ok
  obtain ⟨x3, x4, x5⟩ := xiq_ok
  -- a level with its weight
  have w : ∀ j ∈ Jn N, ∀ {C b : ℝ}, 0 ≤ C → bst 0.9 N j ≤ b → scal (sgn a) (dir a) j - Erasure.aj j ≤ C * BB a + 0.64 * (nx a - k0) →
      (1 / 2) ^ (j - 1) * θ j * (scal (sgn a) (dir a) j - Erasure.aj j) ≤ (1 / 2) ^ (j - 1) * (b * (C * BB a + 0.64 * (nx a - k0))) := fun j hj C b hC hb h => by
    have t := hθ j hj
    have r : 0 ≤ C * BB a + 0.64 * (nx a - k0) := by positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h t.1).trans (mul_le_mul_of_nonneg_right (t.2.trans hb) r)) (by positivity)
  rcases hN with ⟨rfl, rfl⟩ | ⟨rfl, s1, rfl⟩ | ⟨rfl, s1, rfl⟩
  · have J : Jn 4 = {7} := by decide
    rw [J] at w ⊢
    rw [sum_singleton]
    have t := T 3 le_rfl (by norm_num) (13 / 100) 0.0722 (by have := D.s1; norm_num at this ⊢; exact this) p1 x3 _ d3
    have r := w 7 (by simp) (b := 1) (by norm_num) (by norm_num [bst, bet, J]) t
    norm_num at r ⊢; linarith
  · have J : Jn 5 = {7, 9} := by decide
    rw [J] at w ⊢
    rw [sum_pair (by norm_num)]
    have t := T 3 le_rfl (by norm_num) (1 / 10) 0.0511 (by norm_num at s1 ⊢; exact s1) p2 x3 _ d3
    have t' := T 4 (by norm_num) (by norm_num) (1 / 10) 0.1589 (by norm_num at s1 ⊢; exact s1) p3 x4 _ d4
    have r := w 7 (by simp) (b := 1) (by norm_num) (by norm_num [bst, bet, J]) t
    have r' := w 9 (by simp) (b := 0.7642) (by norm_num) (by norm_num [bst, bet, J]) t'
    norm_num at r r' ⊢; linarith
  · have J : Jn 6 = {7, 9, 11} := by decide
    rw [J] at w ⊢
    rw [sum_insert (by norm_num), sum_pair (by norm_num)]
    have t := T 3 le_rfl (by norm_num) (45 / 1000) 0.0204 (by norm_num at s1 ⊢; exact s1) p4 x3 _ d3
    have t' := T 4 (by norm_num) (by norm_num) (45 / 1000) 0.0523 (by norm_num at s1 ⊢; exact s1) p5 x4 _ d4
    have t'' := T 5 (by norm_num) (by norm_num) (45 / 1000) 0.0988 (by norm_num at s1 ⊢; exact s1) p6 x5 _ d5
    have r := w 7 (by simp) (b := 1) (by norm_num) (by norm_num [bst, bet, J]) t
    have r' := w 9 (by simp) (b := 0.9322) (by norm_num) (by norm_num [bst, bet, J]) t'
    have r'' := w 11 (by simp) (b := 0.7124) (by norm_num) (by norm_num [bst, bet, J]) t''
    norm_num at r r' r'' ⊢; linarith

end
end Every.Band.Grid
