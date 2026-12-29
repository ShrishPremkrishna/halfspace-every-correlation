import Below.Grid.Draw
import Below.Grid.Interfaces

/-! # The six moments -/
namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual Every.Band.Copy Every.Band.Small
open scoped Nat
set_option linter.unusedSectionVars false
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s d : ℝ}

/-- The weights `b_i`. -/
def bw (v : Fin n → ℝ) (i : Fin n) : ℝ := v i ^ 2
theorem bw_nn (i : Fin n) : 0 ≤ bw v i := sq_nonneg _

theorem Ek_EA (v : Fin n → ℝ) (k : ℕ) (F : Finset (Fin n) → ℝ) : Ek v k F = EA (bw v) univ k F := rfl

namespace Dir
variable (h : Dir v s d)
include h
theorem w1 : ∑ i, bw v i = 1 := h.unit
theorem w2 : ∑ i, bw v i ^ 2 = s ^ 2 := by rw [← h.B, B4]; exact sum_congr rfl fun i _ => by rw [bw]; ring
theorem w3 : ∑ i, bw v i ^ 3 = s ^ 3 * d := by rw [← h.D, D6]; exact sum_congr rfl fun i _ => by rw [bw]; ring
theorem le (i : Fin n) : bw v i ≤ s := by
  have h1 := single_le_sum (f := fun i => bw v i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  rw [h.w2] at h1; exact le_of_sq_le_sq h1 h.s0.le
theorem d0 : 0 ≤ d := by
  have h1 : 0 ≤ s ^ 3 * d := by rw [← h.w3]; exact sum_nonneg fun i _ => pow_nonneg (bw_nn i) 3
  exact nonneg_of_mul_nonneg_right h1 (pow_pos h.s0 3)
theorem w4_le : ∑ i, bw v i ^ 4 ≤ s ^ 4 * d := by
  calc _ ≤ ∑ i, s * bw v i ^ 3 := sum_le_sum fun i _ => by
        rw [show bw v i ^ 4 = bw v i * bw v i ^ 3 by ring]; exact mul_le_mul_of_nonneg_right (h.le i) (pow_nonneg (bw_nn i) 3)
    _ = _ := by rw [← mul_sum, h.w3]; ring
theorem w4_ge : s ^ 4 * d ^ 2 ≤ ∑ i, bw v i ^ 4 := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => bw v i) (fun i => bw v i ^ 2)
  have e1 : ∑ i, bw v i * bw v i ^ 2 = s ^ 3 * d := by rw [← h.w3]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (bw v i ^ 2) ^ 2 = ∑ i, bw v i ^ 4 := sum_congr rfl fun i _ => by ring
  rw [e1, e2, h.w2] at h1
  exact le_of_mul_le_mul_left (by linarith [show s ^ 2 * (s ^ 4 * d ^ 2) = (s ^ 3 * d) ^ 2 by ring]) (pow_pos h.s0 2)
theorem s_le_d : s ≤ d := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => √(bw v i)) (fun i => √(bw v i) * bw v i)
  have e1 : ∑ i, √(bw v i) * (√(bw v i) * bw v i) = s ^ 2 := by
    rw [← h.w2]; exact sum_congr rfl fun i _ => by rw [← mul_assoc, mul_self_sqrt (bw_nn i)]; ring
  have e2 : ∑ i, √(bw v i) ^ 2 = 1 := by rw [← h.w1]; exact sum_congr rfl fun i _ => sq_sqrt (bw_nn i)
  have e3 : ∑ i, (√(bw v i) * bw v i) ^ 2 = s ^ 3 * d := by rw [← h.w3]; exact sum_congr rfl fun i _ => by rw [mul_pow, sq_sqrt (bw_nn i)]; ring
  rw [e1, e2, e3] at h1
  exact le_of_mul_le_mul_left (by linarith [show s ^ 3 * s = (s ^ 2) ^ 2 by ring]) (pow_pos h.s0 3)
theorem d1 : d ≤ 1 := by
  have h1 : ∑ i, bw v i ^ 3 ≤ ∑ i, s * bw v i ^ 2 := sum_le_sum fun i _ => by
    rw [show bw v i ^ 3 = bw v i * bw v i ^ 2 by ring]; exact mul_le_mul_of_nonneg_right (h.le i) (sq_nonneg _)
  rw [← mul_sum, h.w2, h.w3] at h1
  exact le_of_mul_le_mul_left (by linarith) (pow_pos h.s0 3)

theorem uS_eq (S : Finset (Fin n)) : uS v s S = ∑ i ∈ S, bw v i / s := by rw [uS, aS, sum_div]; rfl
theorem wS_eq (S : Finset (Fin n)) : wS v s S = ∑ i ∈ S, (bw v i / s) ^ 2 := by
  rw [wS, bS, sum_div]; exact sum_congr rfl fun i _ => by rw [bw]; ring
theorem x0 (i : Fin n) : 0 ≤ bw v i / s := div_nonneg (bw_nn i) h.s0.le
end Dir

/-- The products of two and of three different elements. -/
theorem two_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) : (∑ i ∈ S, x i) ^ 2 - ∑ i ∈ S, x i ^ 2 = ∑ i ∈ S, x i * ∑ l ∈ S.erase i, x l := by
  have : ∀ i ∈ S, x i * ∑ l ∈ S.erase i, x l = x i * (∑ l ∈ S, x l) - x i ^ 2 := fun i hi => by
    rw [← add_sum_erase S x hi]; ring
  rw [sum_congr rfl this, sum_sub_distrib, ← sum_mul]; ring
theorem three_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ S, x i * ∑ l ∈ S.erase i, x l * ∑ m ∈ (S.erase i).erase l, x m = (∑ i ∈ S, x i) ^ 3 - 3 * (∑ i ∈ S, x i) * (∑ i ∈ S, x i ^ 2) + 2 * ∑ i ∈ S, x i ^ 3 := by
  have : ∀ i ∈ S, x i * ∑ l ∈ S.erase i, x l * ∑ m ∈ (S.erase i).erase l, x m =
      x i * ((∑ l ∈ S, x l) ^ 2 - ∑ l ∈ S, x l ^ 2) - 2 * (∑ l ∈ S, x l) * x i ^ 2 + 2 * x i ^ 3 := fun i hi => by
    rw [← two_sum, ← add_sum_erase S x hi, ← add_sum_erase S (fun i => x i ^ 2) hi]; ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum]; ring

variable (h : Dir v s d)
include h

theorem s_le_one : s ≤ 1 := h.s1.trans (by norm_num)

/-- An additive function. -/
theorem EA_add (j : ℕ) (g : Fin n → ℝ) : EA (bw v) univ (j + 1) (fun S => ∑ i ∈ S, g i) = (j + 1) * ∑ i, bw v i * g i * PA (bw v) (univ.erase i) j := by
  rw [EA_mark (bw v) univ j fun i _ => g i]
  congr 1; refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc]; congr 1; simp only [PA, EA, mul_sum]; exact sum_congr rfl fun S _ => by ring

/-- `(1 - b)^j ≤ 1 - c b / s`. -/
theorem chord (j : ℕ) (i : Fin n) : PA (bw v) (univ.erase i) j ≤ 1 - (1 - (1 - s) ^ j) * (bw v i / s) := by
  have e := add_sum_erase univ (bw v) (mem_univ i)
  rw [h.w1] at e
  refine (PA_le_pow bw_nn (m := 1 - bw v i) (by linarith) j).trans ?_
  have h1 := h.x0 i
  have h2 : bw v i / s ≤ 1 := (div_le_one h.s0).2 (h.le i)
  have c : ((1 - bw v i / s) • (1 : ℝ) + (bw v i / s) • (1 - s)) ^ j ≤ (1 - bw v i / s) • (1 : ℝ) ^ j + (bw v i / s) • (1 - s) ^ j :=
    (convexOn_pow j).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (by linarith [s_le_one h])) (by linarith) h1 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at c
  have e2 : 1 - bw v i / s + bw v i / s * (1 - s) = 1 - bw v i := by have := h.s0.ne'; field_simp; ring
  rw [e2] at c; linarith

theorem av_ge (k : ℕ) : PA (bw v) univ k ≤ av s d k := by
  refine le_min ((PA_le_pow bw_nn h.w1.le k).trans (by rw [one_pow])) ?_
  have := PA_le_av bw_nn h.w1 k
  rwa [h.w2, h.w3] at this
theorem av_nn (k : ℕ) : 0 ≤ av s d k := (PA_nonneg bw_nn k).trans (av_ge h k)
theorem PA_lo (k : ℕ) : 1 - k.choose 2 * s ^ 2 ≤ PA (bw v) univ k := by
  have := PA_ge bw_nn h.w1.ge zero_le_one h.w1.le h.w2.le k
  rwa [one_pow] at this

/-- `[u]`. -/
theorem m1 (j : ℕ) : (j + 2 : ℝ) * s * (1 - (j + 1) * s * d - (j + 1).choose 2 * s ^ 2) ≤ EA (bw v) univ (j + 2) (uS v s) ∧
    EA (bw v) univ (j + 2) (uS v s) ≤ (j + 2) * s * cU s d (j + 2) := by
  have s0 := h.s0
  have e : EA (bw v) univ (j + 2) (uS v s) = (j + 2) * ∑ i, bw v i ^ 2 / s * PA (bw v) (univ.erase i) (j + 1) := by
    rw [funext h.uS_eq, EA_add h (j + 1)]; push_cast; congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have e2 := h.w2; have e3 := h.w3
  rw [e]
  constructor
  · rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ = ∑ i, bw v i ^ 2 / s * (1 - (j + 1) * bw v i - (j + 1).choose 2 * s ^ 2) := by
          have : ∀ i, bw v i ^ 2 / s * (1 - (j + 1) * bw v i - (j + 1).choose 2 * s ^ 2) = (1 - (j + 1).choose 2 * s ^ 2) / s * bw v i ^ 2 - (j + 1) / s * bw v i ^ 3 := fun i => by ring
          simp only [this]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, e2, e3]; field_simp; ring
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by have := (PA_ge_erase bw_nn h.w1 h.w2.le (mem_univ i) (j + 1)).2; push_cast at this; exact this) (by positivity)
  · rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [cU, mul_min_of_nonneg _ _ s0.le, show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
    refine le_min ?_ ?_
    · refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord h (j + 1) i) (by positivity)).trans (le_of_eq ?_)
      have : ∀ i, bw v i ^ 2 / s * (1 - (1 - (1 - s) ^ (j + 1)) * (bw v i / s)) = 1 / s * bw v i ^ 2 - (1 - (1 - s) ^ (j + 1)) / s ^ 2 * bw v i ^ 3 := fun i => by field_simp
      simp only [this]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, e2, e3]; field_simp
    · set γ := max 0 ((1 - s) ^ j - j.choose 2 * s ^ 2)
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((PA_erase_le bw_nn h.w1 h.w2.le (fun i _ => h.le i) (s_le_one h) (mem_univ i) j).trans (sub_le_sub_right (av_ge h (j + 1)) _)) (by positivity)).trans (le_of_eq ?_)
      have : ∀ i, bw v i ^ 2 / s * (av s d (j + 1) - (j + 1) * bw v i * γ) = av s d (j + 1) / s * bw v i ^ 2 - (j + 1) * γ / s * bw v i ^ 3 := fun i => by ring
      rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum, ← mul_sum, e2, e3]; push_cast; field_simp; ring

/-- `[v']`. -/
theorem m2 (j : ℕ) : (j + 2 : ℝ) * s * d * (1 - (j + 1) * s - (j + 1).choose 2 * s ^ 2) ≤ EA (bw v) univ (j + 2) (wS v s) ∧
    EA (bw v) univ (j + 2) (wS v s) ≤ (j + 2) * s * d * cU s d (j + 2) := by
  have s0 := h.s0
  have d0 := h.d0
  have e : EA (bw v) univ (j + 2) (wS v s) = (j + 2) * ∑ i, bw v i ^ 3 / s ^ 2 * PA (bw v) (univ.erase i) (j + 1) := by
    rw [funext h.wS_eq, EA_add h (j + 1)]; push_cast; congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have e3 := h.w3; have e4 := h.w4_ge
  have b3 : ∀ i, 0 ≤ bw v i ^ 3 / s ^ 2 := fun i => div_nonneg (pow_nonneg (bw_nn i) 3) (by positivity)
  rw [e]
  constructor
  · rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ = ∑ i, bw v i ^ 3 / s ^ 2 * (1 - (j + 1) * s - (j + 1).choose 2 * s ^ 2) := by
          rw [← sum_mul, ← sum_div, e3]; field_simp
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
          have h1 := (PA_ge_erase bw_nn h.w1 h.w2.le (mem_univ i) (j + 1)).2
          have h2 := mul_le_mul_of_nonneg_left (h.le i) (show (0 : ℝ) ≤ j + 1 by positivity)
          push_cast at h1; linarith) (b3 i)
  · rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_assoc, cU, mul_min_of_nonneg _ _ (by positivity), show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
    have key : ∀ (a c : ℝ), 0 ≤ c → (∀ i, PA (bw v) (univ.erase i) (j + 1) ≤ a - c * bw v i) → ∑ i, bw v i ^ 3 / s ^ 2 * PA (bw v) (univ.erase i) (j + 1) ≤ s * d * (a - c * s * d) := fun a c hc hP => by
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP i) (b3 i)).trans ?_
      have : ∀ i, bw v i ^ 3 / s ^ 2 * (a - c * bw v i) = a / s ^ 2 * bw v i ^ 3 - c / s ^ 2 * bw v i ^ 4 := fun i => by ring
      simp only [this]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, e3]
      have h1 := mul_le_mul_of_nonneg_left e4 (show 0 ≤ c / s ^ 2 by positivity)
      refine (sub_le_sub_left h1 _).trans (le_of_eq ?_)
      field_simp
    refine le_min ?_ ?_
    · have p : (1 - s) ^ (j + 1) ≤ 1 := pow_le_one₀ (by linarith [s_le_one h]) (by linarith)
      refine (key 1 ((1 - (1 - s) ^ (j + 1)) / s) (div_nonneg (by linarith) s0.le) fun i => (chord h (j + 1) i).trans (le_of_eq (by ring))).trans (le_of_eq ?_)
      field_simp
    · set γ := max 0 ((1 - s) ^ j - j.choose 2 * s ^ 2)
      have g0 : 0 ≤ γ := le_max_left _ _
      refine (key (av s d (j + 1)) ((j + 1) * γ) (by positivity) fun i => ?_).trans (le_of_eq (by push_cast; ring))
      refine ((PA_erase_le bw_nn h.w1 h.w2.le (fun i _ => h.le i) (s_le_one h) (mem_univ i) j).trans (sub_le_sub_right (av_ge h (j + 1)) _)).trans (le_of_eq (by ring))

/-- `[u² - v']`. -/
theorem m3 (j : ℕ) : (j + 2 : ℝ) * (j + 1) * s ^ 2 * ((1 - d) * (1 - j.choose 2 * s ^ 2) - 2 * j * s * d) ≤ EA (bw v) univ (j + 2) (fun S => uS v s S ^ 2 - wS v s S) ∧
    EA (bw v) univ (j + 2) (fun S => uS v s S ^ 2 - wS v s S) ≤ (j + 2) * (j + 1) * s ^ 2 * (1 - d ^ 2) * av s d j ∧ 0 ≤ EA (bw v) univ (j + 2) (fun S => uS v s S ^ 2 - wS v s S) := by
  have s0 := h.s0
  have d0 := h.d0
  have x0 := h.x0
  have e : EA (bw v) univ (j + 2) (fun S => uS v s S ^ 2 - wS v s S) =
      (j + 2) * (j + 1) * ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * PA (bw v) ((univ.erase i).erase l) j := by
    have e1 : (fun S => uS v s S ^ 2 - wS v s S) = fun S => ∑ i ∈ S, bw v i / s * ∑ l ∈ S.erase i, bw v l / s := by
      funext S; rw [h.uS_eq, h.wS_eq, two_sum]
    rw [e1, EA_mark (bw v) univ (j + 1) fun i S => bw v i / s * ∑ l ∈ S, bw v l / s]
    push_cast; rw [mul_assoc (_ + 2 : ℝ), mul_sum (univ) _ ((j : ℝ) + 1)]
    congr 1
    · ring
    refine sum_congr rfl fun i _ => ?_
    have e2 : EA (bw v) (univ.erase i) (j + 1) (fun S => bw v i / s * ∑ l ∈ S, bw v l / s) = bw v i / s * EA (bw v) (univ.erase i) (j + 1) (fun S => ∑ l ∈ S, bw v l / s) := by
      simp only [EA, mul_sum]; exact sum_congr rfl fun S _ => sum_congr rfl fun l _ => by ring
    rw [e2, EA_mark (bw v) (univ.erase i) j fun l _ => bw v l / s, mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have e3 : EA (bw v) ((univ.erase i).erase l) j (fun _ => bw v l / s) = bw v l / s * PA (bw v) ((univ.erase i).erase l) j := by
      simp only [PA, EA, mul_sum]; exact sum_congr rfl fun S _ => by ring
    rw [e3]; ring
  have e2 := h.w2; have e3 := h.w3
  have t0 : ∀ i l, 0 ≤ bw v i ^ 2 * bw v l ^ 2 / s ^ 2 := fun i l => by positivity
  have off : ∀ i, ∑ l ∈ univ.erase i, bw v l ^ 2 = s ^ 2 - bw v i ^ 2 := fun i => by rw [← e2, ← add_sum_erase univ _ (mem_univ i)]; ring
  have tot : ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 = s ^ 2 - (∑ i, bw v i ^ 4) / s ^ 2 := by
    have : ∀ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 = bw v i ^ 2 - bw v i ^ 4 / s ^ 2 := fun i => by
      rw [← sum_div, ← mul_sum, off]; field_simp
    simp only [this]; rw [sum_sub_distrib, e2, sum_div]
  have pos : 0 ≤ ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * PA (bw v) ((univ.erase i).erase l) j :=
    sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (t0 i l) (PA_nonneg bw_nn j)
  rw [e]
  refine ⟨?_, ?_, mul_nonneg (by positivity) pos⟩
  · rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt (1 - (j.choose 2 : ℝ) * s ^ 2) 0 with c | c
    · refine le_trans ?_ pos
      have a1 : (1 - d) * (1 - (j.choose 2 : ℝ) * s ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [h.d1]) c
      have a2 : 0 ≤ 2 * (j : ℝ) * s * d := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have one : ∀ i, ∀ l ∈ univ.erase i, 1 - j * (bw v i + bw v l) - j.choose 2 * s ^ 2 ≤ PA (bw v) ((univ.erase i).erase l) j := fun i l hl => by
      have a1 := add_sum_erase univ (bw v) (mem_univ i)
      have a2 := add_sum_erase (univ.erase i) (bw v) hl
      have a3 : 0 ≤ ∑ x ∈ (univ.erase i).erase l, bw v x := sum_nonneg fun x _ => bw_nn x
      rw [h.w1] at a1
      have := PA_ge bw_nn (A := (univ.erase i).erase l) (m := 1 - (bw v i + bw v l)) (β := s ^ 2) (by linarith) (by linarith) (by linarith [bw_nn (v := v) i, bw_nn (v := v) l])
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _).trans e2.le) j
      have b := one_add_mul_le_pow (a := -(bw v i + bw v l)) (by linarith) j
      rw [← sub_eq_add_neg] at b; linarith
    have h1 : ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * (1 - j * (bw v i + bw v l) - j.choose 2 * s ^ 2) ≤
        ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * PA (bw v) ((univ.erase i).erase l) j :=
      sum_le_sum fun i _ => sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (one i l hl) (t0 i l)
    refine le_trans ?_ h1
    have sp : ∀ i, ∀ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * (1 - j * (bw v i + bw v l) - j.choose 2 * s ^ 2) =
        (1 - j.choose 2 * s ^ 2) * (bw v i ^ 2 * bw v l ^ 2 / s ^ 2) - j / s ^ 2 * (bw v i ^ 3 * bw v l ^ 2 + bw v i ^ 2 * bw v l ^ 3) := fun i l _ => by ring
    rw [sum_congr rfl fun i _ => sum_congr rfl (sp i)]
    simp only [sum_sub_distrib, ← mul_sum]
    rw [tot]
    have h2 : ∑ i, ∑ l ∈ univ.erase i, (bw v i ^ 3 * bw v l ^ 2 + bw v i ^ 2 * bw v l ^ 3) ≤ 2 * (s ^ 3 * d * s ^ 2) := by
      calc _ ≤ ∑ i, ∑ l, (bw v i ^ 3 * bw v l ^ 2 + bw v i ^ 2 * bw v l ^ 3) :=
            sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => add_nonneg (mul_nonneg (pow_nonneg (bw_nn i) 3) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (pow_nonneg (bw_nn l) 3))
        _ = _ := by simp only [sum_add_distrib, ← mul_sum, ← sum_mul]; rw [e2, e3]; ring
    have h3 : (∑ i, bw v i ^ 4) / s ^ 2 ≤ s ^ 2 * d := by rw [div_le_iff₀ (by positivity)]; exact h.w4_le.trans (le_of_eq (by ring))
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_left h3 (s ^ 2)) c.le
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (j : ℝ) / s ^ 2 by positivity)
    have h6 : (j : ℝ) / s ^ 2 * (2 * (s ^ 3 * d * s ^ 2)) = s ^ 2 * (2 * j * s * d) := by field_simp
    rw [h6] at h5; linarith
  · refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ s ^ 2 * (1 - d ^ 2) * av s d j) (by positivity)).trans (le_of_eq (by ring))
    have h1 : ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * PA (bw v) ((univ.erase i).erase l) j ≤ ∑ i, ∑ l ∈ univ.erase i, bw v i ^ 2 * bw v l ^ 2 / s ^ 2 * av s d j :=
      sum_le_sum fun i _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((PA_sub bw_nn (subset_univ _) j).trans (av_ge h j)) (t0 i l)
    refine h1.trans ?_
    simp only [← sum_mul]; rw [tot]
    refine mul_le_mul_of_nonneg_right ?_ (av_nn h j)
    have h3 : s ^ 2 * d ^ 2 ≤ (∑ i, bw v i ^ 4) / s ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact le_trans (le_of_eq (by ring)) h.w4_ge
    linarith

/-- The triple. -/
theorem m4 (j : ℕ) : EA (bw v) univ (j + 3) (fun S => (1 - 2 / ((j : ℝ) + 3) ^ 2) * uS v s S ^ 3 - (3 - 4 / ((j : ℝ) + 3)) * (uS v s S * wS v s S)) ≤
    (j + 3) * (j + 2) * (j + 1) * s ^ 3 * av s d j := by
  have s0 := h.s0
  have x0 := h.x0
  have h1 : ∀ S ⊆ (univ : Finset (Fin n)), S.card = j + 3 → (1 - 2 / ((j : ℝ) + 3) ^ 2) * uS v s S ^ 3 - (3 - 4 / ((j : ℝ) + 3)) * (uS v s S * wS v s S) ≤
      ∑ i ∈ S, bw v i / s * ∑ l ∈ S.erase i, bw v l / s * ∑ m ∈ (S.erase i).erase l, bw v m / s := fun S _ _ => by
    rw [three_sum, h.uS_eq, h.wS_eq]
    set u := ∑ i ∈ S, bw v i / s
    have c : 0 ≤ ∑ i ∈ S, bw v i / s * (bw v i / s - u / (j + 3)) ^ 2 := sum_nonneg fun i _ => mul_nonneg (x0 i) (sq_nonneg _)
    have e : ∑ i ∈ S, bw v i / s * (bw v i / s - u / (j + 3)) ^ 2 = ∑ i ∈ S, (bw v i / s) ^ 3 - 2 * (u / (j + 3)) * ∑ i ∈ S, (bw v i / s) ^ 2 + (u / (j + 3)) ^ 2 * u := by
      have : ∀ i, bw v i / s * (bw v i / s - u / (j + 3)) ^ 2 = (bw v i / s) ^ 3 - 2 * (u / (j + 3)) * (bw v i / s) ^ 2 + (u / (j + 3)) ^ 2 * (bw v i / s) := fun i => by ring
      simp only [this]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    rw [e] at c
    have e3 : 2 / ((j : ℝ) + 3) ^ 2 * u ^ 3 = 2 * ((u / (j + 3)) ^ 2 * u) := by field_simp
    have e4 : 4 / ((j : ℝ) + 3) * (u * ∑ i ∈ S, (bw v i / s) ^ 2) = 2 * (2 * (u / (j + 3)) * ∑ i ∈ S, (bw v i / s) ^ 2) := by ring
    linarith
  refine (EA_mono bw_nn h1).trans ?_
  -- three marks, each paid without the distinctness
  have g1 : ∀ (A : Finset (Fin n)) (j : ℕ), EA (bw v) A (j + 1) (fun S => ∑ m ∈ S, bw v m / s) ≤ (j + 1) * (s * PA (bw v) univ j) := fun A j => by
    rw [EA_mark (bw v) A j fun m _ => bw v m / s]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ∀ m ∈ A, bw v m * EA (bw v) (A.erase m) j (fun _ => bw v m / s) ≤ bw v m ^ 2 / s * PA (bw v) univ j := fun m _ => by
      have e3 : EA (bw v) (A.erase m) j (fun _ => bw v m / s) = bw v m / s * PA (bw v) (A.erase m) j := by
        simp only [PA, EA, mul_sum]; exact sum_congr rfl fun S _ => by ring
      rw [e3]
      calc _ = bw v m ^ 2 / s * PA (bw v) (A.erase m) j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (PA_sub bw_nn (subset_univ _) j) (by positivity)
    refine (sum_le_sum this).trans ?_
    rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (PA_nonneg bw_nn j)
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => by positivity).trans (le_of_eq ?_)
    rw [← sum_div, h.w2]; field_simp
  have pull : ∀ (A : Finset (Fin n)) (k : ℕ) (c : ℝ) (F : Finset (Fin n) → ℝ), EA (bw v) A k (fun S => c * F S) = c * EA (bw v) A k F := fun A k c F => by
    simp only [EA, mul_sum]; exact sum_congr rfl fun S _ => by ring
  have up : ∀ (A : Finset (Fin n)) (j : ℕ) (C : ℝ) (H : Fin n → Finset (Fin n) → ℝ), 0 ≤ C → (∀ i, EA (bw v) (A.erase i) j (H i) ≤ C) →
      EA (bw v) A (j + 1) (fun S => ∑ i ∈ S, bw v i / s * H i (S.erase i)) ≤ (j + 1) * (s * C) := fun A j C H hC hH => by
    rw [EA_mark (bw v) A j fun i S => bw v i / s * H i S]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ∀ m ∈ A, bw v m * EA (bw v) (A.erase m) j (fun S => bw v m / s * H m S) ≤ bw v m ^ 2 / s * C := fun m _ => by
      rw [pull]
      calc _ = bw v m ^ 2 / s * EA (bw v) (A.erase m) j (H m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hH m) (by positivity)
    refine (sum_le_sum this).trans ?_
    rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ hC
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => by positivity).trans (le_of_eq ?_)
    rw [← sum_div, h.w2]; field_simp
  have p0 := PA_nonneg (A := univ) (bw_nn (v := v)) j
  have g2 := up univ (j + 2) ((j + 2) * (s * ((j + 1) * (s * PA (bw v) univ j)))) (fun i S => ∑ l ∈ S, bw v l / s * ∑ m ∈ S.erase l, bw v m / s) (by positivity) fun i => by
    have := up (univ.erase i) (j + 1) ((j + 1) * (s * PA (bw v) univ j)) (fun l S => ∑ m ∈ S, bw v m / s) (by positivity) fun l => g1 _ j
    refine this.trans (le_of_eq ?_); push_cast; ring
  refine g2.trans ?_
  have := mul_le_mul_of_nonneg_left (av_ge h j) (show 0 ≤ ((j : ℝ) + 3) * (j + 2) * (j + 1) * s ^ 3 by positivity)
  refine le_trans (le_of_eq ?_) this; push_cast; ring

/-- The variance. -/
theorem m5 (k : ℕ) : EA (bw v) univ k (fun S => (uS v s S - k * s) ^ 2) ≤ k * s * (d - s) := by
  have s0 := h.s0
  have e2 := h.w2; have e3 := h.w3; have e1 := h.w1
  have h1 := EA_var bw_nn h.w1 (g := fun i => bw v i / s - s) (by
    have : ∀ i, bw v i * (bw v i / s - s) = 1 / s * bw v i ^ 2 - s * bw v i := fun i => by ring
    simp only [this]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, e2, e1]; field_simp; ring) k 0
  have e : ∑ i, bw v i * (bw v i / s - s) ^ 2 = s * (d - s) := by
    have : ∀ i, bw v i * (bw v i / s - s) ^ 2 = 1 / s ^ 2 * bw v i ^ 3 - 2 * bw v i ^ 2 + s ^ 2 * bw v i := fun i => by field_simp; ring
    simp only [this]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, e2, e1, e3]; field_simp; ring
  rw [e] at h1
  refine le_trans (le_of_eq (EA_congr fun S _ hS => ?_)) (h1.trans (le_of_eq (by ring)))
  rw [h.uS_eq, sum_sub_distrib, sum_const, hS]; simp

omit h in
theorem moments6 : Moments6 := by
  intro n v s d h k hk i
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have s0 := h.s0
  have u0 : ∀ S, 0 ≤ uS v s S := fun S => by rw [h.uS_eq]; exact sum_nonneg fun i _ => h.x0 i
  have w0 : ∀ S, 0 ≤ wS v s S := fun S => by rw [h.wS_eq]; exact sum_nonneg fun i _ => sq_nonneg _
  simp only [Ek_EA]
  have c1 : (((j + 3 : ℕ) : ℝ)) = j + 3 := by push_cast; ring
  fin_cases i
  · exact ⟨fun _ => PA_lo h _, av_ge h _, fun _ => PA_nonneg bw_nn _⟩
  · have := m1 h (j + 1)
    refine ⟨fun _ => le_trans (le_of_eq ?_) this.1, this.2.trans (le_of_eq ?_), fun _ => EA_nonneg bw_nn fun S _ _ => u0 S⟩
    · change ((j + 3 : ℕ) : ℝ) * s * (1 - (((j + 3 : ℕ) : ℝ) - 1) * s * d - ((j + 2).choose 2 : ℕ) * s ^ 2) = _
      push_cast; ring
    · change _ = ((j + 3 : ℕ) : ℝ) * s * cU s d (j + 1 + 2)
      push_cast; ring
  · have := m2 h (j + 1)
    refine ⟨fun _ => le_trans (le_of_eq ?_) this.1, this.2.trans (le_of_eq ?_), fun _ => EA_nonneg bw_nn fun S _ _ => w0 S⟩
    · change ((j + 3 : ℕ) : ℝ) * s * d * (1 - (((j + 3 : ℕ) : ℝ) - 1) * s - ((j + 2).choose 2 : ℕ) * s ^ 2) = _
      push_cast; ring
    · change _ = ((j + 3 : ℕ) : ℝ) * s * d * cU s d (j + 1 + 2)
      push_cast; ring
  · have := m3 h (j + 1)
    refine ⟨fun _ => le_trans (le_of_eq ?_) this.1, this.2.1.trans (le_of_eq ?_), fun _ => this.2.2⟩
    · change ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) * s ^ 2 * ((1 - d) * (1 - ((j + 1).choose 2 : ℕ) * s ^ 2) - 2 * (((j + 3 : ℕ) : ℝ) - 2) * s * d) = _
      push_cast; ring
    · change _ = ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) * s ^ 2 * (1 - d ^ 2) * av s d (j + 1)
      push_cast; ring
  · refine ⟨fun h => absurd rfl h, ?_, fun h => absurd rfl h⟩
    refine le_trans (le_of_eq ?_) ((m4 h j).trans (le_of_eq ?_))
    · change EA (bw v) univ (j + 3) (fun S => (1 - 2 / ((j + 3 : ℕ) : ℝ) ^ 2) * uS v s S ^ 3 - (3 - 4 / ((j + 3 : ℕ) : ℝ)) * (uS v s S * wS v s S)) = _
      push_cast; rfl
    · change _ = ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) * (((j + 3 : ℕ) : ℝ) - 2) * s ^ 3 * av s d j
      push_cast; ring
  · exact ⟨fun _ => EA_nonneg bw_nn fun S _ _ => sq_nonneg _, m5 h _, fun _ => EA_nonneg bw_nn fun S _ _ => sq_nonneg _⟩

end
end Every.Band.Grid
