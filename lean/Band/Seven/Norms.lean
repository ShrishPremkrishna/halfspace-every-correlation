import Band.Seven.Sets

/-! # The three norms of the degree-seven test: bounds for the sums over 3-, 5- and 7-sets, `x i = v i^2`, `B = ∑ x^2`, `D = ∑ x^3`, `F = ∑ x^4`, `x i ≤ M` -/
namespace Every.Band.Sets
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type*} [DecidableEq ι] {x : ι → ℝ} {s : Finset ι} {M : ℝ}

/-- `a_A`, `d_A` -/
def aa (x : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, x i
def dd (x : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, x i ^ 2

structure Dat (x : ι → ℝ) (s : Finset ι) (M : ℝ) : Prop where
  x0 : ∀ i, 0 ≤ x i
  one : ∑ i ∈ s, x i = 1
  xM : ∀ i, x i ≤ M
  M0 : 0 ≤ M
  M1 : M ≤ 0.3944

variable (H : Dat x s M)
include H

theorem erase_sum {k : ℕ} {i : ι} (hi : i ∈ s) : ∑ j ∈ s.erase i, x j ^ k = (∑ j ∈ s, x j ^ k) - x i ^ k := by rw [← add_sum_erase s _ hi]; ring
theorem erase_one {i : ι} (hi : i ∈ s) : ∑ j ∈ s.erase i, x j = 1 - x i := by rw [← H.one, ← add_sum_erase s _ hi]; ring

theorem e1_two {i : ι} (hi : i ∈ s) : e1 x 2 (s.erase i) = (1 - 2 * x i + 2 * x i ^ 2 - ∑ j ∈ s, x j ^ 2) / 2 := by
  have h := (newton (x := x) (s.erase i) (fun k => ∑ j ∈ s.erase i, x j ^ k) fun _ => rfl).2.1
  have es := fun k => erase_sum H (k := k) hi
  simp only [es, erase_one H hi, pow_one] at h
  linarith

theorem e1_four {i : ι} (hi : i ∈ s) : 24 * e1 x 4 (s.erase i) ≤ 1 - 4 * x i + 6 * x i ^ 2 := by
  have h := e1_le H.x0 4 (s.erase i)
  rw [erase_one H hi] at h
  norm_num [Nat.factorial] at h
  have x1 : x i ≤ 1 := (H.xM i).trans (H.M1.trans (by norm_num))
  have h0 := H.x0 i
  have : (1 - x i) ^ 4 = 1 - 4 * x i + 6 * x i ^ 2 - x i ^ 3 * (4 - x i) := by ring
  nlinarith [mul_nonneg (pow_nonneg h0 3) (show 0 ≤ 4 - x i by linarith)]

theorem one3 : e1 x 3 s = (1 - 3 * (∑ i ∈ s, x i ^ 2) + 2 * ∑ i ∈ s, x i ^ 3) / 6 := by
  have h := (newton (x := x) s (fun k => ∑ j ∈ s, x j ^ k) fun _ => rfl).2.2.1
  simp only [pow_one, H.one] at h; linarith

theorem a3 : es x 3 s (aa x) = ((∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i ^ 2) ^ 2 - 2 * (∑ i ∈ s, x i ^ 3) + 2 * ∑ i ∈ s, x i ^ 4) / 2 := by
  have h := es_sum (x := x) 2 s x
  rw [show (es x 3 s (aa x)) = es x (2 + 1) s fun A => ∑ i ∈ A, x i from rfl, h, sum_congr rfl fun i hi => by rw [e1_two H hi]]
  have e : ∀ i ∈ s, x i * x i * ((1 - 2 * x i + 2 * x i ^ 2 - ∑ j ∈ s, x j ^ 2) / 2) = ((1 - ∑ j ∈ s, x j ^ 2) * x i ^ 2 - 2 * x i ^ 3 + 2 * x i ^ 4) / 2 := fun i _ => by ring
  rw [sum_congr rfl e, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; ring

theorem d3 : es x 3 s (dd x) ≤ (∑ i ∈ s, x i ^ 3) / 2 - (1 - M) * ∑ i ∈ s, x i ^ 4 := by
  have h := es_sum (x := x) 2 s fun i => x i ^ 2
  rw [show (es x 3 s (dd x)) = es x (2 + 1) s fun A => ∑ i ∈ A, x i ^ 2 from rfl, h, sum_div, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [e1_two H hi]
  have h0 := H.x0 i
  have hB : 0 ≤ ∑ j ∈ s, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have a := mul_nonneg (pow_nonneg h0 3) hB
  have b := mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 (H.xM i))
  nlinarith

theorem d5 : 24 * es x 5 s (dd x) ≤ (∑ i ∈ s, x i ^ 3) - (4 - 6 * M) * ∑ i ∈ s, x i ^ 4 := by
  have h := es_sum (x := x) 4 s fun i => x i ^ 2
  rw [show (es x 5 s (dd x)) = es x (4 + 1) s fun A => ∑ i ∈ A, x i ^ 2 from rfl, h, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h0 := H.x0 i
  have a := mul_le_mul_of_nonneg_left (e1_four H hi) (pow_nonneg h0 3)
  have b := mul_nonneg (pow_nonneg h0 4) (sub_nonneg.2 (H.xM i))
  nlinarith

theorem a5 : 24 * es x 5 s (aa x) ≤ (∑ i ∈ s, x i ^ 2) - 4 * (∑ i ∈ s, x i ^ 3) + 6 * ∑ i ∈ s, x i ^ 4 := by
  have h := es_sum (x := x) 4 s x
  rw [show (es x 5 s (aa x)) = es x (4 + 1) s fun A => ∑ i ∈ A, x i from rfl, h, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have a := mul_le_mul_of_nonneg_left (e1_four H hi) (sq_nonneg (x i))
  nlinarith

/-- `[a²]` from `[d]`. -/
theorem sq_le (k : ℕ) : es x (k + 2) s (fun A => aa x A ^ 2) ≤ es x (k + 2) s (dd x) + ((∑ i ∈ s, x i ^ 2) ^ 2 - ∑ i ∈ s, x i ^ 4) / k.factorial := by
  have e : ∀ A : Finset ι, aa x A ^ 2 = dd x A + ∑ i ∈ A, x i * aa x (A.erase i) := fun A => by
    rw [sq]; nth_rw 1 [aa]; rw [dd, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [aa, aa, ← add_sum_erase A _ hi]; ring
  rw [show (fun A => aa x A ^ 2) = fun A => dd x A + ∑ i ∈ A, x i * aa x (A.erase i) from funext e, es_add, es_out (k + 1) s fun i T => x i * aa x T]
  refine add_le_add le_rfl ?_
  have f0 : (0 : ℝ) < k.factorial := by positivity
  rw [le_div_iff₀ f0, sum_mul, sq, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h0 := H.x0 i
  rw [es_mul, show (es x (k + 1) (s.erase i) (aa x)) = es x (k + 1) (s.erase i) fun A => ∑ j ∈ A, x j from rfl, es_sum]
  have h1 : (∑ j ∈ s.erase i, x j * x j * e1 x k ((s.erase i).erase j)) * k.factorial ≤ (∑ j ∈ s, x j ^ 2) - x i ^ 2 := by
    rw [← erase_sum H hi, sum_mul]
    refine sum_le_sum fun j _ => ?_
    have h2 := e1_le H.x0 k ((s.erase i).erase j)
    have h3 : ∑ l ∈ (s.erase i).erase j, x l ≤ 1 := by
      rw [← H.one]; exact sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (erase_subset _ _)) fun l _ _ => H.x0 l
    have h4 := h2.trans (pow_le_one₀ (sum_nonneg fun l _ => H.x0 l) h3)
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (x j))]
  have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (x i))
  nlinarith

theorem pows : (∑ i ∈ s, x i ^ 3) ≤ M * ∑ i ∈ s, x i ^ 2 ∧ (∑ i ∈ s, x i ^ 5) ≤ M * ∑ i ∈ s, x i ^ 4 ∧ (∑ i ∈ s, x i ^ 6) ≤ M ^ 2 * ∑ i ∈ s, x i ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mul_sum] <;> refine sum_le_sum fun i _ => ?_
  · nlinarith [mul_le_mul_of_nonneg_right (H.xM i) (pow_nonneg (H.x0 i) 2)]
  · nlinarith [mul_le_mul_of_nonneg_right (H.xM i) (pow_nonneg (H.x0 i) 4)]
  · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.x0 i) (H.xM i) 2) (pow_nonneg (H.x0 i) 4)]

theorem one5 : 120 * e1 x 5 s ≤ 1 - 10 * (∑ i ∈ s, x i ^ 2) + 20 * (∑ i ∈ s, x i ^ 3) + 15 * (∑ i ∈ s, x i ^ 2) ^ 2 - 20 * ∑ i ∈ s, x i ^ 4 := by
  have h := (newton (x := x) s (fun k => ∑ j ∈ s, x j ^ k) fun _ => rfl).2.2.2.2.1
  simp only [pow_one, H.one] at h
  obtain ⟨-, p5, -⟩ := pows H
  have h2 : 0 ≤ ∑ i ∈ s, x i ^ 2 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  have h3 : 0 ≤ ∑ i ∈ s, x i ^ 3 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  have h4 : 0 ≤ ∑ i ∈ s, x i ^ 4 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  nlinarith [mul_nonneg h2 h3, mul_le_mul_of_nonneg_right H.M1 h4]

theorem one7 : 5040 * e1 x 7 s ≤ 1 - 21 * (∑ i ∈ s, x i ^ 2) + 70 * (∑ i ∈ s, x i ^ 3) + 105 * (∑ i ∈ s, x i ^ 2) ^ 2 - 140 * ∑ i ∈ s, x i ^ 4 := by
  have h := (newton (x := x) s (fun k => ∑ j ∈ s, x j ^ k) fun _ => rfl).2.2.2.2.2.2
  simp only [pow_one, H.one] at h
  obtain ⟨p3, p5, p6⟩ := pows H
  have le : ∀ k, ∀ i ∈ s, x i ^ k ≤ ∑ j ∈ s, x j ^ k := fun k i hi => single_le_sum (f := fun j => x j ^ k) (fun j _ => pow_nonneg (H.x0 j) _) hi
  have h2 : 0 ≤ ∑ i ∈ s, x i ^ 2 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  have h3 : 0 ≤ ∑ i ∈ s, x i ^ 3 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  have h4 : 0 ≤ ∑ i ∈ s, x i ^ 4 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  -- products minus their diagonals
  have q1 : 0 ≤ M * ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 3) - ∑ i ∈ s, x i ^ 5) - ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 4) - ∑ i ∈ s, x i ^ 6) := by
    have : 0 ≤ ∑ i ∈ s, x i ^ 3 * (M - x i) * ((∑ j ∈ s, x j ^ 2) - x i ^ 2) := sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg (pow_nonneg (H.x0 i) _) (sub_nonneg.2 (H.xM i))) (sub_nonneg.2 (le 2 i hi))
    refine this.trans_eq ?_
    generalize ∑ j ∈ s, x j ^ 2 = B
    rw [sum_congr rfl fun i _ => show x i ^ 3 * (M - x i) * (B - x i ^ 2) = M * B * x i ^ 3 - M * x i ^ 5 - B * x i ^ 4 + x i ^ 6 by ring]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; ring
  have q2 : 0 ≤ M * ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, x i ^ 3) - ∑ i ∈ s, x i ^ 5) - ((∑ i ∈ s, x i ^ 3) ^ 2 - ∑ i ∈ s, x i ^ 6) := by
    have : 0 ≤ ∑ i ∈ s, x i ^ 2 * (M - x i) * ((∑ j ∈ s, x j ^ 3) - x i ^ 3) := sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg (pow_nonneg (H.x0 i) _) (sub_nonneg.2 (H.xM i))) (sub_nonneg.2 (le 3 i hi))
    refine this.trans_eq ?_
    generalize hD : ∑ j ∈ s, x j ^ 3 = D
    rw [sum_congr rfl fun i _ => show x i ^ 2 * (M - x i) * (D - x i ^ 3) = M * D * x i ^ 2 - M * x i ^ 5 - D * x i ^ 3 + x i ^ 6 by ring]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hD]; ring
  have diag : ∀ k l, ∑ i ∈ s, x i ^ (k + l) ≤ (∑ i ∈ s, x i ^ k) * ∑ i ∈ s, x i ^ l := fun k l => by
    rw [mul_sum]; refine sum_le_sum fun i hi => ?_
    rw [pow_add]; exact mul_le_mul_of_nonneg_right (le k i hi) (pow_nonneg (H.x0 i) _)
  have d5 := diag 2 3
  have d7 := diag 2 5
  have d7' := diag 3 4
  have h7 : 0 ≤ ∑ i ∈ s, x i ^ 7 := sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  norm_num at d5 d7 d7'
  have M0 := H.M0
  have M1 := H.M1
  generalize ∑ i ∈ s, x i ^ 2 = B at *
  generalize ∑ i ∈ s, x i ^ 3 = D at *
  generalize ∑ i ∈ s, x i ^ 4 = F at *
  generalize ∑ i ∈ s, x i ^ 5 = P5 at *
  generalize ∑ i ∈ s, x i ^ 6 = P6 at *
  generalize ∑ i ∈ s, x i ^ 7 = P7 at *
  have r1 : B ^ 2 * (2 * D - B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith [mul_le_mul_of_nonneg_right M1 h2])
  have r2 : M * (B * D - P5) ≤ 0.3944 * (B * D - P5) := mul_le_mul_of_nonneg_right M1 (by linarith)
  have r3 : M * F ≤ 0.3944 * F := mul_le_mul_of_nonneg_right M1 h4
  have r4 : M ^ 2 * F ≤ 0.3944 ^ 2 * F := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ M0 M1 2) h4
  norm_num at r2 r3 r4
  nlinarith

/-- `w_A`, for given `B`. -/
def ww (x : ι → ℝ) (B : ℝ) (A : Finset ι) : ℝ := 7 * dd x A / 6 + 5 * aa x A ^ 2 / 6 - 5 * B / 4

theorem w3 {B D F : ℝ} (hB : B = ∑ i ∈ s, x i ^ 2) (hD : D = ∑ i ∈ s, x i ^ 3) (hF : F = ∑ i ∈ s, x i ^ 4) :
    es x 3 s (ww x B) ≤ D - (7 * (1 - M) + 5 * (2 - M)) / 6 * F + (5 / 6 + 5 / 8) * B ^ 2 - 5 * B / 24 := by
  have e : es x 3 s (ww x B) = 7 / 6 * es x 3 s (dd x) + 5 / 6 * es x 3 s (fun A => aa x A ^ 2) + (-5 * B / 4) * e1 x 3 s := by
    rw [← es_mul, ← es_mul, ← es_const, ← es_add, ← es_add]; congr 1; funext A; unfold ww; ring
  have h1 := d3 H
  have h2 := sq_le H 1
  have h3 := one3 H
  have B0 : 0 ≤ B := by rw [hB]; exact sum_nonneg fun i _ => sq_nonneg _
  have D0 : 0 ≤ D := by rw [hD]; exact sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  rw [← hB, ← hD, ← hF] at *
  norm_num at h2
  rw [e, h3]
  nlinarith [mul_nonneg B0 D0]

/-- The square of `e a + c w`. -/
theorem sq3 {B D F C e c : ℝ} (hB : B = ∑ i ∈ s, x i ^ 2) (hD : D = ∑ i ∈ s, x i ^ 3) (hF : F = ∑ i ∈ s, x i ^ 4) (hC : B ≤ C) (he : 0 ≤ e) (hc : 0 ≤ c) :
    es x 3 s (fun A => (e * aa x A + c * ww x B A) ^ 2) ≤ (e + 11 * M * c / 3) ^ 2 * (D / 2 + B ^ 2 - (2 - M) * F)
      - 5 * e * c * B ^ 2 * max 0 (1 - C - 2 * M) / 4 + 25 * c ^ 2 * B ^ 2 / 96 := by
  have B0 : 0 ≤ B := by rw [hB]; exact sum_nonneg fun i _ => sq_nonneg _
  have D0 : 0 ≤ D := by rw [hD]; exact sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  have F0 : 0 ≤ F := by rw [hF]; exact sum_nonneg fun i _ => pow_nonneg (H.x0 i) _
  have DM : D ≤ M * B := by rw [hB, hD]; exact (pows H).1
  have pt : ∀ A, A ⊆ s → A.card = 3 → (e * aa x A + c * ww x B A) ^ 2 ≤ (e + 11 * M * c / 3) ^ 2 * aa x A ^ 2 + ((-5 * c * B / 2 * e) * aa x A + 25 * c ^ 2 * B ^ 2 / 16) := fun A _ h3 => by
    have a0 : 0 ≤ aa x A := sum_nonneg fun i _ => H.x0 i
    have d0 : 0 ≤ dd x A := sum_nonneg fun i _ => sq_nonneg _
    have aM : aa x A ≤ 3 * M := by
      refine (sum_le_sum fun i _ => H.xM i).trans_eq ?_
      rw [sum_const, h3]; simp
    have dM : dd x A ≤ M * aa x A := by
      rw [aa, mul_sum]; exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (H.xM i) (H.x0 i)]
    have a2 : aa x A ^ 2 ≤ 3 * M * aa x A := by rw [sq]; exact mul_le_mul_of_nonneg_right aM a0
    obtain ⟨q, hq⟩ : ∃ q, q = 7 * dd x A / 6 + 5 * aa x A ^ 2 / 6 := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by rw [hq]; positivity
    have qM : q ≤ 11 * M / 3 * aa x A := by rw [hq]; linarith
    have e1 : e * aa x A + c * ww x B A = (e * aa x A + c * q) - 5 * c * B / 4 := by rw [hq]; unfold ww; ring
    have e2 : e * aa x A + c * q ≤ (e + 11 * M * c / 3) * aa x A := by nlinarith [mul_le_mul_of_nonneg_left qM hc]
    have e3 := pow_le_pow_left₀ (by positivity) e2 2
    rw [e1]
    nlinarith [mul_nonneg (mul_nonneg hc B0) (mul_nonneg hc q0)]
  refine (es_mono H.x0 pt).trans ?_
  rw [es_add, es_add, es_mul, es_mul, es_const]
  have h1 := d3 H
  have h2 := sq_le H 1
  have h3 := one3 H
  have h4 := a3 H
  have h5 : es x 3 s (aa x) ≥ B * max 0 (1 - C - 2 * M) / 2 := by
    have h6 : 0 ≤ es x 3 s (aa x) := es_nonneg H.x0 fun A => sum_nonneg fun i _ => H.x0 i
    rcases le_total 0 (1 - C - 2 * M) with h | h
    · rw [max_eq_right h, h4, ← hB, ← hD, ← hF]; nlinarith [mul_le_mul_of_nonneg_left hC B0]
    · rw [max_eq_left h]; linarith
  have h6 : e1 x 3 s ≤ 1 / 6 := by rw [h3, ← hB, ← hD]; nlinarith [mul_le_mul_of_nonneg_right H.M1 B0]
  rw [← hB, ← hD, ← hF] at *
  norm_num at h2
  have k1 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h1 _)) (sq_nonneg (e + 11 * M * c / 3))
  have k2 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 5 * c * B / 2 * e by positivity)
  have k3 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 25 * c ^ 2 * B ^ 2 / 16 by positivity)
  nlinarith

/-- The norm of the third level, over `b`. -/
theorem norm3 {B D F C b e c : ℝ} (hB : B = ∑ i ∈ s, x i ^ 2) (hD : D = ∑ i ∈ s, x i ^ 3) (hF : F = ∑ i ∈ s, x i ^ 4) (hC : B ≤ C) (hb : 0 < b) (he : 0 ≤ e) (hc : 0 ≤ c) :
    es x 3 s (fun A => (b + e * aa x A + c * ww x B A) ^ 2) / b ≤ b * ((1 - 3 * B + 2 * D) / 6) + e * (B - B ^ 2 - 2 * D + 2 * F)
      + 2 * c * (D - (7 * (1 - M) + 5 * (2 - M)) / 6 * F + (5 / 6 + 5 / 8) * B ^ 2 - 5 * B / 24)
      + ((e + 11 * M * c / 3) ^ 2 / b * (D / 2 + B ^ 2 - (2 - M) * F) - 5 * e * c * max 0 (1 - C - 2 * M) / (4 * b) * B ^ 2 + 25 * c ^ 2 / (96 * b) * B ^ 2) := by
  have e1 : es x 3 s (fun A => (b + e * aa x A + c * ww x B A) ^ 2) = b ^ 2 * e1 x 3 s + (2 * b * e * es x 3 s (aa x) + (2 * b * c * es x 3 s (ww x B) + es x 3 s fun A => (e * aa x A + c * ww x B A) ^ 2)) := by
    rw [← es_mul, ← es_mul, ← es_const, ← es_add, ← es_add, ← es_add]; congr 1; funext A; ring
  rw [e1, one3 H, a3 H, ← hB, ← hD, ← hF, div_le_iff₀ hb]
  have h1 := mul_le_mul_of_nonneg_left (w3 H hB hD hF) (show 0 ≤ 2 * b * c by positivity)
  have h2 := sq3 H hB hD hF hC he hc
  have e2 : (b * ((1 - 3 * B + 2 * D) / 6) + e * (B - B ^ 2 - 2 * D + 2 * F) + 2 * c * (D - (7 * (1 - M) + 5 * (2 - M)) / 6 * F + (5 / 6 + 5 / 8) * B ^ 2 - 5 * B / 24)
      + ((e + 11 * M * c / 3) ^ 2 / b * (D / 2 + B ^ 2 - (2 - M) * F) - 5 * e * c * max 0 (1 - C - 2 * M) / (4 * b) * B ^ 2 + 25 * c ^ 2 / (96 * b) * B ^ 2)) * b =
      b ^ 2 * ((1 - 3 * B + 2 * D) / 6) + 2 * b * e * ((B - B ^ 2 - 2 * D + 2 * F) / 2) + 2 * b * c * (D - (7 * (1 - M) + 5 * (2 - M)) / 6 * F + (5 / 6 + 5 / 8) * B ^ 2 - 5 * B / 24)
      + ((e + 11 * M * c / 3) ^ 2 * (D / 2 + B ^ 2 - (2 - M) * F) - 5 * e * c * B ^ 2 * max 0 (1 - C - 2 * M) / 4 + 25 * c ^ 2 * B ^ 2 / 96) := by
    generalize max 0 (1 - C - 2 * M) = m
    field_simp
  rw [e2]; linarith

/-- The fifth level, over `e`. -/
theorem norm5 {B D F e c : ℝ} (hB : B = ∑ i ∈ s, x i ^ 2) (hD : D = ∑ i ∈ s, x i ^ 3) (hF : F = ∑ i ∈ s, x i ^ 4) (he : 0 < e) (hc : 0 ≤ c) :
    es x 5 s (fun A => (3 * e + 5 * c * aa x A) ^ 2) / e ≤ 9 * e * ((1 - 10 * B + 20 * D + 15 * B ^ 2 - 20 * F) / 120) + 30 * c * ((B - 4 * D + 6 * F) / 24)
      + 25 * c ^ 2 / e * ((D - (4 - 6 * M) * F) / 24 + (B ^ 2 - F) / 6) := by
  have r1 : es x 5 s (fun A => (3 * e + 5 * c * aa x A) ^ 2) = 9 * e ^ 2 * e1 x 5 s + (30 * e * c * es x 5 s (aa x) + 25 * c ^ 2 * es x 5 s fun A => aa x A ^ 2) := by
    rw [← es_mul, ← es_mul, ← es_const, ← es_add, ← es_add]; congr 1; funext A; ring
  have h1 := one5 H
  have h2 := a5 H
  have h3 := d5 H
  have h4 := sq_le H 3
  rw [← hB, ← hD, ← hF] at *
  norm_num [Nat.factorial] at h4
  rw [r1, div_le_iff₀ he]
  have e2 : (9 * e * ((1 - 10 * B + 20 * D + 15 * B ^ 2 - 20 * F) / 120) + 30 * c * ((B - 4 * D + 6 * F) / 24) + 25 * c ^ 2 / e * ((D - (4 - 6 * M) * F) / 24 + (B ^ 2 - F) / 6)) * e =
      9 * e ^ 2 * ((1 - 10 * B + 20 * D + 15 * B ^ 2 - 20 * F) / 120) + 30 * e * c * ((B - 4 * D + 6 * F) / 24) + 25 * c ^ 2 * ((D - (4 - 6 * M) * F) / 24 + (B ^ 2 - F) / 6) := by
    field_simp
  rw [e2]
  have k1 := mul_le_mul_of_nonneg_left (show e1 x 5 s ≤ (1 - 10 * B + 20 * D + 15 * B ^ 2 - 20 * F) / 120 by linarith) (show 0 ≤ 9 * e ^ 2 by positivity)
  have k2 := mul_le_mul_of_nonneg_left (show es x 5 s (aa x) ≤ (B - 4 * D + 6 * F) / 24 by linarith) (show 0 ≤ 30 * e * c by positivity)
  have k3 := mul_le_mul_of_nonneg_left (show (es x 5 s fun A => aa x A ^ 2) ≤ (D - (4 - 6 * M) * F) / 24 + (B ^ 2 - F) / 6 by linarith) (show 0 ≤ 25 * c ^ 2 by positivity)
  linarith

end
end Every.Band.Sets
