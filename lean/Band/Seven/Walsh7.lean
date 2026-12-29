import Band.Basic
import Common.Assembly

/-! # The Walsh coefficients of `U^k`, `U = v·X`, in the sizes `3, 5, 7` for `k ≤ 7`

`coeff (U^k) S = (∏_{i ∈ S} v i) · p_k(S)`, `p_k` a polynomial in `a_S = ∑_S v i^2`, `d_S = ∑_S v i^4`, from the rule for the product with `U`. -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

def vS (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∏ i ∈ S, v i
def aS (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, v i ^ 2
def dS (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, v i ^ 4

theorem coeff_lin_mul (v : Fin n → ℝ) (g : Cube n → ℝ) (S : Finset (Fin n)) :
    coeff (fun x => lin v x * g x) S = ∑ i ∈ S, v i * coeff g (S.erase i) + ∑ i ∈ Sᶜ, v i * coeff g (insert i S) := by
  have e : ∀ x, lin v x * g x * walsh S x = ∑ i ∈ S, v i * (g x * walsh (S.erase i) x) + ∑ i ∈ Sᶜ, v i * (g x * walsh (insert i S) x) := fun x => by
    rw [lin, ← sum_add_sum_compl S, add_mul, add_mul, sum_mul, sum_mul, sum_mul, sum_mul]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [walsh, ← mul_prod_erase S _ hi, walsh]
      have : sg (x i) * sg (x i) = 1 := by unfold sg; split_ifs <;> norm_num
      linear_combination (v i * g x * ∏ j ∈ S.erase i, sg (x j)) * this
    · refine sum_congr rfl fun i hi => ?_
      rw [walsh, walsh, prod_insert (mem_compl.1 hi)]; ring
  rw [coeff, Ex_congr e, Ex_add, Ex_sum, Ex_sum]
  simp only [Ex_mul_left, coeff]

/-- One step of the table. -/
theorem mul_rule (hv : ∑ i, v i ^ 2 = 1) {g : Cube n → ℝ} {S : Finset (Fin n)} {α β γ δ α' β' : ℝ}
    (h1 : ∀ T, T.card + 1 = S.card → coeff g T = vS v T * (α + β * aS v T + γ * aS v T ^ 2 + δ * dS v T))
    (h2 : ∀ T, T.card = S.card + 1 → coeff g T = vS v T * (α' + β' * aS v T)) :
    coeff (fun x => lin v x * g x) S = vS v S * (S.card * α + β * ((S.card - 1) * aS v S) + γ * ((S.card - 2) * aS v S ^ 2 + dS v S) + δ * ((S.card - 1) * dS v S)
      + α' * (1 - aS v S) + β' * (aS v S * (1 - aS v S) + (∑ i, v i ^ 4) - dS v S)) := by
  rw [coeff_lin_mul]
  have e1 : ∀ i ∈ S, v i * coeff g (S.erase i) = vS v S * (α + β * (aS v S - v i ^ 2) + γ * (aS v S - v i ^ 2) ^ 2 + δ * (dS v S - v i ^ 4)) := fun i hi => by
    rw [h1 _ (card_erase_add_one hi)]
    have a1 : v i * vS v (S.erase i) = vS v S := mul_prod_erase S _ hi
    have a2 : aS v (S.erase i) = aS v S - v i ^ 2 := by rw [aS, aS, ← add_sum_erase S _ hi]; ring
    have a3 : dS v (S.erase i) = dS v S - v i ^ 4 := by rw [dS, dS, ← add_sum_erase S _ hi]; ring
    rw [a2, a3, ← a1]; ring
  have e2 : ∀ i ∈ Sᶜ, v i * coeff g (insert i S) = vS v S * (α' * v i ^ 2 + β' * (aS v S * v i ^ 2 + v i ^ 4)) := fun i hi => by
    have hi := mem_compl.1 hi
    rw [h2 _ (card_insert_of_notMem hi), vS, aS, prod_insert hi, sum_insert hi, ← vS, ← aS]; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum, ← mul_add]
  congr 1
  have c1 : ∑ i ∈ Sᶜ, v i ^ 2 = 1 - aS v S := by rw [aS, ← hv, ← sum_add_sum_compl S]; ring
  have c2 : ∑ i ∈ Sᶜ, v i ^ 4 = (∑ i, v i ^ 4) - dS v S := by rw [dS, ← sum_add_sum_compl S fun i => v i ^ 4]; ring
  have e3 : ∑ i ∈ S, (α + β * (aS v S - v i ^ 2) + γ * (aS v S - v i ^ 2) ^ 2 + δ * (dS v S - v i ^ 4)) =
      ∑ i ∈ S, ((α + β * aS v S + γ * aS v S ^ 2 + δ * dS v S) - (β + 2 * γ * aS v S) * v i ^ 2 + (γ - δ) * v i ^ 4) := sum_congr rfl fun i _ => by ring
  rw [e3, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, c1, c2, ← aS, ← dS]
  ring

/-- `U^k`. -/
def Up (v : Fin n → ℝ) (k : ℕ) (x : Cube n) : ℝ := lin v x ^ k
theorem Up_succ (v : Fin n → ℝ) (k : ℕ) : Up v (k + 1) = fun x => lin v x * Up v k x := by funext x; simp only [Up, pow_succ]; ring

variable (hv : ∑ i, v i ^ 2 = 1)
include hv

theorem Up_zero (k : ℕ) : ∀ S : Finset (Fin n), k < S.card → coeff (Up v k) S = 0 := by
  induction k with
  | zero =>
    intro S hS
    have : Up v 0 = walsh ∅ := by funext x; simp [Up, walsh]
    rw [this, coeff_walsh, ite_eq_right]; rintro rfl; simp at hS
  | succ k ih =>
    intro S hS
    rw [Up_succ, mul_rule hv (α := 0) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_]
    · ring
    · rw [ih T (by omega)]; ring
    · rw [ih T (by omega)]; ring

omit hv in
theorem U0_0 (T : Finset (Fin n)) (h : T.card = 0) : coeff (Up v 0) T = vS v T := by
  have : Up v 0 = walsh ∅ := by funext x; simp [Up, walsh]
  rw [card_eq_zero.1 h, this, coeff_walsh, ite_eq_left rfl]; simp [vS]
theorem U1 (T : Finset (Fin n)) (h : T.card = 1) : coeff (Up v 1) T = vS v T := by
  rw [Up_succ, mul_rule hv (α := 1) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U0_0 T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring
theorem U2_0 (T : Finset (Fin n)) (h : T.card = 0) : coeff (Up v 2) T = vS v T := by
  have h0 := card_eq_zero.1 h
  rw [Up_succ, mul_rule hv (α := 0) (β := 0) (γ := 0) (δ := 0) (α' := 1) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h0]
  · simp [aS]
  · omega
  · rw [U1 hv T (by omega)]; ring
theorem U2_2 (T : Finset (Fin n)) (h : T.card = 2) : coeff (Up v 2) T = vS v T * 2 := by
  rw [Up_succ, mul_rule hv (α := 1) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U1 hv T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring
theorem U3_1 (T : Finset (Fin n)) (h : T.card = 1) : coeff (Up v 3) T = vS v T * (3 + -2 * aS v T) := by
  rw [Up_succ, mul_rule hv (α := 1) (β := 0) (γ := 0) (δ := 0) (α' := 2) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U2_0 hv T (by omega)]; ring
  · rw [U2_2 hv T (by omega)]; ring
theorem U3_3 (T : Finset (Fin n)) (h : T.card = 3) : coeff (Up v 3) T = vS v T * 6 := by
  rw [Up_succ, mul_rule hv (α := 2) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U2_2 hv T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring
theorem U4_0 (T : Finset (Fin n)) (h : T.card = 0) : coeff (Up v 4) T = vS v T * (3 - 2 * ∑ i, v i ^ 4) := by
  have h0 := card_eq_zero.1 h
  rw [Up_succ, mul_rule hv (α := 0) (β := 0) (γ := 0) (δ := 0) (α' := 3) (β' := -2) (fun T hT => ?_) fun T hT => ?_, h0]
  · simp only [aS, dS, sum_empty, card_empty]; push_cast; ring
  · omega
  · rw [U3_1 hv T (by omega)]
theorem U4_2 (T : Finset (Fin n)) (h : T.card = 2) : coeff (Up v 4) T = vS v T * (12 + -8 * aS v T) := by
  rw [Up_succ, mul_rule hv (α := 3) (β := -2) (γ := 0) (δ := 0) (α' := 6) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U3_1 hv T (by omega)]; ring
  · rw [U3_3 hv T (by omega)]; ring
theorem U4_4 (T : Finset (Fin n)) (h : T.card = 4) : coeff (Up v 4) T = vS v T * 24 := by
  rw [Up_succ, mul_rule hv (α := 6) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U3_3 hv T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring
theorem U5_1 (T : Finset (Fin n)) (h : T.card = 1) : coeff (Up v 5) T = vS v T * (15 - 10 * (∑ i, v i ^ 4) + -20 * aS v T + 8 * aS v T ^ 2 + 8 * dS v T) := by
  rw [Up_succ, mul_rule hv (α := 3 - 2 * ∑ i, v i ^ 4) (β := 0) (γ := 0) (δ := 0) (α' := 12) (β' := -8) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U4_0 hv T (by omega)]; ring
  · rw [U4_2 hv T (by omega)]
theorem U5_3 (T : Finset (Fin n)) (h : T.card = 3) : coeff (Up v 5) T = vS v T * (60 + -40 * aS v T) := by
  rw [Up_succ, mul_rule hv (α := 12) (β := -8) (γ := 0) (δ := 0) (α' := 24) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U4_2 hv T (by omega)]; ring
  · rw [U4_4 hv T (by omega)]; ring
theorem U5_5 (T : Finset (Fin n)) (h : T.card = 5) : coeff (Up v 5) T = vS v T * 120 := by
  rw [Up_succ, mul_rule hv (α := 24) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U4_4 hv T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring
theorem U6_2 (T : Finset (Fin n)) (h : T.card = 2) : coeff (Up v 6) T = vS v T * (90 - 60 * (∑ i, v i ^ 4) + -120 * aS v T + 40 * aS v T ^ 2 + 56 * dS v T) := by
  rw [Up_succ, mul_rule hv (α := 15 - 10 * ∑ i, v i ^ 4) (β := -20) (γ := 8) (δ := 8) (α' := 60) (β' := -40) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U5_1 hv T (by omega)]
  · rw [U5_3 hv T (by omega)]
theorem U6_4 (T : Finset (Fin n)) (h : T.card = 4) : coeff (Up v 6) T = vS v T * (360 + -240 * aS v T) := by
  rw [Up_succ, mul_rule hv (α := 60) (β := -40) (γ := 0) (δ := 0) (α' := 120) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U5_3 hv T (by omega)]; ring
  · rw [U5_5 hv T (by omega)]; ring
theorem U6_6 (T : Finset (Fin n)) (h : T.card = 6) : coeff (Up v 6) T = vS v T * 720 := by
  rw [Up_succ, mul_rule hv (α := 120) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U5_5 hv T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring
theorem U7_3 (T : Finset (Fin n)) (h : T.card = 3) : coeff (Up v 7) T = vS v T * (630 - 420 * (∑ i, v i ^ 4) - 840 * aS v T + 280 * aS v T ^ 2 + 392 * dS v T) := by
  rw [Up_succ, mul_rule hv (α := 90 - 60 * ∑ i, v i ^ 4) (β := -120) (γ := 40) (δ := 56) (α' := 360) (β' := -240) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U6_2 hv T (by omega)]
  · rw [U6_4 hv T (by omega)]
theorem U7_5 (T : Finset (Fin n)) (h : T.card = 5) : coeff (Up v 7) T = vS v T * (2520 - 1680 * aS v T) := by
  rw [Up_succ, mul_rule hv (α := 360) (β := -240) (γ := 0) (δ := 0) (α' := 720) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U6_4 hv T (by omega)]; ring
  · rw [U6_6 hv T (by omega)]; ring
theorem U7_7 (T : Finset (Fin n)) (h : T.card = 7) : coeff (Up v 7) T = vS v T * 5040 := by
  rw [Up_succ, mul_rule hv (α := 720) (β := 0) (γ := 0) (δ := 0) (α' := 0) (β' := 0) (fun T hT => ?_) fun T hT => ?_, h]
  · push_cast; ring
  · rw [U6_6 hv T (by omega)]; ring
  · rw [Up_zero hv _ T (by omega)]; ring

omit hv in
/-- `P(U)`. -/
def PU (b e c u : ℝ) : ℝ := -b * (u ^ 3 - 3 * u) / 6 + e * (u ^ 5 - 10 * u ^ 3 + 15 * u) / 40 - c * (u ^ 7 - 21 * u ^ 5 + 105 * u ^ 3 - 105 * u) / 336

omit hv in
theorem coeff_PU (b e c : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : coeff (fun x => PU b e c (lin v x)) S =
    -c / 336 * coeff (Up v 7) S + (e / 40 + 21 * c / 336) * coeff (Up v 5) S + (-b / 6 - 10 * e / 40 - 105 * c / 336) * coeff (Up v 3) S
      + (3 * b / 6 + 15 * e / 40 + 105 * c / 336) * coeff (Up v 1) S := by
  simp only [coeff, ← Ex_mul_left, ← Ex_add]
  refine Ex_congr fun x => ?_
  simp only [PU, Up]; ring

theorem PU3 (b e c : ℝ) {S : Finset (Fin n)} (h : S.card = 3) : coeff (fun x => PU b e c (lin v x)) S =
    -vS v S * (b + e * aS v S + c * (7 * dS v S / 6 + 5 * aS v S ^ 2 / 6 - 5 * (∑ i, v i ^ 4) / 4)) := by
  rw [coeff_PU, U7_3 hv S h, U5_3 hv S h, U3_3 hv S h, Up_zero hv 1 S (by omega)]; ring
theorem PU5 (b e c : ℝ) {S : Finset (Fin n)} (h : S.card = 5) : coeff (fun x => PU b e c (lin v x)) S = vS v S * (3 * e + 5 * c * aS v S) := by
  rw [coeff_PU, U7_5 hv S h, U5_5 hv S h, Up_zero hv 3 S (by omega), Up_zero hv 1 S (by omega)]; ring
theorem PU7 (b e c : ℝ) {S : Finset (Fin n)} (h : S.card = 7) : coeff (fun x => PU b e c (lin v x)) S = -vS v S * (15 * c) := by
  rw [coeff_PU, U7_7 hv S h, Up_zero hv 5 S (by omega), Up_zero hv 3 S (by omega), Up_zero hv 1 S (by omega)]; ring
theorem PU9 (b e c : ℝ) {S : Finset (Fin n)} (h : 7 < S.card) : coeff (fun x => PU b e c (lin v x)) S = 0 := by
  rw [coeff_PU, Up_zero hv 7 S h, Up_zero hv 5 S (by omega), Up_zero hv 3 S (by omega), Up_zero hv 1 S (by omega)]; ring

end
end Every.Band
