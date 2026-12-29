import Below.Copy.Hermite
import Below.Copy.Square

/-! # The single completion, for any finite set of odd levels

`X S = f^ - H - e H` is `(f^ - V) + (V - V⁰)`; its weighted square is bounded once, by the noisy copy and by the tail `V - V⁰`. What is left is a maximum in each coefficient. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual OP Wide
open scoped Nat
noncomputable section
variable {n : ℕ}

/-- The maximum in one coefficient, `g > b`. -/
theorem complete_one {b g : ℝ} (h : b < g) (F H e z : ℝ) :
    b * F ^ 2 - 2 * F * H * z ≤ g * (F - e * H) ^ 2 + H ^ 2 * (b * e ^ 2 - 2 * e * z + (b * e - z) ^ 2 / (g - b)) := by
  have h0 : 0 < g - b := sub_pos.2 h
  have e1 : g * (F - e * H) ^ 2 + H ^ 2 * (b * e ^ 2 - 2 * e * z + (b * e - z) ^ 2 / (g - b)) - (b * F ^ 2 - 2 * F * H * z) =
      ((g - b) * (F - e * H) - H * (b * e - z)) ^ 2 / (g - b) := by field_simp; ring
  have := div_nonneg (sq_nonneg ((g - b) * (F - e * H) - H * (b * e - z))) h0.le
  linarith

/-- The two-vector Cauchy inequality with weights: `1/g ≥ 1/α + 1/ν`. -/
theorem two_cauchy {α ν g : ℝ} (hα : 0 < α) (hν : 0 < ν) (hg : g * (α + ν) ≤ α * ν) (x y : ℝ) : g * (x + y) ^ 2 ≤ α * x ^ 2 + ν * y ^ 2 := by
  have h0 : 0 < α + ν := by linarith
  have h1 : (α * ν) * (x + y) ^ 2 ≤ (α * x ^ 2 + ν * y ^ 2) * (α + ν) := by nlinarith [sq_nonneg (α * x - ν * y)]
  have h2 := mul_le_mul_of_nonneg_right hg (sq_nonneg (x + y))
  refine le_of_mul_le_mul_right ?_ h0; linarith

theorem Hr_even (v : Fin n → ℝ) {S : Finset (Fin n)} (h : ¬ Odd S.card) : Hr v S = 0 := ite_eq_right h

/-- The levels together: the scalar parts, the squares, and the linear terms with `z_S`. -/
theorem levels_split (f : Cube n → ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {J : Finset ℕ} (hJ : ∀ j ∈ J, Odd j ∧ 3 ≤ j) (u w : ℕ → ℝ) (hw : ∀ k, 0 < w k) :
    ∑ j ∈ J, u j * lev f j = (∑ j ∈ J, u j * scal f v j) + ∑ S : Finset (Fin n) with 3 ≤ S.card,
      ((if S.card ∈ J then u S.card else 0) * (Noise.coeff f S - Hr v S) ^ 2 - 2 * w S.card * ((Noise.coeff f S - Hr v S) * Hr v S * zS v J u w S)) := by
  have e1 : ∀ j ∈ J, u j * lev f j = u j * scal f v j + ∑ S : Finset (Fin n) with 3 ≤ S.card, ((if S.card = j then u j * (Noise.coeff f S - Hr v S) ^ 2 else 0) -
      2 * (if S.card < j then u j * ((Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S) else 0)) := fun j hj => by
    obtain ⟨h1, h3⟩ := hJ j hj
    rw [level_split f hv h1, scal]
    have a1 : ∑ S : Finset (Fin n) with S.card = j, (Noise.coeff f S - Hr v S) ^ 2 = ∑ S : Finset (Fin n) with 3 ≤ S.card, if S.card = j then (Noise.coeff f S - Hr v S) ^ 2 else 0 := by
      rw [← sum_filter, filter_filter]; refine sum_congr (filter_congr fun S _ => ⟨fun h => ⟨h ▸ h3, h⟩, fun h => h.2⟩) fun _ _ => rfl
    have a2 : ∑ S : Finset (Fin n) with S.card < j, (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S =
        (∑ i, (Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph j (lin v x)) {i}) +
          ∑ S : Finset (Fin n) with 3 ≤ S.card, if S.card < j then (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S else 0 := by
      have p : ∀ S : Finset (Fin n), (if S.card < j then (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S else 0) =
          (if S.card = 1 then (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S else 0) +
          (if 3 ≤ S.card then (if S.card < j then (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S else 0) else 0) := fun S => by
        by_cases k1 : S.card = 1
        · rw [ite_eq_left k1, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · by_cases k3 : 3 ≤ S.card
          · rw [ite_eq_right k1, ite_eq_left k3, zero_add]
          · have k0 : ¬ Odd S.card := fun ⟨c, hc⟩ => by omega
            rw [ite_eq_right k1, ite_eq_right k3, coeff_Ph hv h1, Hr_even v k0]; simp
      rw [sum_filter, sum_congr rfl fun S _ => p S, sum_add_distrib, ← sum_filter, ← sum_filter]
      congr 1
      have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
        ext A; simp [card_eq_one, eq_comm]
      rw [e, sum_image (by intro i _ j _ h; simpa using h)]
    rw [a1, a2, sum_sub_distrib, ← mul_sum]
    have b1 : ∀ (c : ℝ) (P : Finset (Fin n) → Prop) [DecidablePred P] (g : Finset (Fin n) → ℝ), ∑ S : Finset (Fin n) with 3 ≤ S.card, (if P S then c * g S else 0) = c * ∑ S : Finset (Fin n) with 3 ≤ S.card, if P S then g S else 0 := fun c P _ g => by
      rw [mul_sum]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [b1 (u j) (fun S => S.card = j), b1 (u j) (fun S => S.card < j)]; ring
  rw [sum_congr rfl e1, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [sum_sub_distrib, ← mul_sum, sum_ite_eq J S.card fun j => u j * (Noise.coeff f S - Hr v S) ^ 2]
  congr 1
  · split_ifs <;> simp
  · rw [mul_assoc]; congr 1
    rw [zS, ← sum_filter, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨j1, j2⟩ := mem_filter.1 hj
    have := (hw S.card).ne'
    rw [coeff_Ph hv (hJ j j1).1, ite_eq_left j2.le]; field_simp

theorem mem_Mid {c : ℕ} {S : Finset (Fin n)} : S ∈ Mid n c ↔ 3 ≤ S.card ∧ S.card < c := by simp [Mid]

/-- The levels in `J`, all below `c`, with multipliers `u j = w j * θ j`, `θ j ≤ b j`, from any family of coefficients `V⁰ = (1 + e) H`, one completion `g` with `g k > b k`,
and one bound `Y` of the weighted square of `f^ - V⁰`. -/
theorem completion (f : Cube n → ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {J : Finset ℕ} {c : ℕ} (hJ : ∀ j ∈ J, Odd j ∧ 3 ≤ j ∧ j < c) (θ w b g : ℕ → ℝ) (hw : ∀ k, 0 < w k)
    (hb0 : ∀ k, 0 ≤ b k) (hθ : ∀ j ∈ J, θ j ≤ b j) (hg : ∀ k, 3 ≤ k → k < c → b k < g k) (e : Finset (Fin n) → ℝ) {Y : ℝ}
    (hY : ∑ S ∈ Mid n c, w S.card * g S.card * (Noise.coeff f S - (1 + e S) * Hr v S) ^ 2 ≤ Y) :
    ∑ j ∈ J, w j * θ j * lev f j ≤ (∑ j ∈ J, w j * θ j * scal f v j) + Y + ∑ S ∈ Mid n c, w S.card * (Hr v S ^ 2 *
      (b S.card * e S ^ 2 - 2 * e S * zS v J (fun j => w j * θ j) w S + (b S.card * e S - zS v J (fun j => w j * θ j) w S) ^ 2 / (g S.card - b S.card))) := by
  rw [levels_split f hv (fun j hj => ⟨(hJ j hj).1, (hJ j hj).2.1⟩) (fun j => w j * θ j) w hw, add_assoc]
  refine add_le_add_right ?_ _
  refine le_trans ?_ (add_le_add_left hY _)
  have sub : Mid n c ⊆ univ.filter fun S : Finset (Fin n) => 3 ≤ S.card := fun S hS => mem_filter.2 ⟨mem_univ _, (mem_Mid.1 hS).1⟩
  rw [← sum_subset sub fun S h1 h2 => ?_, ← sum_add_distrib]
  · refine sum_le_sum fun S hS => ?_
    obtain ⟨h3, h4⟩ := mem_Mid.1 hS
    set z := zS v J (fun j => w j * θ j) w S
    have h := mul_le_mul_of_nonneg_left (complete_one (hg _ h3 h4) (Noise.coeff f S - Hr v S) (Hr v S) (e S) z) (hw S.card).le
    have h2 : (if S.card ∈ J then w S.card * θ S.card else 0) * (Noise.coeff f S - Hr v S) ^ 2 ≤ w S.card * b S.card * (Noise.coeff f S - Hr v S) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs with h4
      · exact mul_le_mul_of_nonneg_left (hθ _ h4) (hw _).le
      · exact mul_nonneg (hw _).le (hb0 _)
    have e1 : w S.card * g S.card * (Noise.coeff f S - (1 + e S) * Hr v S) ^ 2 = w S.card * (g S.card * (Noise.coeff f S - Hr v S - e S * Hr v S) ^ 2) := by ring
    rw [e1]; linarith
  · have h3 := (mem_filter.1 h1).2
    have h4 : c ≤ S.card := by by_contra h'; exact h2 (mem_Mid.2 ⟨h3, not_le.1 h'⟩)
    have h5 : zS v J (fun j => w j * θ j) w S = 0 := by
      rw [zS]; refine sum_eq_zero fun j hj => ?_
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have := (hJ j j1).2.2; omega
    rw [h5, ite_eq_right fun h => by have := (hJ _ h).2.2; omega]; ring

/-- The bound `Y` from the noisy copy and the tail `V - V⁰`. The weights: `w k (α k) ≤ ρ l ^ k`, `g k ≤ (1/α k + 1/ν)⁻¹`; `m` is any multiplier, `T = 2 π / width`. -/
theorem square_two {m : ℝ → ℝ} (hm : Mult m) {T l : ℝ} (hT : 0 < T) (hl : 0 < l) (hl1 : l ≤ 1) (v : Fin n → ℝ) {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) {c : ℕ}
    {w g α : ℕ → ℝ} {ρ ν : ℝ} (hw : ∀ k, 0 < w k) (hν : 0 < ν) (hρ : 0 ≤ ρ) (hα : ∀ k, 3 ≤ k → 0 < α k) (hαρ : ∀ k, 3 ≤ k → w k * α k ≤ ρ * l ^ k)
    (hg : ∀ k, 3 ≤ k → g k * (α k + ν) ≤ α k * ν) (V0 : Finset (Fin n) → ℝ) :
    ∑ S ∈ Mid n c, w S.card * g S.card * (Noise.coeff f S - V0 S) ^ 2 ≤
      4 * ρ * Jl m T l v * (EM m T v - Ex fun x => f x * lin v x) + ν * ∑ S ∈ Mid n c, w S.card * (VM m T v S - V0 S) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (copy_square hm hT hl hl1 v hf) hρ
  have h2 : ∑ S ∈ Mid n c, l ^ S.card * (Noise.coeff f S - VM m T v S) ^ 2 ≤ ∑ S, l ^ S.card * (Noise.coeff f S - VM m T v S) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => mul_nonneg (pow_pos hl _).le (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 hρ
  have h4 : ∑ S ∈ Mid n c, w S.card * g S.card * (Noise.coeff f S - V0 S) ^ 2 ≤
      ρ * (∑ S ∈ Mid n c, l ^ S.card * (Noise.coeff f S - VM m T v S) ^ 2) + ν * ∑ S ∈ Mid n c, w S.card * (VM m T v S - V0 S) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    have k3 := (mem_Mid.1 hS).1
    have c := mul_le_mul_of_nonneg_left (two_cauchy (hα _ k3) hν (hg _ k3) (Noise.coeff f S - VM m T v S) (VM m T v S - V0 S)) (hw S.card).le
    have d := mul_le_mul_of_nonneg_right (hαρ _ k3) (sq_nonneg (Noise.coeff f S - VM m T v S))
    rw [show Noise.coeff f S - VM m T v S + (VM m T v S - V0 S) = Noise.coeff f S - V0 S by ring] at c
    linarith
  linarith

end
end Every.Band.Copy
