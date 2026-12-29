import Below.Copy.Paper

/-! # `R_6 (1, 0) < .00274`, the coefficients `a_{jh}`, and `D_j = A_j + ‖F_j‖² - 2 ∑ ⟨F_k, Φ_k⟩` -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual
open scoped Nat
noncomputable section
variable {n : ℕ}

theorem Rn_six : Rn 1 3 0 < 0.00274 := by
  have a3 : Erasure.aj 3 = 2 / π / 6 := by rw [show (3 : ℕ) = 1 + 2 by norm_num, aj_step, aj_one]; push_cast; ring
  have a5 : Erasure.aj 5 = 2 / π * 3 / 40 := by rw [show (5 : ℕ) = 3 + 2 by norm_num, aj_step, a3]; push_cast; ring
  have g1 : G (1 / 2) = 1 / 3 := by
    have : arcsin (1 / 2) = π / 6 := by rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    rw [G, this]; have := pi_pos.ne'; field_simp; norm_num
  have hp : 2 / π < 0.63662 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d6]
  rw [Rn, G_one, g1]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [aj_one, a3, a5]
  set p := 2 / π
  linarith

/-- `Φ_j = κ ∑ a_{jh} U ^ (2 h + 1)`, `j = 2 m + 1`, `a_{jh} = (-1)^h (j-2)!! / ((2h+1)! 2^(m-h) (m-h)!)`. -/
theorem Ph_sum (m : ℕ) (u : ℝ) : Ph (2 * m + 1) u =
    k0 * ∑ h ∈ range (m + 1), (-1) ^ h * ((2 * m + 1 - 2)‼ : ℕ) / ((2 * h + 1)! * 2 ^ (m - h) * (m - h)! : ℝ) * u ^ (2 * h + 1) := by
  rw [Ph, hj, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega, mul_sum, mul_sum]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun h hh => ?_
  have h1 : h ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hh)
  obtain ⟨i, rfl⟩ : ∃ i, m = h + i := ⟨m - h, by omega⟩
  have e1 : h + i + 1 - 1 - h = i := by omega
  have e2 : 2 * (h + i) + 1 - 2 * i = 2 * h + 1 := by omega
  rw [e1, e2, Nat.add_sub_cancel_left]
  have e3 : (-1 : ℝ) ^ (h + i) * (-1 / 2) ^ i = (-1) ^ h / 2 ^ i := by
    rw [pow_add, div_pow, mul_assoc, ← mul_div_assoc, ← mul_pow]; norm_num; ring
  linear_combination (k0 * ((2 * (h + i) + 1 - 2)‼ : ℕ) * (1 / (i ! : ℝ)) * (u ^ (2 * h + 1) / ((2 * h + 1)! : ℝ))) * e3

/-- The last identity, for odd `j ≥ 3`: `W_j = scal + ‖F_j‖² - 2 ∑_{3 ≤ |S| < j} F_S Φ^_j (S)`; `A_j = scal f v j - G_j`. -/
theorem level_scal (f : Cube n → ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {j : ℕ} (hj' : Odd j) (h3 : 3 ≤ j) :
    lev f j = scal f v j + (∑ S : Finset (Fin n) with S.card = j, (coeff f S - Hr v S) ^ 2) - 2 * ∑ S ∈ Mid n j, (coeff f S - Hr v S) * coeff (fun x => Ph j (lin v x)) S := by
  have p : ∀ S : Finset (Fin n), (if S.card < j then (coeff f S - Hr v S) * coeff (fun x => Ph j (lin v x)) S else 0) =
      (if S.card = 1 then (coeff f S - Hr v S) * coeff (fun x => Ph j (lin v x)) S else 0) +
      (if 3 ≤ S.card ∧ S.card < j then (coeff f S - Hr v S) * coeff (fun x => Ph j (lin v x)) S else 0) := fun S => by
    by_cases k1 : S.card = 1
    · rw [ite_eq_left k1, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    · by_cases k3 : 3 ≤ S.card
      · rw [ite_eq_right k1, zero_add]; simp only [k3, true_and]
      · have k0 : ¬ Odd S.card := fun ⟨c, hc⟩ => by omega
        rw [ite_eq_right k1, ite_eq_right (show ¬ (3 ≤ S.card ∧ S.card < j) from fun h => k3 h.1), coeff_Ph hv hj', Hr_even v k0]; simp
  have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
    ext A; simp [card_eq_one, eq_comm]
  have h := level_split f hv hj'
  rw [sum_filter (fun S : Finset (Fin n) => S.card < j), sum_congr rfl fun S _ => p S, sum_add_distrib, ← sum_filter, ← sum_filter, e, sum_image (by intro i _ j _ h; simpa using h)] at h
  rw [h, scal, Mid]; ring

end
end Every.Band.Copy
