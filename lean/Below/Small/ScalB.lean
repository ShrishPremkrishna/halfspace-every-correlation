import Below.Small.ScalA
import Below.Small.Brak
import Below.Copy.Hermite

/-! # The Hermite test against `H`: all collisions and corrections with their signs -/
namespace Every.Band.Small
open Real Finset Noise Every.Erasure Every.Band.Copy
open Every.Band.Dual hiding aj
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem odd_fin {F : Finset (Fin n) → ℝ} (m : ℕ) (hF : ∀ S, ¬ (Odd S.card ∧ S.card ≤ 2 * m + 1) → F S = 0) :
    ∑ S, F S = ∑ l ∈ range (m + 1), ∑ S ∈ powersetCard (2 * l + 1) univ, F S := by
  rw [← sum_filter_of_ne (s := univ) (p := fun S : Finset (Fin n) => Odd S.card ∧ S.card ≤ 2 * m + 1) fun S _ h => by by_contra c; exact h (hF S c),
    ← sum_fiberwise_of_maps_to (t := range (m + 1)) (g := fun S : Finset (Fin n) => S.card / 2) fun S hS => mem_range.2 (by have := (mem_filter.1 hS).2.2; omega)]
  refine sum_congr rfl fun l hl => sum_congr ?_ fun _ _ => rfl
  have := mem_range.1 hl
  ext S; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  constructor
  · rintro ⟨⟨⟨c, hc⟩, h2⟩, h3⟩; omega
  · intro h; exact ⟨⟨⟨l, h⟩, by omega⟩, by omega⟩

/-- `R_{m l} = a_{2l+1} (2m-1)!! / (2l-1)!!`. -/
def Rm (m l : ℕ) : ℝ := aj (2 * l + 1) * (dbl m / dbl l)
theorem Rm_nonneg (m l : ℕ) : 0 ≤ Rm m l := mul_nonneg (aj_nonneg _) (div_nonneg (dbl_pos m).le (dbl_pos l).le)
theorem Rm_eq (m l : ℕ) : Rm m l = 2 / π * (dbl m / ((2 * l + 1) * (2 ^ l * (l ! : ℝ)))) := by
  have := (dbl_pos l).ne'
  rw [Rm, aj_dbl]; field_simp

theorem test_H (hv : ∑ i, v i ^ 2 = 1) (m : ℕ) : ∑ S, Hr v S * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) S =
    ∑ l ∈ range (m + 1), Rm m l * br v (2 * l + 1) fun S => PowerSeries.coeff (m - l) (Cs v S) := by
  have hj : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [odd_fin m]
  · refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    rw [Rm, mul_right_comm, ← Hr_br, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    have c := (mem_powersetCard.1 hS).2
    rw [coeff_Ph hv hj, c, ite_eq_left (by omega), show 2 * m + 1 - 2 = 2 * m - 1 by omega, show 2 * l + 1 - 2 = 2 * l - 1 by omega, show (2 * m + 1 - (2 * l + 1)) / 2 = m - l by omega,
      dbl_nat, dbl_nat]; ring
  · intro S hS
    by_cases h : Odd S.card
    · rw [coeff_Ph hv hj, ite_eq_right fun h2 => hS ⟨h, h2⟩, mul_zero]
    · rw [Dual.Sig.Hr_even h, zero_mul]

theorem lev_H (v : Fin n → ℝ) (m : ℕ) : ∑ S : Finset (Fin n) with S.card = 2 * m + 1, Hr v S ^ 2 = aj (2 * m + 1) * br v (2 * m + 1) fun _ => 1 := by
  rw [← Hr_br]; refine sum_congr ?_ fun S _ => by ring
  ext S; simp [mem_powersetCard]

/-- The bound of all coefficients in the mean. -/
theorem br_c (hs : 0 < s) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {k : ℕ} (hk : k * s ≤ 0.4) {p : ℕ} (hp : 1 ≤ p) :
    br v k (fun S => |PowerSeries.coeff p (Cs v S)|) ≤ 0.4 * s ^ p := by
  refine (br_mono fun S _ => cS_le hs hB hvs S hp).trans ?_
  have := mul_le_mul_of_nonneg_left (br_Y hs hB hv hk).1 (show 0 ≤ s ^ p by positivity)
  have e := br_mul (v := v) k (s ^ p) (YS v s)
  unfold YS at e this
  rw [e]; linarith

/-- The part against `H`, `j = 2 m + 3 ≥ 5`. -/
theorem test_H_le (hs : 0 < s) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {m : ℕ} (hms : (2 * m + 5) * s ≤ 0.4) :
    -2 * (∑ S, Hr v S * Noise.coeff (fun x => Ph (2 * (m + 2) + 1) (lin v x)) S) + (∑ S : Finset (Fin n) with S.card = 2 * (m + 2) + 1, Hr v S ^ 2) ≤
      -aj (2 * (m + 2) + 1) + aj (2 * (m + 2) + 1) * ((m + 2) * (2 * m + 5)) * s ^ 2 - 2 / 3 * Rm (m + 2) (m + 1) * (2 * m + 3) * s ^ 2 + Rm (m + 2) m / 6 * s ^ 2 +
      2 / 3 * Rm (m + 2) (m + 1) * (2 * m + 3) * s ^ 2 * ((2 * m + 2) * s + (2 * m + 2) * (2 * m + 1) / 2 * s ^ 2) +
      2 * ∑ l ∈ range m, Rm (m + 2) l * (0.4 * s ^ (m + 2 - l)) := by
  rw [test_H hv, lev_H, sum_range_succ, sum_range_succ, sum_range_succ, Nat.sub_self, show m + 2 - (m + 1) = 1 by omega, show m + 2 - m = 2 by omega]
  have t0 : Rm (m + 2) (m + 2) = aj (2 * (m + 2) + 1) := by rw [Rm, div_self (dbl_pos _).ne', mul_one]
  have b0 : br v (2 * (m + 2) + 1) (fun S => PowerSeries.coeff 0 (Cs v S)) = br v (2 * (m + 2) + 1) fun _ => 1 := br_congr fun S _ => (cS012 v S).1
  have b1 : br v (2 * (m + 1) + 1) (fun S => PowerSeries.coeff 1 (Cs v S)) = 1 / 3 * br v (2 * (m + 1) + 1) (aS v) := by
    rw [← br_mul]; exact br_congr fun S _ => by rw [(cS012 v S).2.1]; ring
  have b2 : -(s ^ 2 / 12) ≤ br v (2 * m + 1) (fun S => PowerSeries.coeff 2 (Cs v S)) := by
    have h1 : br v (2 * m + 1) (fun _ => -(s ^ 2 / 12) * 1) ≤ br v (2 * m + 1) (fun S => PowerSeries.coeff 2 (Cs v S)) := br_mono fun S _ => by
      rw [(cS012 v S).2.2, hB]
      have := bS_nonneg v S
      have := sq_nonneg (aS v S)
      linarith
    rw [br_mul] at h1
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_left (br_one hv (2 * m + 1)) (show 0 ≤ s ^ 2 / 12 by positivity)
    linarith
  have b3 := br_one_ge hv (2 * (m + 2) + 1)
  have b4 := br_a hB hvs hv (2 * (m + 1))
  have b5 : ∀ l ∈ range m, -(Rm (m + 2) l * (0.4 * s ^ (m + 2 - l))) ≤ Rm (m + 2) l * br v (2 * l + 1) (fun S => PowerSeries.coeff (m + 2 - l) (Cs v S)) := fun l hl => by
    have hl' := mem_range.1 hl
    have h1 := br_c hs hB hvs hv (k := 2 * l + 1) (by
      have : (l : ℝ) ≤ m := by exact_mod_cast hl'.le
      push_cast; nlinarith) (show 1 ≤ m + 2 - l by omega)
    have h2 : br v (2 * l + 1) (fun S => -1 * |PowerSeries.coeff (m + 2 - l) (Cs v S)|) ≤ br v (2 * l + 1) (fun S => PowerSeries.coeff (m + 2 - l) (Cs v S)) :=
      br_mono fun S _ => by linarith [neg_abs_le (PowerSeries.coeff (m + 2 - l) (Cs v S))]
    rw [br_mul] at h2
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (Rm_nonneg _ _)
  have b6 := sum_le_sum b5
  rw [sum_neg_distrib] at b6
  rw [hB] at b3
  have r1 := Rm_nonneg (m + 2) (m + 1)
  have r2 := Rm_nonneg (m + 2) m
  have a0 := aj_nonneg (2 * (m + 2) + 1)
  have c1 := mul_le_mul_of_nonneg_left b3 a0
  have c2 := mul_le_mul_of_nonneg_left b4 r1
  have c3 := mul_le_mul_of_nonneg_left b2 r2
  rw [t0, b0, b1]
  push_cast at c1 c2 ⊢
  generalize br v (2 * (m + 2) + 1) (fun _ => 1) = X1 at *
  generalize br v (2 * (m + 1) + 1) (aS v) = X2 at *
  generalize br v (2 * m + 1) (fun S => PowerSeries.coeff 2 (Cs v S)) = X3 at *
  linarith

/-- The first degree. -/
theorem test_one {f : Cube n → ℝ} {x : ℝ} (hx : k0 ≤ x) (hf : ∀ i, Noise.coeff f {i} = x * v i)
    (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {m : ℕ} (hm : 1 ≤ m) :
    -2 * ∑ i, (Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) {i} ≤ 2 * k0 * (x - k0) * (dbl m * (0.4 * s ^ m)) := by
  have hj : Odd (2 * m + 1) := ⟨m, rfl⟩
  have k00 : 0 < k0 := by unfold k0; positivity
  have h1 : ∀ i, Hr v {i} = k0 * v i := fun i => by simp [Hr]
  have e : ∀ i, -2 * ((Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) {i}) =
      2 * k0 * (x - k0) * dbl m * (v i ^ 2 * -PowerSeries.coeff m (Cs v {i})) := fun i => by
    rw [coeff_Ph hv hj, card_singleton, ite_eq_left (by omega), show 2 * m + 1 - 2 = 2 * m - 1 by omega, show (2 * m + 1 - 1) / 2 = m by omega, dbl_nat, hf, h1]
    norm_num; ring
  rw [mul_sum, sum_congr rfl fun i _ => e i, ← mul_sum]
  have b := br_c hs hB hvs hv (k := 1) (by push_cast; linarith) hm
  have e2 : br v 1 (fun S => |PowerSeries.coeff m (Cs v S)|) = ∑ i, v i ^ 2 * |PowerSeries.coeff m (Cs v {i})| := by
    rw [br, lv, powersetCard_one, sum_map]; simp
  have h2 : ∑ i, v i ^ 2 * -PowerSeries.coeff m (Cs v {i}) ≤ 0.4 * s ^ m := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)).trans ?_
    rw [← e2]; exact b
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * k0 * (x - k0) * dbl m by
    have := dbl_pos m; have := sub_nonneg.2 hx; positivity)
  linarith

end
end Every.Band.Small
