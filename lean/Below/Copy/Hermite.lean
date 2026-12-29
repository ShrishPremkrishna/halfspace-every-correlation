import Below.Copy.Defs

/-! # The Hermite tests for every odd degree

`hj j u = He_j (u) / j!`. Its generating function `exp (λ u - λ²/2)` at `u = ∑ v_i x_i`, `∑ v_i² = 1`, is a product over the coordinates; the mean against `x_S` gives
`λ ^ |S| ∏ v_S` times the series `∏ F_0 (y v_i²) ∏ T_0 (y v_i²)` at `y = -λ²`. -/
namespace Every.Band.Copy
open Real Finset Noise Every.Erasure Every.Band.Dual
open scoped PowerSeries
open scoped Nat
noncomputable section
variable {n : ℕ}

theorem coeff_ex (u : ℝ) (m : ℕ) : PowerSeries.coeff m (PowerSeries.rescale u (PowerSeries.exp ℝ)) = u ^ m / (m ! : ℝ) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]; simp [div_eq_mul_inv]

theorem hj_gen (j : ℕ) (u : ℝ) :
    PowerSeries.coeff j (PowerSeries.rescale u (PowerSeries.exp ℝ) * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ))) = hj j u := by
  rw [PowerSeries.coeff_mul, hj]
  symm
  refine sum_of_injOn (fun i => (j - 2 * i, 2 * i)) (fun a _ b _ h => by simpa using congrArg Prod.snd h) (fun i hi => ?_) (fun q hq hn => ?_) fun i hi => ?_
  · simp only [mem_coe, mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hi ⊢; omega
  · obtain ⟨a, b⟩ := q
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    simp only at hq ⊢
    rw [PowerSeries.coeff_expand_of_not_dvd, mul_zero]
    rintro ⟨c, rfl⟩
    refine hn ⟨c, by simp only [mem_coe, mem_range]; omega, ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega
  · simp only
    rw [coeff_ex, PowerSeries.coeff_expand_mul, coeff_ex]; ring

theorem prod_ex {ι : Type*} (s : Finset ι) (a : ι → ℝ) : ∏ i ∈ s, PowerSeries.rescale (a i) (PowerSeries.exp ℝ) = PowerSeries.rescale (∑ i ∈ s, a i) (PowerSeries.exp ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext m; rw [prod_empty, sum_empty, coeff_ex, PowerSeries.coeff_one]; rcases m with _ | m <;> simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, PowerSeries.exp_mul_exp_eq_exp_add]

/-- One coordinate, outside and inside `S`. -/
theorem one_even (a : ℝ) : PowerSeries.rescale a (PowerSeries.exp ℝ) + PowerSeries.rescale (-a) (PowerSeries.exp ℝ) =
    PowerSeries.C (2 : ℝ) * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-a ^ 2) (PowerSeries.mk fun i => (-1) ^ i / ((2 * i)! : ℝ))) := by
  ext m
  rw [map_add, coeff_ex, coeff_ex, PowerSeries.coeff_C_mul]
  rcases Nat.even_or_odd m with h | h
  · obtain ⟨c, rfl⟩ := even_iff_two_dvd.1 h
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, h.neg_pow]
    rw [neg_pow (a ^ 2), show ((-1 : ℝ) ^ c * (a ^ 2) ^ c) * ((-1) ^ c / ((2 * c)! : ℝ)) = ((-1) ^ c * (-1) ^ c) * ((a ^ 2) ^ c / ((2 * c)! : ℝ)) by ring, ← mul_pow, ← pow_mul]
    norm_num; ring
  · rw [PowerSeries.coeff_expand_of_not_dvd, h.neg_pow]
    · ring
    · exact fun h' => (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h')

theorem one_odd (a : ℝ) : PowerSeries.rescale a (PowerSeries.exp ℝ) - PowerSeries.rescale (-a) (PowerSeries.exp ℝ) =
    PowerSeries.C (2 : ℝ) * (PowerSeries.C a * PowerSeries.X * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-a ^ 2) (PowerSeries.mk fun i => (-1) ^ i / ((2 * i + 1)! : ℝ)))) := by
  ext m
  rw [map_sub, coeff_ex, coeff_ex, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul]
  rcases m with _ | m
  · simp
  rw [PowerSeries.coeff_succ_X_mul]
  rcases Nat.even_or_odd m with h | h
  · obtain ⟨c, rfl⟩ := even_iff_two_dvd.1 h
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, h.add_one.neg_pow]
    rw [neg_pow (a ^ 2), show ((-1 : ℝ) ^ c * (a ^ 2) ^ c) * ((-1) ^ c / ((2 * c + 1)! : ℝ)) = ((-1) ^ c * (-1) ^ c) * ((a ^ 2) ^ c / ((2 * c + 1)! : ℝ)) by ring, ← mul_pow, ← pow_mul, pow_succ]
    norm_num; ring
  · rw [PowerSeries.coeff_expand_of_not_dvd, h.add_one.neg_pow]
    · ring
    · exact fun h' => (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h')

theorem expand_mul' (f g : ℝ⟦X⟧) : PowerSeries.expand 2 two_ne_zero (f * g) = PowerSeries.expand 2 two_ne_zero f * PowerSeries.expand 2 two_ne_zero g := map_mul _ _ _

/-- The generating function against `x_S`. -/
theorem gen_mean {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (S : Finset (Fin n)) :
    ∑ x : Cube n, PowerSeries.C (walsh S x) * (PowerSeries.rescale (lin v x) (PowerSeries.exp ℝ) * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ))) =
      PowerSeries.C ((2 : ℝ) ^ n * ∏ i ∈ S, v i) * (PowerSeries.X ^ S.card * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 : ℝ) (Cs v S))) := by
  set g : Fin n → Bool → ℝ⟦X⟧ := fun i b => PowerSeries.C (if i ∈ S then sg b else 1) *
    (PowerSeries.rescale (v i * sg b) (PowerSeries.exp ℝ) * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-(v i ^ 2) / 2) (PowerSeries.exp ℝ))) with hg
  have h1 : ∀ x : Cube n, PowerSeries.C (walsh S x) * (PowerSeries.rescale (lin v x) (PowerSeries.exp ℝ) * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ))) = ∏ i, g i (x i) := fun x => by
    simp only [hg]
    rw [prod_mul_distrib, prod_mul_distrib, prod_ex, ← map_prod, ← map_prod, prod_ex, ← lin]
    congr 2
    · rw [walsh, prod_ite_mem, univ_inter]
    · congr 3; rw [← sum_div, sum_neg_distrib, hv]
  have h2 : ∑ x : Cube n, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
    have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g
    rw [Fintype.piFinset_univ] at h
    rw [← h]; simp
  have h3 : ∀ i, g i true + g i false = PowerSeries.C (2 : ℝ) * ((if i ∈ S then PowerSeries.C (v i) else 1) * ((if i ∈ S then PowerSeries.X else 1) *
      PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 : ℝ) (PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s))))) := fun i => by
    have e1 : ∀ A : ℝ⟦X⟧, PowerSeries.rescale (-1 : ℝ) (PowerSeries.rescale (v i ^ 2) (PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) * A)) = PowerSeries.rescale (-(v i ^ 2) / 2) (PowerSeries.exp ℝ) * PowerSeries.rescale (-v i ^ 2) A := fun A => by
      rw [map_mul, map_mul, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale]; congr 3 <;> ring
    simp only [hg, sg, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      rw [T0s, e1, expand_mul']
      have := one_odd (v i)
      have c1 : (PowerSeries.C (-1 : ℝ) : ℝ⟦X⟧) = -1 := by simp
      rw [c1, map_one]
      linear_combination (PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-(v i ^ 2) / 2) (PowerSeries.exp ℝ))) * this
    · simp only [ite_eq_right hi]
      rw [F0s, e1, expand_mul']
      have := one_even (v i)
      rw [map_one]
      linear_combination (PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-(v i ^ 2) / 2) (PowerSeries.exp ℝ))) * this
  have p1 : ∏ _i : Fin n, (PowerSeries.C (2 : ℝ) : ℝ⟦X⟧) = PowerSeries.C ((2 : ℝ) ^ n) := by rw [prod_const, card_univ, Fintype.card_fin, map_pow]
  have p2 : ∏ i, (if i ∈ S then PowerSeries.C (v i) else (1 : ℝ⟦X⟧)) = PowerSeries.C (∏ i ∈ S, v i) := by rw [prod_ite_mem, univ_inter, map_prod]
  have p3 : ∏ i, (if i ∈ S then PowerSeries.X else (1 : ℝ⟦X⟧)) = PowerSeries.X ^ S.card := by rw [prod_ite_mem, univ_inter, prod_const]
  have p4 : ∏ i, PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 : ℝ) (PowerSeries.rescale (v i ^ 2) (if i ∈ S then T0s else F0s))) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 : ℝ) (Cs v S)) := by rw [Cs, map_prod, map_prod]
  rw [sum_congr rfl fun x _ => h1 x, h2, prod_congr rfl fun i _ => h3 i, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, p1, p2, p3, p4, map_mul]
  ring

theorem coeff_hj {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) (j : ℕ) (S : Finset (Fin n)) :
    Noise.coeff (fun x => hj j (lin v x)) S = if S.card ≤ j ∧ Even (j - S.card) then
      (-1) ^ ((j - S.card) / 2) * (∏ i ∈ S, v i) * PowerSeries.coeff ((j - S.card) / 2) (Cs v S) else 0 := by
  have h := congrArg (PowerSeries.coeff j) (gen_mean hv S)
  rw [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  have e : ∀ x : Cube n, PowerSeries.coeff j (PowerSeries.C (walsh S x) * (PowerSeries.rescale (lin v x) (PowerSeries.exp ℝ) * PowerSeries.expand 2 two_ne_zero (PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ)))) =
      hj j (lin v x) * walsh S x := fun x => by rw [PowerSeries.coeff_C_mul, hj_gen, mul_comm]
  rw [sum_congr rfl fun x _ => e x] at h
  rw [Noise.coeff, Ex, h]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  by_cases h1 : S.card ≤ j
  · by_cases h3 : Even (j - S.card)
    · rw [ite_eq_left h1, ite_eq_left (show S.card ≤ j ∧ Even (j - S.card) from ⟨h1, h3⟩)]
      obtain ⟨c, hc⟩ := even_iff_two_dvd.1 h3
      rw [hc, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, Nat.mul_div_cancel_left c two_pos]; field_simp
    · rw [ite_eq_left h1, ite_eq_right (show ¬ (S.card ≤ j ∧ Even (j - S.card)) from fun h' => h3 h'.2), PowerSeries.coeff_expand_of_not_dvd, mul_zero, zero_div]
      exact fun h' => h3 (even_iff_two_dvd.2 h')
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (S.card ≤ j ∧ Even (j - S.card)) from fun h' => h1 h'.1), mul_zero, zero_div]

/-- The coefficients of `Φ_j` by the predictor `H`. -/
theorem coeff_Ph {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {j : ℕ} (hj' : Odd j) (S : Finset (Fin n)) :
    Noise.coeff (fun x => Ph j (lin v x)) S = if S.card ≤ j then
      Hr v S * (((j - 2)‼ : ℕ) / ((S.card - 2)‼ : ℕ)) * PowerSeries.coeff ((j - S.card) / 2) (Cs v S) else 0 := by
  have e : Noise.coeff (fun x => Ph j (lin v x)) S = k0 * (-1) ^ ((j - 1) / 2) * ((j - 2)‼ : ℕ) * Noise.coeff (fun x => hj j (lin v x)) S := by
    rw [Noise.coeff, Noise.coeff, ← Ex_mul_left]; exact Ex_congr fun x => by rw [Ph]; ring
  rw [e, coeff_hj hv]
  by_cases h1 : S.card ≤ j
  · rw [ite_eq_left h1, Hr]
    by_cases h2 : Odd S.card
    · have h3 : Even (j - S.card) := Nat.Odd.sub_odd hj' h2
      rw [ite_eq_left (show S.card ≤ j ∧ Even (j - S.card) from ⟨h1, h3⟩), ite_eq_left h2]
      have h4 : (((S.card - 2)‼ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      have h5 : (-1 : ℝ) ^ ((j - 1) / 2) * (-1) ^ ((j - S.card) / 2) = (-1) ^ ((S.card - 1) / 2) := by
        obtain ⟨a, ha⟩ := h2
        obtain ⟨b, hb⟩ := hj'
        rw [ha, hb, ← pow_add, show (2 * b + 1 - 1) / 2 + (2 * b + 1 - (2 * a + 1)) / 2 = (2 * a + 1 - 1) / 2 + 2 * (b - a) by omega, pow_add, pow_mul (-1 : ℝ) 2]; norm_num
      rw [← h5]; field_simp
    · have h7 : ¬ (S.card ≤ j ∧ Even (j - S.card)) := fun h' => by
        have h6 := Nat.not_odd_iff_even.1 h2
        exact absurd ((Nat.even_sub h1).1 h'.2 |>.2 h6) (Nat.not_even_iff_odd.2 hj')
      rw [ite_eq_right h7, ite_eq_right h2, zero_mul, zero_mul, mul_zero]
  · rw [ite_eq_right (show ¬ (S.card ≤ j ∧ Even (j - S.card)) from fun h' => h1 h'.1), ite_eq_right h1, mul_zero]

theorem Cs_zero (v : Fin n → ℝ) (S : Finset (Fin n)) : PowerSeries.coeff 0 (Cs v S) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Cs, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul]
  have h0 : PowerSeries.constantCoeff (PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ex]; simp
  split_ifs
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, T0s, map_mul, h0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, F0s, map_mul, h0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

/-- The top projection of `Φ_j` is `H_j`. -/
theorem coeff_Ph_top {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} (hS : Odd S.card) : Noise.coeff (fun x => Ph S.card (lin v x)) S = Hr v S := by
  rw [coeff_Ph hv hS, ite_eq_left le_rfl, Nat.sub_self, Nat.zero_div, Cs_zero, mul_one, div_self, mul_one]
  exact_mod_cast (Nat.doubleFactorial_pos _).ne'

/-- The Hermite test, for every odd `j` and every `f` on the cube, with `F = f^ - H`. -/
theorem level_split (f : Cube n → ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) {j : ℕ} (hj' : Odd j) :
    lev f j = 2 * (Ex fun x => f x * Ph j (lin v x)) - 2 * (∑ S, Hr v S * Noise.coeff (fun x => Ph j (lin v x)) S) + (∑ S : Finset (Fin n) with S.card = j, Hr v S ^ 2) +
      (∑ S : Finset (Fin n) with S.card = j, (Noise.coeff f S - Hr v S) ^ 2) -
      2 * ∑ S : Finset (Fin n) with S.card < j, (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S := by
  have h1 : ∀ S : Finset (Fin n), (if S.card = j then Noise.coeff f S ^ 2 else 0) = 2 * (Noise.coeff f S * Noise.coeff (fun x => Ph j (lin v x)) S) -
      2 * (Hr v S * Noise.coeff (fun x => Ph j (lin v x)) S) + (if S.card = j then Hr v S ^ 2 else 0) + (if S.card = j then (Noise.coeff f S - Hr v S) ^ 2 else 0) -
      2 * (if S.card < j then (Noise.coeff f S - Hr v S) * Noise.coeff (fun x => Ph j (lin v x)) S else 0) := fun S => by
    rcases lt_trichotomy S.card j with h | h | h
    · simp only [ite_eq_right h.ne, ite_eq_left h]; ring
    · subst h; simp only [ite_true, lt_irrefl, ite_false]; rw [coeff_Ph_top hv hj']; ring
    · simp only [ite_eq_right h.ne', ite_eq_right h.not_gt]; rw [coeff_Ph hv hj', ite_eq_right h.not_ge]; ring
  rw [lev, sum_filter, sum_congr rfl fun S _ => h1 S, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← parseval, sum_filter, sum_filter, sum_filter]

end
end Every.Band.Copy
