import Band.Mask.Main

/-! # Completing the two squares: (10.3) and (10.4), for sums over sets. `k = S.card - 1` -/
namespace Every.Band.Dual
open Real Finset
noncomputable section
variable {n : ℕ} {ι : Type*}

theorem cauchy (s : Finset ι) {w b c : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : ∑ i ∈ s, w i * b i ^ 2 ≤ P ^ 2)
    (h2 : ∑ i ∈ s, w i * c i ^ 2 ≤ Q ^ 2) : ∑ i ∈ s, w i * (b i * c i) ≤ P * Q := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * b i) fun i => √(w i) * c i
  have e1 : ∑ i ∈ s, √(w i) * b i * (√(w i) * c i) = ∑ i ∈ s, w i * (b i * c i) := sum_congr rfl fun i hi => by
    linear_combination (b i * c i) * mul_self_sqrt (hw i hi)
  have e : ∀ b : ι → ℝ, ∑ i ∈ s, (√(w i) * b i) ^ 2 = ∑ i ∈ s, w i * b i ^ 2 := fun b => sum_congr rfl fun i hi => by rw [mul_pow, sq_sqrt (hw i hi)]
  rw [e1, e, e] at h
  refine le_of_sq_le_sq ?_ (mul_nonneg hP hQ)
  rw [mul_pow]
  exact h.trans (mul_le_mul h1 h2 (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (sq_nonneg _))

theorem mink (s : Finset ι) {w b c : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : ∑ i ∈ s, w i * b i ^ 2 ≤ P ^ 2)
    (h2 : ∑ i ∈ s, w i * c i ^ 2 ≤ Q ^ 2) : ∑ i ∈ s, w i * (b i + c i) ^ 2 ≤ (P + Q) ^ 2 := by
  have h := cauchy s hw hP hQ h1 h2
  have e : ∑ i ∈ s, w i * (b i + c i) ^ 2 = ∑ i ∈ s, w i * b i ^ 2 + 2 * ∑ i ∈ s, w i * (b i * c i) + ∑ i ∈ s, w i * c i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]; linarith

/-- `-l t² - c t ≤ c²/(4l)`. -/
theorem quad {l : ℝ} (hl : 0 < l) (c t : ℝ) : -(l * t ^ 2) - c * t ≤ c ^ 2 / (4 * l) := by
  rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (2 * l * t + c)]

/-- One degree at least three of the lower part. -/
theorem low_one {P R W α β ρ a b : ℝ} (hR : 0 < R) (hW : 0 < W) (hα : 0 < α) (hβ : 0 < β) (hρ : ρ < 1) (h : P ^ 2 ≤ 4 * α * β * ρ * (R * W)) (u q : ℝ) :
    P * u * q - α * R * u ^ 2 - β * W * q ^ 2 - a * u - b * q ≤ a ^ 2 / R / (4 * α) + (b + P * a / R / (2 * α)) ^ 2 / W / (4 * β * (1 - ρ)) := by
  have h1 := quad (mul_pos hα hR) (a - P * q) u
  have h2 := quad (l := β * (1 - ρ) * W) (by have := sub_pos.2 hρ; positivity) (b + P * a / R / (2 * α)) q
  have h3 : (a - P * q) ^ 2 / (4 * (α * R)) = a ^ 2 / R / (4 * α) - P * a / R / (2 * α) * q + P ^ 2 / (4 * α * R) * q ^ 2 := by field_simp; ring
  have h4 : P ^ 2 / (4 * α * R) ≤ β * ρ * W := by rw [div_le_iff₀ (by positivity)]; linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg q)
  have h6 : (b + P * a / R / (2 * α)) ^ 2 / (4 * (β * (1 - ρ) * W)) = (b + P * a / R / (2 * α)) ^ 2 / W / (4 * β * (1 - ρ)) := by
    have := (sub_pos.2 hρ).ne'; field_simp
  rw [h3] at h1; rw [h6] at h2
  linarith

/-- The number `k = j - 1` of a set of odd size at least three, and the powers. -/
theorem pow_bound {d r h : ℝ} (hr : 0 < r) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hd : d ^ 2 = h * r / 2) {k : ℕ} (hk : 2 ≤ k) :
    (d ^ k) ^ 2 ≤ h ^ 2 * (r ^ k * (1 / 2) ^ k) := by
  have e : (d ^ k) ^ 2 = h ^ k * (r ^ k * (1 / 2) ^ k) := by rw [← pow_mul, mul_comm k 2, pow_mul, hd, ← mul_pow, ← mul_pow]; ring
  rw [e]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hk) (by positivity)

theorem card_cases (S : Finset (Fin n)) : Even S.card ∨ S.card = 1 ∨ 3 ≤ S.card := by
  rcases Nat.even_or_odd S.card with h | ⟨k, hk⟩
  · exact .inl h
  · right; omega

/-- (10.3), without the mixed part. -/
theorem low_sq {F Q a b : Finset (Fin n) → ℝ} {v : Fin n → ℝ} {X α β ρ d r h n1 n3 ny nb : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (_hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hd : d ^ 2 = h * r / 2) (hh : h ^ 2 = 4 * α * β * ρ)
    (ev : ∀ S : Finset (Fin n), Even S.card → F S = 0 ∧ Q S = 0) (one : ∀ i, F {i} = X * v i) (hX : 0 ≤ X) (hv : ∑ i, v i ^ 2 = 1)
    (cr : ∑ i, F {i} * Q {i} ≤ 0) (n10 : 0 ≤ n1) (ny0 : 0 ≤ ny) (nb0 : 0 ≤ nb) (A1 : ∑ i, a {i} ^ 2 ≤ n1 ^ 2)
    (A3 : ∑ S : Finset (Fin n) with 3 ≤ S.card, (1 / r) ^ (S.card - 1) * a S ^ 2 ≤ n3 ^ 2)
    (Ay : ∑ S : Finset (Fin n) with 3 ≤ S.card, 2 ^ (S.card - 1) * (d ^ (S.card - 1) * a S / r ^ (S.card - 1)) ^ 2 ≤ ny ^ 2)
    (Bb : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * b S ^ 2 ≤ nb ^ 2) :
    ∑ S : Finset (Fin n), (d ^ (S.card - 1) * F S * Q S - α * r ^ (S.card - 1) * F S ^ 2 - β * (1 / 2) ^ (S.card - 1) * Q S ^ 2 - a S * F S - b S * Q S) ≤
      X * n1 + n3 ^ 2 / (4 * α) + (nb + ny / (2 * α)) ^ 2 / (4 * β * (1 - ρ)) := by
  have hl : 0 < 1 - ρ := sub_pos.2 hρ
  set c : Finset (Fin n) → ℝ := fun S => if 3 ≤ S.card then d ^ (S.card - 1) * a S / r ^ (S.card - 1) / (2 * α) else 0 with hc
  have key : ∀ S : Finset (Fin n), d ^ (S.card - 1) * F S * Q S - α * r ^ (S.card - 1) * F S ^ 2 - β * (1 / 2) ^ (S.card - 1) * Q S ^ 2 - a S * F S - b S * Q S ≤
      (if S.card = 1 then F S * Q S - a S * F S else 0) + (if 3 ≤ S.card then (1 / r) ^ (S.card - 1) * a S ^ 2 else 0) / (4 * α) +
        2 ^ (S.card - 1) * (b S + c S) ^ 2 / (4 * β * (1 - ρ)) := fun S => by
    rcases card_cases S with hS | hS | hS
    · obtain ⟨e1, e2⟩ := ev S hS
      have n1' : S.card ≠ 1 := fun h => by rw [h] at hS; exact absurd hS (by decide)
      rw [e1, e2, ite_eq_right n1']
      have : 0 ≤ (if 3 ≤ S.card then (1 / r) ^ (S.card - 1) * a S ^ 2 else 0) / (4 * α) := div_nonneg (by split_ifs <;> positivity) (by positivity)
      have : 0 ≤ 2 ^ (S.card - 1) * (b S + c S) ^ 2 / (4 * β * (1 - ρ)) := by positivity
      simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; linarith
    · have hc0 : c S = 0 := by simp only [hc]; rw [ite_eq_right (by omega)]
      rw [ite_eq_left hS, ite_eq_right (by omega), hc0, hS]
      have h2 := quad (l := β) hβ (b S) (Q S)
      have h3 : b S ^ 2 / (4 * β) ≤ b S ^ 2 / (4 * β * (1 - ρ)) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      have h4 : 0 ≤ α * F S ^ 2 := by positivity
      norm_num; linarith
    · have hc1 : c S = d ^ (S.card - 1) * a S / r ^ (S.card - 1) / (2 * α) := by simp only [hc]; rw [ite_eq_left hS]
      rw [ite_eq_right (by omega), ite_eq_left hS, hc1]
      have hp := pow_bound hr h0 h1 hd (show 2 ≤ S.card - 1 by omega)
      rw [hh] at hp
      have h2 := low_one (a := a S) (b := b S) (pow_pos hr (S.card - 1)) (pow_pos one_half_pos (S.card - 1)) hα hβ hρ hp (F S) (Q S)
      have e1 : a S ^ 2 / r ^ (S.card - 1) = (1 / r) ^ (S.card - 1) * a S ^ 2 := by rw [one_div, inv_pow]; field_simp
      have e2 : ∀ z : ℝ, z / (1 / 2) ^ (S.card - 1) = 2 ^ (S.card - 1) * z := fun z => by rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
      rw [e1, e2] at h2
      linarith
  refine (sum_le_sum fun S _ => key S).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, sum_one fun S => F S * Q S - a S * F S, ← sum_filter, sum_sub_distrib]
  have k1 : -∑ i, a {i} * F {i} ≤ X * n1 := by
    have h2 := cauchy univ (w := fun _ => 1) (b := fun i => -a {i}) (c := v) (fun _ _ => zero_le_one) n10 zero_le_one (by simpa using A1) (by simp [hv])
    have e : -∑ i, a {i} * F {i} = X * ∑ i, 1 * (-a {i} * v i) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [one]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hX
  have k2 : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * c S ^ 2 ≤ (ny / (2 * α)) ^ 2 := by
    have e : ∀ S : Finset (Fin n), 2 ^ (S.card - 1) * c S ^ 2 =
        (if 3 ≤ S.card then 2 ^ (S.card - 1) * (d ^ (S.card - 1) * a S / r ^ (S.card - 1)) ^ 2 else 0) / (2 * α) ^ 2 := fun S => by
      simp only [hc]; split_ifs
      · rw [div_pow _ (2 * α)]; exact (mul_div_assoc _ _ _).symm
      · simp
    simp only [e]; rw [← sum_div, ← sum_filter, div_pow]
    exact div_le_div_of_nonneg_right Ay (by positivity)
  have k3 := mink univ (w := fun S : Finset (Fin n) => (2 : ℝ) ^ (S.card - 1)) (fun _ _ => by positivity) nb0 (by positivity) Bb k2
  have k4 := div_le_div_of_nonneg_right A3 (show 0 ≤ 4 * α by positivity)
  have k5 := div_le_div_of_nonneg_right k3 (show 0 ≤ 4 * β * (1 - ρ) by positivity)
  linarith

/-- The last maximum in (10.4). -/
theorem high_max {α β h e N X : ℝ} (hβ : 0 < β) (hl : 0 < 4 * α - h ^ 2 / β) :
    (N + h * X) ^ 2 / (4 * β) + e * (h * X) - α * X ^ 2 ≤ N ^ 2 / (4 * β) + h ^ 2 * (e + N / (2 * β)) ^ 2 / (4 * α - h ^ 2 / β) := by
  have h1 := quad (l := (4 * α - h ^ 2 / β) / 4) (by positivity) (-(h * (e + N / (2 * β)))) X
  have e1 : (-(h * (e + N / (2 * β)))) ^ 2 / (4 * ((4 * α - h ^ 2 / β) / 4)) = h ^ 2 * (e + N / (2 * β)) ^ 2 / (4 * α - h ^ 2 / β) := by
    rw [neg_sq, mul_pow]; congr 1; ring
  have e2 : (N + h * X) ^ 2 / (4 * β) + e * (h * X) - α * X ^ 2 =
      N ^ 2 / (4 * β) + (-((4 * α - h ^ 2 / β) / 4 * X ^ 2) - -(h * (e + N / (2 * β))) * X) := by field_simp; ring
  rw [e2]; linarith

/-- (10.4), without the mixed part. -/
theorem high_sq {F Q W Z a b : Finset (Fin n) → ℝ} {v : Fin n → ℝ} {X α β d r h n1 e w q : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (h0 : 0 < h) (h1 : h ≤ 1) (hd : d ^ 2 = h * r / 2) (hl : 0 < 4 * α - h ^ 2 / β)
    (ev : ∀ S : Finset (Fin n), Even S.card → F S = 0 ∧ Q S = 0) (one : ∀ i, F {i} = X * v i) (hX : 0 ≤ X) (hv : ∑ i, v i ^ 2 = 1)
    (cr : ∑ i, F {i} * Q {i} ≤ 0) (FW : ∀ S, F S = W S + Z S) (n10 : 0 ≤ n1) (e0 : 0 ≤ e) (w0 : 0 ≤ w) (q0 : 0 ≤ q) (A1 : ∑ i, a {i} ^ 2 ≤ n1 ^ 2)
    (Ae : ∑ S : Finset (Fin n) with 3 ≤ S.card, (1 / (h * r)) ^ (S.card - 1) * a S ^ 2 ≤ e ^ 2)
    (Zw : ∑ S : Finset (Fin n) with 3 ≤ S.card, (h * r) ^ (S.card - 1) * Z S ^ 2 ≤ w ^ 2)
    (Bb : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * b S ^ 2 ≤ q ^ 2) :
    ∑ S : Finset (Fin n), (d ^ (S.card - 1) * F S * Q S - β * (1 / 2) ^ (S.card - 1) * Q S ^ 2 - a S * F S - b S * Q S) -
        α * ∑ S : Finset (Fin n), r ^ (S.card - 1) * W S ^ 2 ≤
      X * n1 + e * w + (w + q) ^ 2 / (4 * β) + h ^ 2 * (e + (w + q) / (2 * β)) ^ 2 / (4 * α - h ^ 2 / β) := by
  have hhr : 0 < h * r := mul_pos h0 hr
  set T := univ.filter fun S : Finset (Fin n) => 3 ≤ S.card with hT
  set c : Finset (Fin n) → ℝ := fun S => if 3 ≤ S.card then d ^ (S.card - 1) * F S else 0 with hc
  set Y := √(∑ S ∈ T, r ^ (S.card - 1) * W S ^ 2) with hY
  have Y0 : 0 ≤ Y := sqrt_nonneg _
  have hY2 : Y ^ 2 = ∑ S ∈ T, r ^ (S.card - 1) * W S ^ 2 := sq_sqrt (sum_nonneg fun S _ => by positivity)
  have hYW : α * Y ^ 2 ≤ α * ∑ S : Finset (Fin n), r ^ (S.card - 1) * W S ^ 2 := by
    rw [hY2]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity) hα.le
  have key : ∀ S : Finset (Fin n), d ^ (S.card - 1) * F S * Q S - β * (1 / 2) ^ (S.card - 1) * Q S ^ 2 - a S * F S - b S * Q S ≤
      (if S.card = 1 then F S * Q S - a S * F S else 0) + (if 3 ≤ S.card then -a S * F S else 0) + 2 ^ (S.card - 1) * (-b S + c S) ^ 2 / (4 * β) := fun S => by
    have h2 := quad (l := β * (1 / 2) ^ (S.card - 1)) (by positivity) (-(-b S + c S)) (Q S)
    have e2 : (-(-b S + c S)) ^ 2 / (4 * (β * (1 / 2) ^ (S.card - 1))) = 2 ^ (S.card - 1) * (-b S + c S) ^ 2 / (4 * β) := by
      rw [neg_sq, one_div, inv_pow]; field_simp
    rw [e2] at h2
    rcases card_cases S with hS | hS | hS
    · obtain ⟨e1, e2⟩ := ev S hS
      have n1' : S.card ≠ 1 := fun h => by rw [h] at hS; exact absurd hS (by decide)
      rw [e2] at h2
      simp only [e1, e2, n1', mul_zero, ite_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero] at h2 ⊢
      linarith
    · have hc0 : c S = 0 := by simp only [hc]; rw [ite_eq_right (by omega)]
      rw [hc0, hS] at h2
      rw [ite_eq_left hS, ite_eq_right (by omega), hc0, hS]
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, add_zero] at h2 ⊢; linarith
    · have hc1 : c S = d ^ (S.card - 1) * F S := by simp only [hc]; rw [ite_eq_left hS]
      rw [ite_eq_right (by omega), ite_eq_left hS]
      nth_rewrite 1 [hc1] at h2; linarith
  have kF : ∑ S ∈ T, (h * r) ^ (S.card - 1) * F S ^ 2 ≤ (h * Y + w) ^ 2 := by
    have h2 : ∑ S ∈ T, (h * r) ^ (S.card - 1) * W S ^ 2 ≤ (h * Y) ^ 2 := by
      rw [mul_pow, hY2, mul_sum]; refine sum_le_sum fun S hS => ?_
      have hS' : 3 ≤ S.card := (mem_filter.1 hS).2
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1 (by omega)) (by positivity)
    have h3 := mink T (w := fun S : Finset (Fin n) => (h * r) ^ (S.card - 1)) (fun _ _ => by positivity) (mul_nonneg h0.le Y0) w0 h2 Zw
    simp only [FW]; exact h3
  have k1 : -∑ i, a {i} * F {i} ≤ X * n1 := by
    have h2 := cauchy univ (w := fun _ => 1) (b := fun i => -a {i}) (c := v) (fun _ _ => zero_le_one) n10 zero_le_one (by simpa using A1) (by simp [hv])
    have e : -∑ i, a {i} * F {i} = X * ∑ i, 1 * (-a {i} * v i) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [one]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hX
  have k2 : ∑ S ∈ T, -a S * F S ≤ e * (h * Y + w) := by
    have h2 := cauchy T (w := fun _ => 1) (b := fun S => -(√((1 / (h * r)) ^ (S.card - 1)) * a S)) (c := fun S => √((h * r) ^ (S.card - 1)) * F S)
      (fun _ _ => zero_le_one) e0 (show 0 ≤ h * Y + w by positivity)
      (by refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) Ae; rw [neg_sq, mul_pow, sq_sqrt (by positivity), one_mul])
      (by refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) kF; rw [mul_pow, sq_sqrt (by positivity), one_mul])
    refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) h2
    have e3 : √((1 / (h * r)) ^ (S.card - 1)) * √((h * r) ^ (S.card - 1)) = 1 := by
      rw [← sqrt_mul (by positivity), ← mul_pow, one_div, inv_mul_cancel₀ hhr.ne', one_pow, sqrt_one]
    linear_combination (a S * F S) * e3
  have k3 : ∑ S : Finset (Fin n), 2 ^ (S.card - 1) * (-b S + c S) ^ 2 ≤ (q + (h * Y + w)) ^ 2 := by
    refine mink univ (w := fun S : Finset (Fin n) => (2 : ℝ) ^ (S.card - 1)) (fun _ _ => by positivity) q0 (by positivity) (by simpa only [neg_sq] using Bb) ?_
    refine le_trans (le_of_eq ?_) kF
    rw [hT, sum_filter]; refine sum_congr rfl fun S _ => ?_
    simp only [hc]; split_ifs
    · have : (d ^ (S.card - 1)) ^ 2 = (h * r / 2) ^ (S.card - 1) := by rw [← hd]; ring
      rw [mul_pow, this, ← mul_assoc, ← mul_pow]; congr 2; ring
    · simp
  have k4 := div_le_div_of_nonneg_right k3 (show 0 ≤ 4 * β by positivity)
  have k5 := high_max (e := e) (N := w + q) (X := Y) hβ hl
  have k6 := sum_le_sum fun S (_ : S ∈ univ) => key S
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_one fun S => F S * Q S - a S * F S, ← sum_filter] at k6
  have k7 : ∑ i, (F {i} * Q {i} - a {i} * F {i}) = ∑ i, F {i} * Q {i} - ∑ i, a {i} * F {i} := sum_sub_distrib _ _
  have e6 : (q + (h * Y + w)) ^ 2 = (w + q + h * Y) ^ 2 := by ring
  rw [e6] at k4
  linarith
end
end Every.Band.Dual
