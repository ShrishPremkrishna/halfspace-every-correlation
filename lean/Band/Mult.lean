import Band.Daw

/-! # The three bounds on the multiplier `g` -/
namespace Every.Band
open Real Set
noncomputable section
open Every.Need (gam)
variable {z : ℝ}

/-- Partial sums of `S(z) = z - z³/3 + z⁵/15 - …`. -/
def dd : ℕ → ℝ
  | 0 => 1
  | n + 1 => dd n * (2 * n + 1)
def Ps : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, z => Ps n z + (-1) ^ n * z ^ (2 * n + 1) / dd (n + 1)

theorem dd_pos (n : ℕ) : 0 < dd n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos ih (by positivity)

theorem Ps_deriv (n : ℕ) (z : ℝ) : HasDerivAt (Ps n) (1 - (-1) ^ n * z ^ (2 * n) / dd n - z * Ps n z) z := by
  induction n with
  | zero => simpa [Ps, dd] using hasDerivAt_const z (0 : ℝ)
  | succ n ih =>
    have h := ih.add (((hasDerivAt_pow (2 * n + 1) z).const_mul ((-1) ^ n)).div_const (dd (n + 1)))
    have hp := (dd_pos n).ne'
    have hq : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    refine h.congr_deriv ?_
    simp only [Ps, dd, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem Ps_bound (n : ℕ) (hz : 0 ≤ z) : 0 ≤ -(-1) ^ n * (Ps n z - daw z) := by
  refine barrier hz (fun x _ => Ps_deriv n x) (fun x _ => ?_) ?_
  · have h : -(-1 : ℝ) ^ n * (1 - (-1) ^ n * x ^ (2 * n) / dd n - x * Ps n x + x * Ps n x - 1) = ((-1) ^ n * (-1) ^ n) * (x ^ 2) ^ n / dd n := by
      rw [← pow_mul]; ring
    rw [h, ← mul_pow]; have := dd_pos n; norm_num; positivity
  · have : Ps n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [Ps, ih]
    rw [this, daw_zero]; simp

/-- `c/z`-type barriers. -/
theorem inv_barrier {s a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → 0 ≤ s * (α - (1 + α - β / x ^ 2) / x ^ 2 + 2 * β / x ^ 4 - β / x ^ 2))
    (h0 : 0 ≤ s * ((1 + α - β / a ^ 2) / a - daw a)) : 0 ≤ s * ((1 + α - β / b ^ 2) / b - daw b) := by
  refine barrier (U := fun x => (1 + α - β / x ^ 2) / x) (U' := fun x => -(1 + α) / x ^ 2 + 3 * β / x ^ 4) hab (fun x hx => ?_) (fun x hx => ?_) h0
  · have hx : x ≠ 0 := (ha.trans_le hx.1).ne'
    have h1 := (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).const_mul β).const_sub (1 + α) |>.mul (hasDerivAt_inv hx)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · simp; field_simp; ring
    · simp [div_eq_mul_inv]
  · have h2 := h x hx.1 hx.2
    have hx : x ≠ 0 := (ha.trans_le hx.1).ne'
    convert h2 using 2; field_simp; ring

theorem gam_nonpos (h : 1.5 ≤ z) : gam z ≤ 0 := by
  have h1 := Ps_bound 4 (z := 1.5) (by norm_num)
  have h2 := inv_barrier (s := -1) (α := 0) (β := 0) (by norm_num) h (fun x _ _ => by simp; positivity) (by norm_num [Ps, dd] at h1 ⊢; linarith)
  have hz : 0 < z := by linarith
  have h3 : 1 / z ≤ daw z := by simp at h2 ⊢; linarith
  rw [div_le_iff₀ hz] at h3
  rw [gam_daw]; linarith

theorem gam_le (h0 : 0 ≤ z) : gam z ≤ max 0 (1 - (z / 1.5) ^ 2) := by
  rcases le_total 1.5 z with h | h
  · exact (gam_nonpos h).trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    have h1 := mul_nonneg h0 (Ps_bound 4 h0)
    norm_num [Ps, dd] at h1
    rw [gam_daw]
    obtain ⟨s, hs⟩ : ∃ s, s = z ^ 2 := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by rw [hs]; positivity
    have s1 : s ≤ 2.25 := by nlinarith
    have q : 0 ≤ (2.25 - s) * (1 / 3 - (s + 2.25) / 15 + (s ^ 2 + 2.25 * s + 5.0625) / 105) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg s])
    have q2 : 0 ≤ 5 / 9 - s / 3 + s ^ 2 / 15 - s ^ 3 / 105 := by norm_num at q ⊢; linarith
    have q3 := mul_nonneg s0 q2
    have e : z * (z + -z ^ 3 / 3 + z ^ 5 / 15 + -z ^ 7 / 105) - s / 2.25 = s * (5 / 9 - s / 3 + s ^ 2 / 15 - s ^ 3 / 105) := by rw [hs]; ring
    rw [div_pow, ← hs]; norm_num at e ⊢; linarith

theorem gam_ge (h0 : 0 ≤ z) : -(1 / 3) ≤ gam z := by
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 2 → z * daw z ≤ 4 / 3 := fun z h0 h => by
    have h1 := mul_nonneg h0 (Ps_bound 7 h0)
    norm_num [Ps, dd] at h1
    have h3 : z ^ 2 ≤ 4 := by nlinarith
    obtain ⟨u, hu⟩ : ∃ u, u = 4 - z ^ 2 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by linarith
    have u4 : u ≤ 4 := by nlinarith [sq_nonneg z]
    have p1 : 0 ≤ u ^ 3 * (5 - u) := mul_nonneg (by positivity) (by linarith)
    have p2 : 0 ≤ u ^ 5 * (10 - u) := mul_nonneg (by positivity) (by linarith)
    have p3 : 0 ≤ u * (u - 1) ^ 2 := by positivity
    have e : z ^ 2 = 4 - u := by linarith
    have e2 : z * (z - daw z) = z ^ 2 - z * daw z := by ring
    have p4 : 0 ≤ u ^ 7 := by positivity
    have id : z * (z - z ^ 3 / 3 + z ^ 5 / 15 - z ^ 7 / 105 + z ^ 9 / 945 - z ^ 11 / 10395 + z ^ 13 / 135135) =
      (4 - u) - (4 - u) ^ 2 / 3 + (4 - u) ^ 3 / 15 - (4 - u) ^ 4 / 105 + (4 - u) ^ 5 / 945 - (4 - u) ^ 6 / 10395 + (4 - u) ^ 7 / 135135 := by
      rw [← e]; ring
    nlinarith
  rw [gam_daw]
  rcases le_total z 2 with h | h
  · linarith [key z h0 h]
  · have h2 := inv_barrier (s := 1) (α := 1 / 3) (β := 0) (by norm_num) h (fun x hx _ => by
      have : (1 : ℝ) / x ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have e : (1 + 1 / 3 - 0 / x ^ 2) / x ^ 2 = 4 / 3 * (1 / x ^ 2) := by ring
      rw [e]; norm_num; norm_num at this; linarith) (by have := key 2 (by norm_num) le_rfl; norm_num; linarith)
    have hz : 0 < z := by linarith
    have h3 : daw z ≤ 4 / 3 / z := by norm_num at h2 ⊢; linarith
    rw [le_div_iff₀ hz] at h3; linarith

/-- The barrier `(1 + α/z² + β/z⁴)/z`. -/
theorem inv_barrier' {a z α β : ℝ} (ha : 0 < a) (hz : a ≤ z)
    (h : ∀ x, a ≤ x → 0 ≤ (α - 1) * (x ^ 2) ^ 2 + (β - 3 * α) * x ^ 2 - 5 * β)
    (h0 : a * daw a - 1 ≤ (α + β / a ^ 2) / a ^ 2) : z * daw z - 1 ≤ (α + β / z ^ 2) / z ^ 2 := by
  have k := barrier (s := 1) (U := fun x => 1 / x + α / x ^ 3 + β / x ^ 5) (U' := fun x => -1 / x ^ 2 - 3 * α / x ^ 4 - 5 * β / x ^ 6) hz
    (fun x hx => by
      have hx : x ≠ 0 := (ha.trans_le hx.1).ne'
      have h1 := ((hasDerivAt_inv hx).add (((hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hx)).const_mul α)).add
        (((hasDerivAt_pow 5 x).inv (pow_ne_zero 5 hx)).const_mul β)
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
      · simp; field_simp; ring
      · simp [div_eq_mul_inv])
    (fun x hx => by
      have h1 := h x hx.1
      have hx : 0 < x := ha.trans_le hx.1
      have e : 1 * (-1 / x ^ 2 - 3 * α / x ^ 4 - 5 * β / x ^ 6 + x * (1 / x + α / x ^ 3 + β / x ^ 5) - 1) =
        ((α - 1) * (x ^ 2) ^ 2 + (β - 3 * α) * x ^ 2 - 5 * β) / x ^ 6 := by field_simp; ring
      rw [e]; positivity)
    (by
      have e : 1 * (1 / a + α / a ^ 3 + β / a ^ 5 - daw a) = ((α + β / a ^ 2) / a ^ 2 - (a * daw a - 1)) / a := by field_simp; ring
      rw [e]; exact div_nonneg (by linarith) ha.le)
  have hz' : 0 < z := ha.trans_le hz
  have e : 1 * (1 / z + α / z ^ 3 + β / z ^ 5 - daw z) = ((α + β / z ^ 2) / z ^ 2 - (z * daw z - 1)) / z := by field_simp; ring
  rw [e] at k
  have := mul_nonneg k hz'.le
  rw [div_mul_cancel₀ _ hz'.ne'] at this
  linarith

/-- Beyond `2.12`: `-g ≤ .2877`. -/
theorem gam_ge' (h : 2.12 ≤ z) : z * daw z - 1 ≤ 0.2877 := by
  have h1 := Ps_bound 11 (z := 2.12) (by norm_num)
  have h2 := inv_barrier (s := 1) (α := 0.2877) (β := 0) (by norm_num) h (fun x hx _ => by
    have : (1 : ℝ) / x ^ 2 ≤ 1 / 4.4944 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have e : (1 + 0.2877 - 0 / x ^ 2) / x ^ 2 = 1.2877 * (1 / x ^ 2) := by norm_num [div_eq_mul_inv]
    rw [e]; norm_num at this ⊢; linarith) (by norm_num [Ps, dd] at h1 ⊢; linarith)
  have hz : 0 < z := by linarith
  have h3 : daw z ≤ 1.2877 / z := by norm_num at h2 ⊢; linarith
  rw [le_div_iff₀ hz] at h3; norm_num at h3 ⊢; linarith

theorem gam_far (h : 1.5 ≤ z) : |gam z| ≤ 1.8 / z ^ 2 := by
  have hz : 0 < z := by linarith
  rw [abs_of_nonpos (gam_nonpos h), le_div_iff₀ (by positivity)]
  rcases le_total z 2.12 with h1 | h1
  · nlinarith [gam_ge hz.le]
  rw [gam_daw]
  rcases le_total z 2.43 with h2 | h2
  · nlinarith [gam_ge' h1]
  have A : ∀ y : ℝ, 2.43 ≤ y → y * daw y - 1 ≤ (2.2 - 2.9 / y ^ 2) / y ^ 2 := fun y hy => by
    have y0 : 0 < y := by linarith
    have a2 := inv_barrier' (α := 2.2) (β := -2.9) (by norm_num) hy (fun x hx => by nlinarith [mul_self_nonneg (x ^ 2 - 5.9)]) (by
      have := gam_ge' (z := 2.43) (by norm_num); norm_num at this ⊢; linarith)
    convert a2 using 1; ring
  rcases le_total z 2.6 with h3 | h3
  · have := A z h2
    rw [le_div_iff₀ (by positivity)] at this
    have h4 : (2.9 : ℝ) / 6.76 ≤ 2.9 / z ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    norm_num at h4 this ⊢; linarith
  · have a3 := inv_barrier' (α := 1.8) (β := 0) (by norm_num) h3 (fun x hx => by
        have h5 : 6.76 ≤ x ^ 2 := by nlinarith
        have := mul_nonneg (show 0 ≤ x ^ 2 by positivity) (show 0 ≤ 0.8 * x ^ 2 - 5.4 by linarith)
        norm_num at this ⊢; linarith) (by
      have := A 2.6 (by norm_num); norm_num at this ⊢; linarith)
    rw [zero_div, add_zero, le_div_iff₀ (by positivity)] at a3
    norm_num at a3 ⊢; linarith

end
end Every.Band
