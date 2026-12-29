import Band.Basic
import Band.Mask.Price

/-! # The mask inequality -/
namespace Every.Band
open Real Finset Noise Every.Erasure OP Wide
noncomputable section
variable {n : ℕ} {p r : ℝ} {a : Fin n → ℝ}

theorem nx_pos (ha : Strict a) : 0 < nx a := by
  refine (sqrt_nonneg _).lt_of_ne fun h => ?_
  have h1 : ∑ i, coeff (sgn a) {i} ^ 2 = 0 := by rw [← nx_sq, nx, ← h]; norm_num
  have h2 : ∀ i, coeff (sgn a) {i} = 0 := fun i => by
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (coeff (sgn a) {i})).1 h1 i (mem_univ i)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have h3 : (Ex fun x => sgn a x * lin a x) = 0 := by
    rw [Ex_mul_lin, dot]; exact sum_eq_zero fun i _ => by rw [← coeff_single, h2, mul_zero]
  have h4 : ∀ x, 0 < sgn a x * lin a x := fun x => by
    rcases lt_or_gt_of_ne (ha x) with h | h
    · rw [sgn, Real.sign_of_neg h]; linarith
    · rw [sgn, Real.sign_of_pos h]; linarith
  have h5 : 0 < Ex fun x => sgn a x * lin a x := by
    unfold Ex; exact div_pos (sum_pos (fun x _ => h4 x) univ_nonempty) (by positivity)
  linarith

theorem vis_dep (a : Fin n → ℝ) (I : Finset (Fin n)) : Dep I (vis a I) := fun x y h => by
  unfold vis lin restr; congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [h i hi]
  · simp [hi]

theorem sum_one (F : Finset (Fin n) → ℝ) : (∑ A, if A.card = 1 then F A else 0) = ∑ i, F {i} := by
  have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
    ext A; simp [card_eq_one, eq_comm]
  rw [← sum_filter, e, sum_image (by intro i _ j _ h; simpa using h)]

/-- One coefficient: Young. -/
theorem young {f Q t g d : ℝ} (hg : 0 < g) (hd : 0 ≤ d) (hdt : 2 * d ^ 2 = t) (k : ℕ) (hf : Even k → f = 0) :
    f * (d ^ k * Q) ≤ d * ((if k = 1 then f * Q else 0) + g * (if 3 ≤ k then t ^ (k - 2) * f ^ 2 else 0) +
      t / (4 * g) * (2 * ((1 / 2) ^ k * Q ^ 2) - if k = 1 then Q ^ 2 else 0)) := by
  have ht : 0 ≤ t := by rw [← hdt]; positivity
  by_cases h1 : k = 1
  · subst h1; norm_num; exact le_of_eq (by ring)
  rcases Nat.even_or_odd k with h | h
  · rw [hf h]
    simp only [h1, ite_false, zero_mul, zero_pow (two_ne_zero), mul_zero, ite_self, zero_add, sub_zero]
    exact mul_nonneg hd (by positivity)
  · obtain ⟨m, rfl⟩ := h
    have hm : 1 ≤ m := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega), show 2 * (1 + j) + 1 - 2 = 2 * j + 1 by omega]
    have e : g * (t ^ (2 * j + 1) * f ^ 2) + t / (4 * g) * (2 * ((1 / 2) ^ (2 * (1 + j) + 1) * Q ^ 2)) - f * (d ^ (2 * (1 + j)) * Q) =
        t / g * (g * t ^ j * f - (1 / 2) ^ j / 4 * Q) ^ 2 := by
      have h2 : d ^ (2 * (1 + j)) = (t * (1 / 2)) ^ (1 + j) := by rw [pow_mul, ← hdt]; congr 1; ring
      rw [h2]; field_simp; ring
    have e2 := mul_nonneg hd (show 0 ≤ t / g * (g * t ^ j * f - (1 / 2) ^ j / 4 * Q) ^ 2 by positivity)
    rw [← e] at e2
    have e3 : d ^ (2 * (1 + j) + 1) = d * d ^ (2 * (1 + j)) := by ring
    rw [e3]; linarith

/-- The mask inequality. -/
theorem nine (hp : 0 < p) (hp1 : p < 1 / 2) (ha : Strict a) (hf : stab (1 - 2 * p) (sgn a) ≤ G (1 - 2 * p)) {g : ℝ} (hg : 0 < g) :
    G √p / √p ≤ nx a * yy p a (dir a) + g * tail (2 * p) (sgn a) + 2 * p / (4 * g) * (2 / 3 - yy p a (dir a) ^ 2 - LL p a (dir a)) := by
  have hd := sqrt_pos.2 hp
  have hx := nx_pos ha
  set v := dir a with hv
  set y := yy p a v with hy
  set Q : Finset (Fin n) → ℝ := fun A => EQ p fun I x => vis a I x * YS p A I x with hQ
  have Qs : ∀ i, Q {i} = Q1 p a i := fun i => by simp only [hQ, YS, prod_singleton, Q1]
  have h1 : G √p ≤ EQ p fun I x => sgn a x * vis a I x := by
    have h := peres p ha
    rw [G_double hp.le (by linarith)] at hf
    change 1 - stab (1 - 2 * p) (sgn a) = 2 * EQ p fun I x => sgn a x * vis a I x at h
    linarith
  have h2 : (EQ p fun I x => sgn a x * vis a I x) = ∑ A, coeff (sgn a) A * (√p ^ A.card * Q A) := by
    simp only [EQ, parseval, EI_sum, EI_mul_left]
    refine sum_congr rfl fun A _ => ?_
    rw [hQ]; simp only []; rw [EQ_YS (vis_dep a) A, qc]; field_simp
  have h3 := sum_le_sum fun A (_ : A ∈ univ) => young (f := coeff (sgn a) A) (Q := Q A) (t := 2 * p) hg hd.le (by rw [sq_sqrt hp.le]) A.card fun h => coeff_odd (sgn_opp a) h
  rw [← h2, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_one (fun A => coeff (sgn a) A * Q A), sum_one (fun A => Q A ^ 2), ← sum_filter] at h3
  simp only [Qs] at h3
  have h4 : ∑ i, coeff (sgn a) {i} * Q1 p a i = nx a * y := by
    rw [hy, yy_eq, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [hv, dir]; field_simp
  have h5 : ∑ i, Q1 p a i ^ 2 = y ^ 2 + ∑ i, (Q1 p a i - y * v i) ^ 2 := by
    have k : ∀ i, (Q1 p a i - y * v i) ^ 2 = Q1 p a i ^ 2 - 2 * y * (v i * Q1 p a i) + y ^ 2 * v i ^ 2 := fun i => by ring
    simp only [k]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← yy_eq p a v, dir_unit hx]; ring
  have h6 := gram_mask hp hp1 a
  rw [h4, h5] at h3
  rw [div_le_iff₀ hd, mul_comm]
  refine h1.trans (h3.trans (mul_le_mul_of_nonneg_left ?_ hd.le))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [LL, offN]; linarith

/-- The denominator of the price. -/
theorem fst_ge {B D M : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) (hB : 0 < B) (hD : 0 ≤ D) (hDM : D ≤ M * B) (hDB : D ^ 2 ≤ B ^ 3) :
    r * (D - B ^ 2) + (1 - r) * (B - D) ≤ (1 - r) * Fst r M * B := by
  have ht : 0 < 1 - r := by linarith
  set e := D / B with he
  have hDe : D = e * B := by rw [he]; field_simp
  have e0 : 0 ≤ e := by positivity
  have eM : e ≤ M := by rw [he, div_le_iff₀ hB]; exact hDM
  have eB : e ^ 2 ≤ B := by rw [he, div_pow, div_le_iff₀ (by positivity)]; linarith [show B * B ^ 2 = B ^ 3 by ring]
  have h : (1 - r) * Fst r M = (1 - r) + (2 * r - 1) * ust r M - r * ust r M ^ 2 := by unfold Fst; field_simp; ring
  have k : (2 * r - 1) * e - r * e ^ 2 ≤ (2 * r - 1) * ust r M - r * ust r M ^ 2 := by
    unfold ust
    rcases le_total M ((2 * r - 1) / (2 * r)) with h1 | h1
    · rw [min_eq_left h1]
      rw [le_div_iff₀ (by linarith)] at h1
      nlinarith [mul_nonneg (sub_nonneg.2 eM) (show 0 ≤ (2 * r - 1) - r * (M + e) by nlinarith)]
    · rw [min_eq_right h1]
      have : (2 * r - 1) * ((2 * r - 1) / (2 * r)) - r * ((2 * r - 1) / (2 * r)) ^ 2 - ((2 * r - 1) * e - r * e ^ 2) = r * (e - (2 * r - 1) / (2 * r)) ^ 2 := by
        field_simp; ring
      linarith [mul_nonneg (show 0 ≤ r by linarith) (sq_nonneg (e - (2 * r - 1) / (2 * r)))]
  rw [h, hDe]
  have k2 := mul_le_mul_of_nonneg_left eB (show 0 ≤ r by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (show (1 - r) + (2 * r - 1) * e - r * B ≤ (1 - r) + (2 * r - 1) * ust r M - r * ust r M ^ 2 by linarith) hB.le]

/-- **The mask.** -/
theorem mask : Mask := by
  intro n a r C M hr hr1 hf hC hM
  have hx := nx_pos hf.1
  have hv := dir_unit hx
  have hB : 0 < BB a := BB_pos hx
  set p := (1 - r) / 2 with hp
  have er : r = 1 - 2 * p := by rw [hp]; ring
  have p0 : 1 / 20 ≤ p := by rw [hp]; linarith
  have p1 : p ≤ 1 / 4 := by rw [hp]; linarith
  have pp : 0 < p := by linarith
  have rr : 0 < 1 - 2 * p := by linarith
  set v := dir a with hvd
  set y := yy p a v with hy
  have hBv : B4 v = BB a := rfl
  have hδ : del p v ≤ k0 - y := by linarith [yy_le (a := a) (v := v) pp.le (by linarith : p ≤ 1)]
  set D := ∑ i, v i ^ 6 with hD
  have D0 : 0 ≤ D := sum_nonneg fun i _ => by positivity
  have DM : D ≤ M * BB a := by
    rw [← hBv, B4, mul_sum]; exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (hM i) (show 0 ≤ v i ^ 4 by positivity)]
  have N0 : 0 ≤ offN p a := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨y, LL p a v, add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity), ?_, ?_, fun g hg => ?_⟩
  · have h1 := del_nonneg p0 p1 hv
    have h2 := del_ge p0 p1 hv
    rw [hBv, ← hD] at h2
    rw [u0, ← hp, max_mul_of_nonneg _ _ hB.le, zero_mul]
    refine max_le (by linarith) (le_trans ?_ (h2.trans hδ))
    have h3 := mul_le_mul_of_nonneg_left DM (show 0 ≤ k0 * (21 / 10000 / p ^ 2) by have := k0_pos; positivity)
    have e : k0 / p * ((1 - 3 * p) / 24 - 0.0021 * M / p) * BB a = k0 * ((1 - 3 * p) / (24 * p) * BB a) - k0 * (21 / 10000 / p ^ 2) * (M * BB a) := by
      field_simp; ring
    rw [e, mul_sub, ← mul_assoc k0 (21 / 10000 / p ^ 2) D]; linarith
  · have eU : U0 r = k0 * (1 - T0 p / 2) := by rw [U0, ← hp, T0]; congr 2; rw [div_div, mul_comm (2 : ℝ)]
    have hδ0 : 0 ≤ k0 - y := (del_nonneg p0 p1 hv).trans hδ
    set Z := U0 r * BB a - (BB a + 2 * p / (1 - 2 * p)) * (k0 - y) with hZ
    have e1r : 1 - r = 2 * p := by rw [er]; ring
    have h1 : U0 r - (C + (1 - r) / r) * ((k0 - y) / BB a) ≤ Z / BB a := by
      have h2 : Z / BB a = U0 r - (BB a + (1 - r) / r) * ((k0 - y) / BB a) := by rw [hZ, e1r, ← er]; field_simp
      rw [h2]; have := mul_le_mul_of_nonneg_right hC (show 0 ≤ (k0 - y) / BB a by positivity); linarith
    have F0 := fst_ge hr (by linarith) hB D0 DM (by
      have h := sum_mul_sq_le_sq_mul_sq univ (fun i => v i ^ 2) fun i => v i ^ 4
      have k1 : ∑ i, v i ^ 2 * v i ^ 4 = D := sum_congr rfl fun i _ => by ring
      have k2 : ∑ i, (v i ^ 2) ^ 2 = BB a := sum_congr rfl fun i _ => by ring
      have k3 : ∑ i, (v i ^ 4) ^ 2 ≤ BB a ^ 2 := by
        rw [← hBv]; exact sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
      rw [k1, k2] at h; nlinarith [mul_le_mul_of_nonneg_left k3 hB.le])
    have L0 : 0 ≤ LL p a v := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rcases le_total Z 0 with h | h
    · rw [max_eq_left (h1.trans (div_nonpos_of_nonpos_of_nonneg h hB.le))]
      have : 0 ≤ (1 - r) * Fst r M := by
        have h4 : 0 ≤ (1 - r) * Fst r M * BB a := by
          refine le_trans ?_ F0
          have h5 := sum_mul_sq_le_sq_mul_sq univ (fun i => v i) fun i => v i ^ 3
          have k1 : ∑ i, v i * v i ^ 3 = BB a := sum_congr rfl fun i _ => by ring
          have k2 : ∑ i, (v i ^ 3) ^ 2 = D := sum_congr rfl fun i _ => by ring
          rw [k1, k2, hv, one_mul] at h5
          have h6 : D ≤ BB a := sum_le_sum fun i _ => by
            nlinarith [mul_le_mul_of_nonneg_right (dir_sq_le_one hx i) (show 0 ≤ v i ^ 4 by positivity)]
          exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
        exact nonneg_of_mul_nonneg_left h4 hB
      nlinarith [mul_nonneg this L0]
    · have h6 := price (a := a) p0 p1 hv (by rw [hBv, ← eU]; exact h)
      rw [hBv, ← eU, ← hy, ← hZ, ← hD] at h6
      have h7 : max 0 (U0 r - (C + (1 - r) / r) * ((k0 - y) / BB a)) ^ 2 ≤ (Z / BB a) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) h1) 2
      have h8 : r * Z ^ 2 ≤ (1 - r) * Fst r M * BB a * LL p a v := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right F0 L0)
        have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ r by linarith)
        refine this.trans (le_of_eq ?_)
        rw [← e1r, sub_sub_cancel]; field_simp
      calc _ ≤ r * BB a * (Z / BB a) ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = r * Z ^ 2 / BB a := by field_simp
        _ ≤ _ := by rw [div_le_iff₀ hB]; linarith
  · have h := nine pp (by linarith) hf.1 (by rw [← er]; exact hf.2) hg
    rw [Gam, ← hp, show 1 - r = 2 * p by rw [er]; ring]; exact h
end
end Every.Band
