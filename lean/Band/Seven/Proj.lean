import Band.Seven.Walsh7
import Band.Seven.Norms
import Band.Seven.Abs7
import Band.Seven.Abs5

/-! # The projection of the degree-seven test: the levels 3, 5, 7 of a sign from below by the test polynomial `P(U)` -/
namespace Every.Band
open Real Finset Noise Every.Erasure Every.Band.Sets
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {v : Fin n → ℝ}

theorem vS_sq (v : Fin n → ℝ) (S : Finset (Fin n)) : vS v S ^ 2 = ∏ i ∈ S, v i ^ 2 := by rw [vS, prod_pow]
theorem es_all (x : Fin n → ℝ) (k : ℕ) (w : Finset (Fin n) → ℝ) : (∑ A : Finset (Fin n), if A.card = k then w A * ∏ i ∈ A, x i else 0) = Sets.es x k univ w := by
  rw [Sets.es, powersetCard_eq_filter, powerset_univ, sum_filter]

theorem PU_odd (b e c u : ℝ) : PU b e c (-u) = -PU b e c u := by unfold PU; ring

theorem young_sq {f p k w : ℝ} (hw : 0 < w) : 2 * k * (f * p) ≤ w * f ^ 2 + k ^ 2 * (p ^ 2 / w) := by
  have : w * f ^ 2 + k ^ 2 * (p ^ 2 / w) - 2 * k * (f * p) = (w * f - k * p) ^ 2 / w := by field_simp; ring
  have := div_nonneg (sq_nonneg (w * f - k * p)) hw.le
  linarith

theorem lev_eq' (f : Cube n → ℝ) (j : ℕ) : lev f j = ∑ A : Finset (Fin n), if A.card = j then coeff f A ^ 2 else 0 := by rw [lev, sum_filter]

/-- The projection. -/
theorem projE (hx : 0 < nx a) {b e c : ℝ} (hb : 0 < b) (he : 0 < e) (hc : 0 < c) :
    2 * k0 * (Ex fun x => sgn a x * PU b e c (lin (dir a) x)) ≤ 2 * k0 * (nx a * Ex fun x => lin (dir a) x * PU b e c (lin (dir a) x))
      + (b * lev (sgn a) 3 + e * lev (sgn a) 5 + c * lev (sgn a) 7)
      + k0 ^ 2 * (Sets.es (fun i => dir a i ^ 2) 3 univ (fun A => (b + e * aa (fun i => dir a i ^ 2) A + c * ww (fun i => dir a i ^ 2) (BB a) A) ^ 2) / b
        + Sets.es (fun i => dir a i ^ 2) 5 univ (fun A => (3 * e + 5 * c * aa (fun i => dir a i ^ 2) A) ^ 2) / e + 225 * c * e1 (fun i => dir a i ^ 2) 7 univ) := by
  have hv := dir_unit hx
  set v := dir a with hvd
  set P := fun x : Cube n => PU b e c (lin v x) with hP
  have pars : (Ex fun x => sgn a x * P x) = ∑ S, coeff (sgn a) S * coeff P S := parseval _ _
  have one : (Ex fun x => lin v x * P x) = ∑ i, v i * coeff P {i} := by
    rw [← OP.Ex_lin P v]; exact Ex_congr fun x => mul_comm _ _
  have one' : nx a * (Ex fun x => lin v x * P x) = ∑ S : Finset (Fin n), if S.card = 1 then coeff (sgn a) S * coeff P S else 0 := by
    have h : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
      ext A; simp [card_eq_one, eq_comm]
    rw [one, mul_sum, ← sum_filter, h, sum_image (by intro i _ j _ h; simpa using h)]
    refine sum_congr rfl fun i _ => ?_
    rw [hvd, dir]; field_simp
  have aeq : ∀ S : Finset (Fin n), aa (fun i => v i ^ 2) S = aS v S := fun S => rfl
  have deq : ∀ S : Finset (Fin n), dd (fun i => v i ^ 2) S = dS v S := fun S => sum_congr rfl fun i _ => by ring
  have hBB : BB a = ∑ i, v i ^ 4 := rfl
  have term : ∀ S : Finset (Fin n), 2 * k0 * (coeff (sgn a) S * coeff P S) ≤ 2 * k0 * (if S.card = 1 then coeff (sgn a) S * coeff P S else 0)
      + (b * (if S.card = 3 then coeff (sgn a) S ^ 2 else 0) + e * (if S.card = 5 then coeff (sgn a) S ^ 2 else 0) + c * (if S.card = 7 then coeff (sgn a) S ^ 2 else 0))
      + k0 ^ 2 * ((if S.card = 3 then (b + e * aa (fun i => v i ^ 2) S + c * ww (fun i => v i ^ 2) (BB a) S) ^ 2 * ∏ i ∈ S, v i ^ 2 else 0) / b
        + (if S.card = 5 then (3 * e + 5 * c * aa (fun i => v i ^ 2) S) ^ 2 * ∏ i ∈ S, v i ^ 2 else 0) / e + 225 * c * (if S.card = 7 then 1 * ∏ i ∈ S, v i ^ 2 else 0)) := fun S => by
    by_cases h1 : S.card = 1
    · simp [h1]
    by_cases h3 : S.card = 3
    · have h := young_sq (f := coeff (sgn a) S) (p := coeff P S) (k := k0) hb
      have e2 : coeff P S ^ 2 = (b + e * aa (fun i => v i ^ 2) S + c * ww (fun i => v i ^ 2) (BB a) S) ^ 2 * ∏ i ∈ S, v i ^ 2 := by
        rw [hP, PU3 hv b e c h3, ← vS_sq, ww, aeq, deq, hBB]; ring
      rw [e2] at h
      simpa [h3] using h
    by_cases h5 : S.card = 5
    · have h := young_sq (f := coeff (sgn a) S) (p := coeff P S) (k := k0) he
      have e2 : coeff P S ^ 2 = (3 * e + 5 * c * aa (fun i => v i ^ 2) S) ^ 2 * ∏ i ∈ S, v i ^ 2 := by
        rw [hP, PU5 hv b e c h5, ← vS_sq, aeq]; ring
      rw [e2] at h
      simpa [h5] using h
    by_cases h7 : S.card = 7
    · have h := young_sq (f := coeff (sgn a) S) (p := coeff P S) (k := k0) hc
      have e2 : coeff P S ^ 2 / c = 225 * c * ∏ i ∈ S, v i ^ 2 := by
        rw [hP, PU7 hv b e c h7, ← vS_sq]; field_simp; norm_num
      rw [e2] at h
      simpa [h7] using h
    · have h0 : coeff (sgn a) S * coeff P S = 0 := by
        rcases Nat.even_or_odd S.card with h | h
        · rw [coeff_odd (sgn_opp a) h, zero_mul]
        · rw [hP, PU9 hv b e c (S := S) (by obtain ⟨k, hk⟩ := h; omega), mul_zero]
      simp [h0, h1, h3, h5, h7]
  have tot := sum_le_sum fun S (_ : S ∈ (univ : Finset (Finset (Fin n)))) => term S
  rw [← mul_sum, ← pars] at tot
  refine tot.trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← one', sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
    ← sum_div, ← sum_div, ← mul_sum, es_all, es_all, es_all, lev_eq', lev_eq', lev_eq']
  rfl

end
end Every.Band
