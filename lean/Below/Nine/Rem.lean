import Below.One.Interfaces
import Below.Copy.SecantSign
import Band.Fifteen.Cubic
import Band.Seven.Abs

/-! # The third level of a failure, and its distance to the Gaussian one -/
namespace Every.Nine
open Real Finset Noise Every.Erasure Every.Band Every.One Every.Band.Copy
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

theorem ss_sq (a : Fin n → ℝ) : ss a ^ 2 = BB a := sq_sqrt (B4_nonneg _)
theorem ss_nonneg (a : Fin n → ℝ) : 0 ≤ ss a := sqrt_nonneg _
theorem dir_sq_le (a : Fin n → ℝ) (i : Fin n) : dir a i ^ 2 ≤ ss a := by
  refine le_sqrt_of_sq_le ?_
  rw [← pow_mul]; exact pow_le_BB a i

theorem K_gt : 0.63661 < 2 / π := by rw [lt_div_iff₀ pi_pos]; nlinarith [pi_lt_d6]
theorem K_lt : 2 / π < 0.63662 := by rw [div_lt_iff₀ pi_pos]; nlinarith [pi_gt_d6]

/-- The Gaussian series at `r` against the one at one half. -/
theorem G_quad (h0 : 0 < r) (h1 : r < 1 / 2) : G r / r ≤ 2 / π + 4 * r ^ 2 * (2 / 3 - 2 / π) := by
  have hg := aj_sum' h0 (by linarith)
  have h2 : G (1 / 2) / (1 / 2) = 2 / 3 := by
    have h : arcsin (1 / 2) = π / 6 := by
      rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [Erasure.G, h]; field_simp; norm_num
  have hh := aj_sum' (z := 1 / 2) (by norm_num) (by norm_num)
  rw [h2] at hh
  have hs := (hh.mul_left (4 * r ^ 2)).add (hasSum_ite_eq 0 ((1 - 4 * r ^ 2) * (2 / π)))
  refine (hasSum_le (fun i => ?_) hg hs).trans (le_of_eq (by ring))
  rcases i with _ | k
  · simp only [ite_true]; norm_num [aj_one]; linarith
  · simp only [Nat.succ_ne_zero, ite_false, add_zero]
    have h3 : (r ^ 2) ^ k ≤ ((1 / 2 : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ h0.le h1.le 2) k
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (aj_nonneg (2 * (k + 1) + 1)) (sq_nonneg r))
    rw [pow_succ, pow_succ ((1 / 2 : ℝ) ^ 2)]; linarith

/-- `W_3 ≤ 4 (J - K)`. -/
theorem lev3_le (F : Fails r a) : Band.lev (sgn a) 3 ≤ 4 * (2 / 3 - 2 / π) := by
  have h := stab_levels (sgn_opp a) F.pos.ne'
  have h1 := h.summable.sum_le_tsum (range 2) fun i _ => mul_nonneg (lev_nn _ _) (by positivity)
  rw [h.tsum_eq, sum_range_succ, sum_range_one] at h1
  have e1 : Band.lev (sgn a) 1 = nx a ^ 2 := by
    have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
      ext A; simp [card_eq_one, eq_comm]
    rw [Band.lev, e, sum_image (by intro i _ j _ h; simpa using h), nx_sq]
  have h2 : stab r (sgn a) / r ≤ G r / r := div_le_div_of_nonneg_right F.fail F.pos.le
  have h3 := G_quad F.pos F.lt
  have h4 : 2 / π ≤ nx a ^ 2 := by rw [← Every.k0_sq]; exact pow_le_pow_left₀ k0_pos.le F.one 2
  norm_num at h1; rw [e1] at h1
  have r2 : 0 < r ^ 2 := by have := F.pos; positivity
  refine le_of_mul_le_mul_left ?_ r2
  linarith

theorem Jm_le : Jm 0.28 ≤ 0.045 := by
  have p1 := pi_gt_d6; have p2 := pi_lt_d6
  have e1 : (2 / π) ^ 5 ≤ (0.63662 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) K_lt.le 5
  have s1 : (0.529 : ℝ) ≤ √0.28 := le_sqrt_of_sq_le (by norm_num)
  have e2 : exp (-(π ^ 2 / (8 * 0.28))) ≤ 0.02 := by
    have h : (4 : ℝ) ≤ π ^ 2 / (8 * 0.28) := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    refine (exp_le_exp.2 (neg_le_neg h)).trans ?_
    have h5 := exp_one_gt_d9
    have h6 : exp 4 = exp 1 ^ 4 := by rw [← exp_natCast_mul]; norm_num
    have h7 : (2.718 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), h6]; refine le_trans ?_ h7; norm_num
  have k := k0_lt
  have h1 : (2 / π) ^ 5 * exp (-(π ^ 2 / (8 * 0.28))) / √0.28 ≤ (0.63662 : ℝ) ^ 5 * 0.02 / 0.529 :=
    div_le_div₀ (by norm_num) (mul_le_mul e1 e2 (exp_pos _).le (by norm_num)) (by norm_num) s1
  have h2 := mul_le_mul k.le h1 (by positivity) (by norm_num)
  have h3 : 28.4 * 0.28 / π ^ 2 ≤ 28.4 * 0.28 / 9.8696 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  rw [Jm]; norm_num at h2 h3 ⊢; linarith

theorem six_le_ss (a : Fin n → ℝ) : ∑ i, dir a i ^ 6 ≤ ss a * BB a := by
  rw [BB, B4, mul_sum]; refine sum_le_sum fun i _ => ?_
  calc dir a i ^ 6 = dir a i ^ 2 * dir a i ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (dir_sq_le a i) (by positivity)

/-- The third absolute moment for `s ≤ .28`. -/
theorem third_28 (hx : 0 < nx a) (hs : ss a ≤ 0.28) :
    (Ex fun x => |lin (dir a) x| ^ 3) ≤ k0 * (2 - BB a / 2 + 0.137 * ∑ i, dir a i ^ 6 + 0.1214 * BB a ^ 2) := by
  have hu := dir_unit hx
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h] at hu; simp at hu
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |dir a i|) ne
  have hp : 0 < |dir a i| := by
    rcases (abs_nonneg (dir a i)).eq_or_lt with h | h
    · have : ∀ j, dir a j = 0 := fun j => abs_nonpos_iff.1 ((hi j (mem_univ j)).trans h.symm.le)
      rw [sum_eq_zero fun j _ => by rw [this j]; norm_num] at hu; norm_num at hu
    · exact h
  have h := abs3 hu hp (fun j => hi j (mem_univ j)) ⟨i, rfl⟩ (M := 0.28) (by rw [sq_abs]; exact (dir_sq_le a i).trans hs) (by norm_num)
  have k := k0_gt
  rw [div_le_iff₀ (by linarith)] at h
  refine h.trans ?_
  rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have D0 : 0 ≤ ∑ i, dir a i ^ 6 := sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_right Jm_le D0
  have b0 : 0 ≤ (∑ i, dir a i ^ 4) ^ 2 := sq_nonneg _
  rw [BB, B4]; norm_num at a1 ⊢; linarith

/-- The third level of a failure. -/
theorem rem3 (F : Fails r a) (hs : ss a ≤ 0.28) : ∑ A : Finset (Fin n) with A.card = 3, (coeff (sgn a) A - Hc (dir a) A) ^ 2 ≤ 0.02 := by
  have x0 : 0 < nx a := k0_pos.trans_le F.one
  have hv := dir_unit x0
  have w3 := lev3_le F
  have t := third_28 x0 hs
  have h2 := H3_sq hv
  have h1 := H3_pair (sgn a) hv
  have e1 : (Ex fun x => sgn a x * (3 * lin (dir a) x - lin (dir a) x ^ 3)) = 3 * nx a - Ex fun x => sgn a x * lin (dir a) x ^ 3 := by
    rw [← mean_dir x0, ← Ex_mul_left, ← Ex_sub]; exact Ex_congr fun x => by ring
  have e2 : ∑ i, dir a i ^ 3 * coeff (sgn a) {i} = nx a * BB a := by
    rw [BB, B4, mul_sum]; refine sum_congr rfl fun i _ => ?_
    have : coeff (sgn a) {i} = nx a * dir a i := by rw [dir]; field_simp
    rw [this]; ring
  have e3 : (Ex fun x => sgn a x * lin (dir a) x ^ 3) ≤ Ex fun x => |lin (dir a) x| ^ 3 := Ex_mono fun x => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]; exact mul_le_of_le_one_left (by positivity) (abs_sgn a x)
  rw [e1, e2] at h1
  have split : ∑ A : Finset (Fin n) with A.card = 3, (coeff (sgn a) A - Hc (dir a) A) ^ 2 =
      Band.lev (sgn a) 3 - 2 * (∑ A : Finset (Fin n) with A.card = 3, coeff (sgn a) A * Hc (dir a) A) + ∑ A : Finset (Fin n) with A.card = 3, Hc (dir a) A ^ 2 := by
    rw [Band.lev, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun A _ => by ring
  rw [split, h2]
  have B0 : 0 ≤ BB a := B4_nonneg _
  have hB : BB a ≤ 0.0784 := by rw [← ss_sq]; have := pow_le_pow_left₀ (ss_nonneg a) hs 2; norm_num at this ⊢; linarith
  have hD : ∑ i, dir a i ^ 6 ≤ 0.021952 := (six_le_ss a).trans (by have := mul_le_mul hs hB B0 (by norm_num); norm_num at this ⊢; linarith)
  have hB2 : BB a ^ 2 ≤ 0.0062 := by have := pow_le_pow_left₀ B0 hB 2; norm_num at this ⊢; linarith
  have K1 := K_gt; have K2 := K_lt
  have kk : k0 * k0 = 2 / π := by rw [← sq, Every.k0_sq]
  have m1 : k0 * ((3 - 2 * BB a) * k0) ≤ k0 * ((3 - 2 * BB a) * nx a) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F.one (by linarith)) k0_pos.le
  have m2 := mul_le_mul_of_nonneg_left (e3.trans t) k0_pos.le
  rw [show B4 (dir a) = BB a from rfl]
  have h3 : 2 / π * (1 - 3 / 2 * BB a - 0.137 * (∑ i, dir a i ^ 6) - 0.1214 * BB a ^ 2) ≤ 6 * ∑ A : Finset (Fin n) with A.card = 3, coeff (sgn a) A * Hc (dir a) A := by
    rw [h1, ← kk]; linarith
  generalize ∑ i, dir a i ^ 6 = D at *
  generalize 2 / π = K at *
  have m3 := mul_le_mul_of_nonneg_right K2.le (show 0 ≤ 1.137 * 0.021952 + 0.1214 * 0.0062 by norm_num)
  have m4 := mul_le_mul_of_nonneg_left (show 1.137 * D + 0.1214 * BB a ^ 2 ≤ 1.137 * 0.021952 + 0.1214 * 0.0062 by linarith) (show 0 ≤ K by linarith)
  norm_num at m3 m4 h3 ⊢; linarith

end
end Every.Nine
