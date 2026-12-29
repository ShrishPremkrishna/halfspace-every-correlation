import Band.Fifteen.Third
import Band.Fifteen.E3Sum

/-! # `Fifteen` from the mask and the level-one theorem -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r h C : ℝ}

/-- The tail of the mask by the stability budget and the level three. -/
theorem tail_le (r0 : 1 / 2 < r) (r1 : r < 1) (a : Fin n → ℝ) :
    tail (1 - r) (sgn a) ≤ (1 - r) ^ 3 / r ^ 4 * (r ^ 2 * tail r (sgn a) / r) + ((1 - r) - (1 - r) ^ 3 / r ^ 2) * lev (sgn a) 3 := by
  have rp : 0 < r := by linarith
  have t0 : 0 < 1 - r := by linarith
  rw [tail, tail, lev, mul_sum, sum_div, mul_sum, mul_sum]
  have e3 : ∑ A : Finset (Fin n) with A.card = 3, ((1 - r) - (1 - r) ^ 3 / r ^ 2) * coeff (sgn a) A ^ 2 =
      ∑ A : Finset (Fin n) with 3 ≤ A.card, if A.card = 3 then ((1 - r) - (1 - r) ^ 3 / r ^ 2) * coeff (sgn a) A ^ 2 else 0 := by
    rw [← sum_filter, filter_filter]
    exact sum_congr (by ext A; simp only [mem_filter, mem_univ, true_and]; omega) fun _ _ => rfl
  rw [e3, ← sum_add_distrib]
  refine sum_le_sum fun A hA => ?_
  have hA := (mem_filter.1 hA).2
  have c0 := sq_nonneg (coeff (sgn a) A)
  by_cases h3 : A.card = 3
  · rw [ite_eq_left h3, h3]; norm_num
    refine le_of_eq ?_
    field_simp; ring
  · rw [ite_eq_right h3, add_zero]
    by_cases h4 : A.card = 4
    · rw [coeff_odd (sgn_opp a) (by rw [h4]; decide)]; simp
    · obtain ⟨k, hk⟩ : ∃ k, A.card - 2 = 3 + k := ⟨A.card - 5, by omega⟩
      rw [hk, show (1 - r) ^ 3 / r ^ 4 * (r ^ 2 * (r ^ (3 + k) * coeff (sgn a) A ^ 2) / r) = (1 - r) ^ 3 * r ^ k * coeff (sgn a) A ^ 2 by field_simp; ring, pow_add]
      gcongr; linarith

/-- The two squares: `S_r` against `ψ(U)` on all levels, the level three against `H_3`. -/
theorem squares (rp : 0 < r) {b l E : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hbl : b < l * r ^ 2) {v : Fin n → ℝ} (f : Cube n → ℝ)
    (hE : ∑ A : Finset (Fin n) with A.card = 3, dif r v A ^ 2 ≤ E) :
    b * lev f 3 - l / r * stab r f ≤ 2 * b * (∑ A : Finset (Fin n) with A.card = 3, coeff f A * Hc v A) - b * (∑ A : Finset (Fin n) with A.card = 3, Hc v A ^ 2) -
      2 * l / r * (Ex fun x => f x * psi (ell r) (lin v x)) + l / r * DD r v + b * E / (1 - b / (l * r ^ 2)) := by
  set p : Cube n → ℝ := fun x => psi (ell r) (lin v x)
  have lr : 0 < l * r ^ 2 := by positivity
  have d0 : 0 < l * r ^ 2 - b := by linarith
  set F := univ.filter fun A : Finset (Fin n) => A.card = 3
  -- all levels
  have h1 : l * r ^ 2 * ∑ A ∈ F, (coeff f A - (1 / r) ^ 3 * coeff p A) ^ 2 ≤ l / r * (stab r f - 2 * (Ex fun x => f x * p x) + DD r v) := by
    have e1 : stab r f - 2 * (Ex fun x => f x * p x) + DD r v = ∑ A, r ^ A.card * (coeff f A - (1 / r) ^ A.card * coeff p A) ^ 2 := by
      rw [parseval, stab, DD, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun A _ => ?_
      have : r ^ A.card * (1 / r) ^ A.card = 1 := by rw [← mul_pow, mul_one_div_cancel rp.ne', one_pow]
      linear_combination (2 * coeff f A * coeff p A - (1 / r) ^ A.card * coeff p A ^ 2) * this
    have e2 : ∑ A ∈ F, r ^ A.card * (coeff f A - (1 / r) ^ A.card * coeff p A) ^ 2 = r ^ 3 * ∑ A ∈ F, (coeff f A - (1 / r) ^ 3 * coeff p A) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun A hA => by rw [(mem_filter.1 hA).2]
    rw [e1]
    have := sum_le_sum_of_subset_of_nonneg (filter_subset (fun A : Finset (Fin n) => A.card = 3) univ) (f := fun A => r ^ A.card * (coeff f A - (1 / r) ^ A.card * coeff p A) ^ 2)
      fun A _ _ => by positivity
    have h2 := mul_le_mul_of_nonneg_left (e2.symm.le.trans this) (show 0 ≤ l / r by positivity)
    refine le_trans (le_of_eq ?_) h2
    field_simp
  -- level three
  have h3 : b * ∑ A ∈ F, (coeff f A - Hc v A) ^ 2 ≤ l * r ^ 2 * (∑ A ∈ F, (coeff f A - (1 / r) ^ 3 * coeff p A) ^ 2) + b * E / (1 - b / (l * r ^ 2)) := by
    have e4 : b * E / (1 - b / (l * r ^ 2)) = b * (l * r ^ 2) / (l * r ^ 2 - b) * E := by field_simp
    rw [e4]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity)))
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have e5 : coeff f A - Hc v A = (coeff f A - (1 / r) ^ 3 * coeff p A) + dif r v A := by simp only [dif, p]; ring
    rw [e5]
    generalize coeff f A - (1 / r) ^ 3 * coeff p A = X
    generalize dif r v A = Y
    generalize l * r ^ 2 = q at *
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ d0]
    nlinarith [sq_nonneg ((q - b) * X - b * Y)]
  have h4 : lev f 3 = 2 * (∑ A ∈ F, coeff f A * Hc v A) - (∑ A ∈ F, Hc v A ^ 2) + ∑ A ∈ F, (coeff f A - Hc v A) ^ 2 := by
    rw [lev, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun A _ => by ring
  rw [h4]
  have e6 : l / r * (stab r f - 2 * (Ex fun x => f x * p x) + DD r v) = l / r * stab r f - 2 * l / r * (Ex fun x => f x * p x) + l / r * DD r v := by ring
  rw [e6] at h1
  linarith

/-- The mask with its price, divided by `2r-1`. -/
theorem mask_step (hM : Mask) (hL : LevelOne) (r0 : 3 / 5 ≤ r) (r1 : r ≤ 9 / 10) (hf : Failure r a) (hB : BB a ≤ C) (hh : 0 < h) (hm : ∀ i, dir a i ^ 2 ≤ h ^ 2)
    {P : ℝ} (hP : Price r C (h ^ 2) 0.05 P) :
    Gam r / (2 * r - 1) ≤ k0 * stA r * nx a + (1 - (2 * r - 1) * stA r) / 2 * (EE r + 2 / π) / (2 * r - 1) + stB r * lev (sgn a) 3 +
      (1 - r) * (2 / 3 - 2 / π) / (4 * gg r 0.05 * (2 * r - 1)) - P * BB a := by
  have hx := hL n a hf.1
  have kp : 0 < k0 := k0_pos
  have xp : 0 < nx a := kp.trans_le hx
  have Bp := BB_pos xp
  have rp : 0 < r := by linarith
  have t0 : 0 < 1 - r := by linarith
  have D0 : 0 < 2 * r - 1 := by linarith
  have g0 : 0 < gg r 0.05 := by unfold gg; linarith
  obtain ⟨y, L, L0, u1, u2, u3⟩ := hM n a r C (h ^ 2) (by linarith) r1 hf hB hm
  have u3 := u3 _ g0
  have hp := hP ((k0 - y) / BB a) (by rw [le_div_iff₀ Bp]; exact u1)
  set d := k0 - y with hd
  have d0 : 0 ≤ d := (mul_nonneg (le_max_left _ _) Bp.le).trans u1
  set Z := max 0 (U0 r - (C + (1 - r) / r) * (d / BB a)) ^ 2
  have us0 : 0 ≤ ust r (h ^ 2) := le_min (by positivity) (by positivity)
  have us1 : ust r (h ^ 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by rw [div_lt_one (by positivity)]; linarith)
  have F0 : 0 < Fst r (h ^ 2) := by
    rw [show Fst r (h ^ 2) = (1 - ust r (h ^ 2)) * (1 + r / (1 - r) * ust r (h ^ 2)) by rw [Fst]; ring]
    have := sub_pos.2 us1; positivity
  set g := gg r 0.05 with hg
  set F := Fst r (h ^ 2)
  -- the loss
  have loss : (2 * r - 1) * (P * BB a) ≤ (2 * r - 1) * ((1 / 4 + 0.05 / 2) * k0 / g * d) + (1 - r) / (4 * g) * L := by
    have a1 := mul_le_mul_of_nonneg_right hp (mul_pos D0 Bp).le
    have a2 : r / (4 * g * (2 * r - 1) * F) * Z * ((2 * r - 1) * BB a) ≤ (1 - r) / (4 * g) * L := by
      rw [show r / (4 * g * (2 * r - 1) * F) * Z * ((2 * r - 1) * BB a) = r * BB a * Z / (4 * g * F) by
        generalize 2 * r - 1 = q at D0 ⊢; field_simp, div_le_iff₀ (by positivity)]
      refine u2.trans_eq ?_
      field_simp
    have a3 : (1 / 4 + 0.05 / 2) * k0 / g * (d / BB a) * ((2 * r - 1) * BB a) = (2 * r - 1) * ((1 / 4 + 0.05 / 2) * k0 / g * d) := by field_simp
    rw [add_mul, a3] at a1
    linarith
  -- the tail
  have tl := mul_le_mul_of_nonneg_left (tail_le (r := r) (by linarith) (by linarith) a) g0.le
  have ss := stab_split r a
  have bud : r ^ 2 * tail r (sgn a) / r ≤ EE r - nx a ^ 2 := by
    rw [EE, div_le_iff₀ rp, sub_mul, div_mul_cancel₀ _ rp.ne']; linarith [hf.2]
  set α := g * ((1 - r) ^ 3 / r ^ 4) with hα
  have α0 : 0 ≤ α := by positivity
  have eα : 1 - 2 * α = (2 * r - 1) * stA r := by rw [hα, hg, gg, stA]; field_simp; ring
  have eb : g * ((1 - r) - (1 - r) ^ 3 / r ^ 2) = (2 * r - 1) * stB r := by rw [stB, ← hg]; field_simp; ring
  have W0 : 0 ≤ lev (sgn a) 3 := sum_nonneg fun _ _ => sq_nonneg _
  have tl2 : g * tail (1 - r) (sgn a) ≤ α * (EE r - nx a ^ 2) + (2 * r - 1) * stB r * lev (sgn a) 3 := by
    refine tl.trans ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, eb]
    exact add_le_add (mul_le_mul_of_nonneg_left bud α0) le_rfl
  have hk := k0_sq
  have ey : y = k0 - d := by rw [hd]; ring
  have a4 : (1 - r) / (4 * g) * (2 / 3 - y ^ 2 - L) ≤ (1 - r) / (4 * g) * (2 / 3 - 2 / π) + (1 - r) / (2 * g) * (k0 * d) - (1 - r) / (4 * g) * L := by
    have c0 : 0 ≤ (1 - r) / (4 * g) := by positivity
    have : (1 - r) / (2 * g) = 2 * ((1 - r) / (4 * g)) := by field_simp; norm_num
    rw [this, ey]
    linear_combination mul_nonneg c0 (sq_nonneg d) - (1 - r) / (4 * g) * hk
  have a5 : nx a * y ≤ k0 * nx a - k0 * d := by rw [ey]; linear_combination mul_nonneg (sub_nonneg.2 hx) d0
  have a6 : (1 - r) / (2 * g) * (k0 * d) - k0 * d = -((2 * r - 1) * ((1 / 4 + 0.05 / 2) * k0 / g * d)) := by
    have : 2 * g = 1 - r + (2 * r - 1) * (1 / 2 + 0.05) := by rw [hg, gg]; ring
    have h2 : (1 - r) / (2 * g) = 1 - (2 * r - 1) * (1 / 2 + 0.05) / (2 * g) := by rw [eq_sub_iff_add_eq, ← add_div, ← this, div_self (by positivity)]
    rw [h2]; field_simp; ring
  have a7 : -(α * nx a ^ 2) ≤ α * (2 / π) - 2 * α * k0 * nx a := by
    rw [← hk]; linear_combination mul_nonneg α0 (sq_nonneg (nx a - k0))
  have fin : Gam r ≤ (2 * r - 1) * stA r * (k0 * nx a) + α * (EE r + 2 / π) + (2 * r - 1) * stB r * lev (sgn a) 3 + (1 - r) / (4 * g) * (2 / 3 - 2 / π) - (2 * r - 1) * (P * BB a) := by
    rw [← eα]; linear_combination u3 + tl2 + a4 + a5 + a6 + a7 + loss
  rw [div_le_iff₀ D0]
  refine fin.trans_eq ?_
  rw [show (1 - (2 * r - 1) * stA r) / 2 = α by rw [← eα]; ring]
  have e : ∀ q A B D E F : ℝ, q ≠ 0 → (A + B / q + D + E / q - F) * q = A * q + B + D * q + E - F * q := fun q A B D E F hq => by field_simp
  rw [show (1 - r) * (2 / 3 - 2 / π) / (4 * g * (2 * r - 1)) = (1 - r) / (4 * g) * (2 / 3 - 2 / π) / (2 * r - 1) by rw [← div_div]; ring]
  rw [e _ _ _ _ _ _ D0.ne']; ring

/-- **The step with the inverse bound.** -/
theorem fifteen (hM : Mask) (hL : LevelOne) : Fifteen := by
  intro n a r C h P W r0 r1 hf hB h0 h4 h1 hP hJ cut a0 bl five
  have hx := hL n a hf.1
  have kp : 0 < k0 := k0_pos
  have xp : 0 < nx a := kp.trans_le hx
  have hv := dir_unit xp
  have Bp := BB_pos xp
  have rp : 0 < r := by linarith
  have r1' : r < 1 := by linarith
  have t0 : 0 < 1 - r := by linarith
  have D0 : 0 < 2 * r - 1 := by linarith
  have g0 : 0 < gg r 0.05 := by unfold gg; linarith
  have b0 : 0 < stB r := by unfold stB; positivity
  have s0 : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith only [r0, r1])
  have l0 : 0 < stL r := by unfold stL; positivity
  have gp := sig_pos rp r1'
  have hB4 : B4 (dir a) ≤ h ^ 4 := by rw [h4]; exact hB
  have hd : ∀ i, |dir a i| ≤ h := fun i => by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) h0.le ?_
    rw [Even.pow_abs (by decide)]; exact (pow_le_BB a i).trans hB4
  have m1 := mask_step hM hL r0 r1 hf hB h0 (fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) hP
  have m2 := squares rp b0.le l0 bl (v := dir a) (sgn a) (e3_bound r0 r1 hv h0 h1 hB4 cut)
  have p1 := H3_pair (sgn a) hv
  have p2 := H3_sq hv
  have p3 := third hv fun i => (hd i).trans h1.le
  have p4 := tail_five (dir a) hv
  have p5 := hJ n (dir a) hv hB
  have hW : 0 ≤ stL r / r := by positivity
  have p5 := mul_le_mul_of_nonneg_left p5 hW
  have ls : 2 * stL r / r * (k0 * sig r) = k0 * (stA r + stB r) := by unfold stL sig; field_simp
  have hs : 125 * (stB r * k0 / 3) ≤ 2 * stL r / r * (5 * (k0 * sig r) - 1) := by
    have : 2 * stL r / r * (5 * (k0 * sig r) - 1) = 5 * (2 * stL r / r * (k0 * sig r)) - 2 * stL r / r := by ring
    rw [this, ls]; linarith
  have d0 : 0 ≤ stB r * k0 / 3 := by positivity
  -- the pairing with the sign
  have pair := Ex_mono fun x => scalar rp r1' (c := 2 * stL r / r) (d := stB r * k0 / 3) (f := sgn a x) (by positivity) d0 hs (abs_sgn a x) (lin (dir a) x)
  have eL : ∀ x, sgn a x * (2 * stL r / r * (k0 * sig r * lin (dir a) x - psi (ell r) (lin (dir a) x)) - stB r * k0 / 3 * lin (dir a) x ^ 3) =
      k0 * stA r * (sgn a x * lin (dir a) x) - 2 * stL r / r * (sgn a x * psi (ell r) (lin (dir a) x)) +
        stB r * k0 / 3 * (sgn a x * (3 * lin (dir a) x - lin (dir a) x ^ 3)) := fun x => by linear_combination sgn a x * lin (dir a) x * ls
  rw [Ex_congr eL, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_mul_left, mean_dir xp, Ex_add, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_mul_left] at pair
  -- the linear coefficients
  have lin1 : ∑ i, dir a i ^ 3 * coeff (sgn a) {i} = nx a * BB a := by
    rw [BB, B4, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show coeff (sgn a) {i} = nx a * dir a i by rw [dir]; field_simp]; ring
  rw [lin1] at p1
  have p4 := mul_le_mul_of_nonneg_left p4 (show 0 ≤ 2 * (stB r * k0 / 3) by positivity)
  have p3 := mul_le_mul_of_nonneg_left p3 d0
  have hk := k0_sq
  have xB : stB r * k0 / 3 * (2 * (k0 * BB a)) ≤ stB r * k0 / 3 * (2 * (nx a * BB a)) := by gcongr
  have bud := mul_le_mul_of_nonneg_left hf.2 hW
  have hN : stL r / r * (2 * (2 / π * sig r)) = 2 / π * (stA r + stB r) := by rw [← hk]; linear_combination k0 * ls
  -- the constants
  have cst : (1 - (2 * r - 1) * stA r) / 2 * (EE r + 2 / π) / (2 * r - 1) + (1 - r) * (2 / 3 - 2 / π) / (4 * gg r 0.05 * (2 * r - 1)) - Gam r / (2 * r - 1) =
      SS r - 0.55 * (2 / 3 - 2 / π) / (4 * gg r 0.05) - stA r / 2 * (EE r + 2 / π) := by
    have e : 1 - r = 2 * gg r 0.05 - 0.55 * (2 * r - 1) := by unfold gg; ring
    rw [e, SS]
    generalize gg r 0.05 = g at g0 ⊢
    generalize 2 * r - 1 = q at D0 ⊢
    field_simp; ring
  have fee : stB r * (e3 r h ^ 2 * B4 (dir a)) / (1 - stB r / (stL r * r ^ 2)) = stB r * e3 r h ^ 2 / (1 - stB r / (stL r * r ^ 2)) * BB a := by rw [BB]; ring
  rw [fee] at m2
  change _ ≤ stL r / r * (W * BB a) at p5
  rw [chiN] at p5
  change _ = 2 / π * (1 - 3 * BB a + 2 * ∑ i, dir a i ^ 6) / 6 at p2
  change stB r * k0 / 3 * (2 * k0 - _) ≤ stB r * k0 / 3 * (k0 * (BB a / 2 + _)) at p3
  rw [p2] at m2
  linear_combination m1 + m2 + bud + pair + p4 + p3 + p5 + xB + stB r / 3 * p1 + hN + cst - stB r / 3 * (2 + 3 * BB a / 2 - ∑ i, dir a i ^ 6) * hk

end
end Every.Band
