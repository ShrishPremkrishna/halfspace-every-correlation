import Below.Nine.Rem
import Below.Nine.Best
import Below.Nine.Tent

/-! # The cubic projection, and the upper bound at `q = .9` -/
namespace Every.Nine
open Real Finset Noise Every.Erasure Every.Band Every.One
open Every.Erasure.OP hiding hh
noncomputable section
variable {n : ℕ} {a v : Fin n → ℝ} {p r : ℝ}

/-- The mean of the absolute value of the visible part. -/
def SparseLow : Prop := ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i, v i ^ 2 = 1 → y0 √(B4 v) ≤ EQ (1 / 20) fun I x => |zq (1 / 20) v I x|

theorem sign_mul_self' (t : ℝ) : Real.sign t * t = |t| := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h]; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- The projection on the Gaussian third level. -/
theorem cubic_low (hp : 0 < p) (hp1 : p ≤ 1 / 20) (hv : ∑ i, v i ^ 2 = 1) :
    k0 * (3 * (EQ p fun I x => |zq p v I x|) - (EQ p fun I x => |zq p v I x| ^ 3) - (1 + p) * (∑ i, v i ^ 3 * Band.Q1 p v i) / p) ≤
      6 * ∑ A : Finset (Fin n) with A.card = 3, Hc v A * Qv p v A := by
  have hd := sqrt_pos.2 hp
  have d2 : √p ^ 2 = p := sq_sqrt hp.le
  have pt : ∀ (I : Finset (Fin n)) (x : Cube n), 6 * ∑ A : Finset (Fin n) with A.card = 3, Hc v A * (vis v I x * YS p A I x) =
      k0 * (3 * ∑ i, v i ^ 2 * (|zq p v I x| * Yv p I x i ^ 2) - |zq p v I x| ^ 3 - 2 / p * ∑ i, v i ^ 3 * (vis v I x * Yv p I x i)) := fun I x => by
    have h := (newton (fun i => v i * Yv p I x i) univ).2.2
    rw [← es_univ, ← zq_eq] at h
    have e : ∑ A : Finset (Fin n) with A.card = 3, Hc v A * (vis v I x * YS p A I x) = -k0 * vis v I x * ∑ A : Finset (Fin n) with A.card = 3, 1 * ∏ i ∈ A, v i * Yv p I x i := by
      rw [mul_sum]; refine sum_congr rfl fun A hA => ?_
      rw [Hc, (mem_filter.1 hA).2, prod_mul_distrib, YS]
      simp only [gam]; push_cast; ring
    have s := sign_mul_self' (zq p v I x)
    rw [← vis_zq hp] at s
    have s3 : vis v I x * zq p v I x ^ 3 = |zq p v I x| ^ 3 := by
      rw [show vis v I x * zq p v I x ^ 3 = vis v I x * zq p v I x * zq p v I x ^ 2 by ring, s, ← sq_abs]; ring
    have t3 : ∑ i, (v i * Yv p I x i) ^ 3 = 1 / p * ∑ i, v i ^ 3 * Yv p I x i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      have : Yv p I x i ^ 3 = 1 / p * Yv p I x i := by
        rw [Yv]; split_ifs
        · have : sg (x i) ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num
          rw [div_pow, pow_succ (sg _), this, pow_succ √p, d2]; field_simp
        · simp
      rw [mul_pow, this]; ring
    have t2 : ∑ i, (v i * Yv p I x i) ^ 2 = ∑ i, v i ^ 2 * Yv p I x i ^ 2 := sum_congr rfl fun i _ => mul_pow _ _ _
    rw [t2, t3] at h
    have e1 : ∑ i, v i ^ 2 * (|zq p v I x| * Yv p I x i ^ 2) = vis v I x * zq p v I x * ∑ i, v i ^ 2 * Yv p I x i ^ 2 := by
      rw [s, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, v i ^ 3 * (vis v I x * Yv p I x i) = vis v I x * ∑ i, v i ^ 3 * Yv p I x i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e, e1, e2, ← s3]
    linear_combination -k0 * vis v I x * h
  have tot : 6 * ∑ A : Finset (Fin n) with A.card = 3, Hc v A * Qv p v A =
      k0 * (3 * ∑ i, v i ^ 2 * (EQ p fun I x => |zq p v I x| * Yv p I x i ^ 2) - (EQ p fun I x => |zq p v I x| ^ 3) - 2 / p * ∑ i, v i ^ 3 * Band.Q1 p v i) := by
    have h := EQ_congr (p := p) pt
    simp only [EQ_mul_left, EQ_sub, EQ_sum] at h
    exact h
  rw [tot]
  refine mul_le_mul_of_nonneg_left ?_ k0_pos.le
  have o := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (one_coord hp hp1 v i) (sq_nonneg (v i))
  have e3 : ∑ i, v i ^ 2 * ((EQ p fun I x => |zq p v I x|) + (1 - p) / 3 * (v i * Band.Q1 p v i / p)) =
      (EQ p fun I x => |zq p v I x|) + (1 - p) / (3 * p) * ∑ i, v i ^ 3 * Band.Q1 p v i := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hv, one_mul]
    congr 1; rw [mul_sum]; exact sum_congr rfl fun i _ => by field_simp
  rw [e3] at o
  have e4 : (1 + p) * (∑ i, v i ^ 3 * Band.Q1 p v i) / p = 2 / p * (∑ i, v i ^ 3 * Band.Q1 p v i) - 3 * ((1 - p) / (3 * p) * ∑ i, v i ^ 3 * Band.Q1 p v i) := by
    field_simp; ring
  rw [e4]; linarith

theorem yy_self (hp : 0 < p) (v : Fin n → ℝ) : ∑ i, v i * Band.Q1 p v i = EQ p fun I x => |zq p v I x| := by
  rw [← yy_eq, yy]; exact EQ_congr fun I x => by rw [vis_zq hp, sign_mul_self']

/-- The perpendicular part. -/
theorem perp (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) {y : ℝ} (hy : ∑ i, v i * Band.Q1 p v i = y) :
    ∑ i, v i ^ 3 * Band.Q1 p v i ≤ B4 v * y + √((∑ i, v i ^ 6) * (2 / π - y ^ 2)) := by
  have h1 := Band.Q1_norm hp hp1 v
  have h2 : ∑ i, (Band.Q1 p v i - y * v i) ^ 2 = ∑ i, Band.Q1 p v i ^ 2 - y ^ 2 := by
    have k : ∀ i, (Band.Q1 p v i - y * v i) ^ 2 = Band.Q1 p v i ^ 2 - 2 * y * (v i * Band.Q1 p v i) + y ^ 2 * v i ^ 2 := fun i => by ring
    simp only [k]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hy, hv]; ring
  have h3 := sum_mul_sq_le_sq_mul_sq univ (fun i => v i ^ 3) fun i => Band.Q1 p v i - y * v i
  have h4 : ∑ i, v i ^ 3 * Band.Q1 p v i = B4 v * y + ∑ i, v i ^ 3 * (Band.Q1 p v i - y * v i) := by
    rw [B4, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h4]; refine add_le_add le_rfl (le_sqrt_of_sq_le (h3.trans ?_))
  have e : ∑ i, (v i ^ 3) ^ 2 = ∑ i, v i ^ 6 := sum_congr rfl fun i _ => by ring
  rw [e, h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (sum_nonneg fun i _ => by positivity)

/-- The sum over the levels from below: one Cauchy inequality for the error of the third level and all higher levels. -/
theorem sum_low (hp : 0 < p) (hp1 : p ≤ 1 / 20) (ha : Strict a) (hx : k0 ≤ nx a) {y : ℝ} (hy : ∑ i, dir a i * Band.Q1 p (dir a) i = y)
    (h3 : ∑ A : Finset (Fin n) with A.card = 3, (coeff (sgn a) A - Hc (dir a) A) ^ 2 ≤ 0.02) :
    nx a * y + p * ((∑ A : Finset (Fin n) with A.card = 3, Hc (dir a) A * Qv p (dir a) A) - √((1 - y ^ 2) * (0.02 + p ^ 2 * (1 - 2 / π)))) ≤
      ∑ S, √p ^ (S.card - 1) * (coeff (sgn a) S * Qv p (dir a) S) := by
  have x0 : 0 < nx a := k0_pos.trans_le hx
  have hv := dir_unit x0
  set v := dir a with hvd
  set f := sgn a with hf
  set Q := Qv p v with hQ
  set g : Finset (Fin n) → ℝ := fun S => if S.card = 3 then |coeff f S - Hc v S| else if 5 ≤ S.card then p * |coeff f S| else 0 with hg
  set R : Finset (Fin n) → ℝ := fun S => if 3 ≤ S.card then |Q S| else 0 with hR
  have hd := sqrt_pos.2 hp
  have d2 : √p ^ 2 = p := sq_sqrt hp.le
  have d1 : √p ≤ 1 := sqrt_le_one.2 (by linarith)
  have single : ∀ F : Finset (Fin n) → ℝ, (∑ S, if S.card = 1 then F S else 0) = ∑ i, F {i} := fun F => by
    have e : univ.filter (fun A : Finset (Fin n) => A.card = 1) = univ.image fun i : Fin n => ({i} : Finset (Fin n)) := by
      ext A; simp [card_eq_one, eq_comm]
    rw [← sum_filter, e, sum_image (by intro i _ j _ h; simpa using h)]
  have term : ∀ S : Finset (Fin n), (if S.card = 1 then coeff f S * Q S else 0) + p * (if S.card = 3 then Hc v S * Q S else 0) - p * (g S * R S) ≤
      √p ^ (S.card - 1) * (coeff f S * Q S) := fun S => by
    rcases Nat.even_or_odd S.card with h | h
    · have c0 : coeff f S = 0 := coeff_odd (sgn_opp a) h
      have c1 : S.card ≠ 1 := fun e => by rw [e] at h; exact absurd h (by decide)
      have c3 : S.card ≠ 3 := fun e => by rw [e] at h; exact absurd h (by decide)
      simp [hg, c0, c1, c3]
    by_cases h1 : S.card = 1
    · simp [hg, h1]
    by_cases h33 : S.card = 3
    · simp only [hg, hR, h33]; norm_num; rw [d2]
      have := neg_abs_le ((coeff f S - Hc v S) * Q S)
      rw [abs_mul] at this; nlinarith
    have h5 : 5 ≤ S.card := by obtain ⟨k, hk⟩ := h; omega
    simp only [hg, hR, h1, h33, h5, show 3 ≤ S.card by omega, ite_true, ite_false, mul_zero, zero_add, zero_sub]
    have e1 : √p ^ (S.card - 1) ≤ p * p := by
      have : √p ^ 4 = p * p := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, d2]; ring
      rw [← this]; exact pow_le_pow_of_le_one hd.le d1 (by omega)
    have e2 := neg_abs_le (coeff f S * Q S)
    have e3 := abs_nonneg (coeff f S * Q S)
    have e4 : 0 ≤ √p ^ (S.card - 1) := by positivity
    have e5 := mul_le_mul_of_nonneg_left e2 e4
    have e6 := mul_le_mul_of_nonneg_right e1 e3
    rw [abs_mul] at e5 e6; nlinarith
  have tot := sum_le_sum fun S (_ : S ∈ (univ : Finset (Finset (Fin n)))) => term S
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, single fun S => coeff f S * Q S, ← sum_filter] at tot
  have o1 : ∑ i, coeff f {i} * Q {i} = nx a * y := by
    rw [← hy, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [hQ, Qv_one, show v i = coeff f {i} / nx a from rfl]; field_simp
  rw [o1] at tot
  -- Cauchy
  have cs := sum_mul_sq_le_sq_mul_sq univ g R
  have R2 : ∑ S, R S ^ 2 ≤ 1 - y ^ 2 := by
    have b := bessel hp (by linarith) v
    have c := sum_mul_sq_le_sq_mul_sq univ v fun i => Band.Q1 p v i
    rw [hy, hv, one_mul] at c
    have s : ∑ S, R S ^ 2 + (∑ S, if S.card = 1 then Q S ^ 2 else 0) ≤ ∑ S, Q S ^ 2 := by
      rw [← sum_add_distrib]; refine sum_le_sum fun S _ => ?_
      by_cases h1 : S.card = 1
      · simp [hR, h1]
      · by_cases h3 : 3 ≤ S.card
        · simp [hR, h1, h3]
        · simp [hR, h1, h3]; positivity
    rw [single fun S => Q S ^ 2] at s
    simp only [hQ, Qv_one] at s b
    linarith
  have g2 : ∑ S, g S ^ 2 ≤ 0.02 + p ^ 2 * (1 - 2 / π) := by
    have ps : ∑ S, coeff f S ^ 2 = 1 := by
      have h : ∀ x, f x * f x = 1 := fun x => by
        rw [hf]; unfold sgn; rcases Real.sign_apply_eq_of_ne_zero _ (ha x) with h | h <;> rw [h] <;> norm_num
      have h1 := Erasure.parseval f f
      rw [Ex_congr h, Ex_const] at h1
      rw [h1]; exact sum_congr rfl fun A _ => sq _
    have s : ∑ S, g S ^ 2 + p ^ 2 * (∑ S, if S.card = 1 then coeff f S ^ 2 else 0) ≤ (∑ S : Finset (Fin n), if S.card = 3 then (coeff f S - Hc v S) ^ 2 else 0) + p ^ 2 * ∑ S, coeff f S ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; refine sum_le_sum fun S _ => ?_
      by_cases h1 : S.card = 1
      · simp [hg, h1]
      by_cases h3 : S.card = 3
      · simp [hg, h3]; positivity
      by_cases h5 : 5 ≤ S.card
      · simp [hg, h1, h3, h5, mul_pow]
      · simp [hg, h1, h3, h5]; positivity
    rw [single fun S => coeff f S ^ 2, ps, ← sum_filter, hf, ← nx_sq] at s
    have : 2 / π ≤ nx a ^ 2 := by rw [← Every.k0_sq]; exact pow_le_pow_left₀ k0_pos.le hx 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg p)]
  have key : ∑ S, g S * R S ≤ √((1 - y ^ 2) * (0.02 + p ^ 2 * (1 - 2 / π))) := by
    refine le_sqrt_of_sq_le (cs.trans ?_)
    rw [mul_comm]
    exact mul_le_mul R2 g2 (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans R2)
  have := mul_le_mul_of_nonneg_left key hp.le
  linarith

theorem y0_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.28) : 0 < y0 s := by
  have := pow_le_pow_left₀ h0 h1 2
  have k := k0_gt
  rw [y0]; norm_num at this ⊢; linarith

/-- The upper bound at `q = .9`. -/
theorem upper_nine (h2 : SparseLow) : UpperNine := fun n a r F hs => by
  have x0 : 0 < nx a := k0_pos.trans_le F.one
  have hv := dir_unit x0
  have s0 := ss_nonneg a
  have hB : B4 (dir a) = ss a ^ 2 := (ss_sq a).symm
  set p : ℝ := 1 / 20 with hp
  have p0 : 0 < p := by rw [hp]; norm_num
  set y := EQ p fun I x => |zq p (dir a) I x| with hy
  have hyy := yy_self p0 (dir a)
  rw [← hy] at hyy
  have y1 : y0 (ss a) ≤ y := h2 n (dir a) hv
  have yp := y0_pos s0 hs
  have y2 : y ≤ k0 := by
    have := yy_le (a := dir a) (v := dir a) p0.le (by rw [hp]; norm_num : p ≤ 1)
    rw [yy_eq, hyy] at this; linarith [del_nonneg (by rw [hp] : 1 / 20 ≤ p) (by rw [hp]; norm_num) hv]
  have sqy : y0 (ss a) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ yp.le y1 2
  have kk : k0 ^ 2 = 2 / π := Every.k0_sq
  have raw := upper_raw p0 (by rw [hp]; norm_num) F.strict (dir a)
  have low := sum_low p0 (by rw [hp]) F.strict F.one hyy (rem3 F hs)
  have cub := cubic_low p0 (by rw [hp]) hv
  have th := three_le p0 (by rw [hp]) hv
  have pe := perp (by rw [hp]) (by rw [hp]; norm_num) hv hyy
  rw [← hy] at cub
  have pe2 : (∑ i, dir a i ^ 3 * Band.Q1 p (dir a) i) / p ≤ hh (ss a) := by
    rw [hh, ← hp]; refine div_le_div_of_nonneg_right (pe.trans (add_le_add ?_ (sqrt_le_sqrt ?_))) p0.le
    · rw [hB]; exact mul_le_mul_of_nonneg_left y2 (sq_nonneg _)
    · refine mul_le_mul ((six_le_ss a).trans (le_of_eq (by rw [← ss_sq]; ring))) (by linarith) ?_ (by positivity)
      rw [← kk]; nlinarith [y0_pos s0 hs]
  have th2 : (EQ p fun I x => |zq p (dir a) I x| ^ 3) ≤ √(3 + 17 * ss a ^ 2) := by
    refine th.trans (le_of_eq ?_); rw [hB, hp]; norm_num
  have sq1 : √((1 - y ^ 2) * (0.02 + p ^ 2 * (1 - 2 / π))) ≤ √((1 - y0 (ss a) ^ 2) * (0.02 + p ^ 2 * (1 - 2 / π))) := by
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) ?_)
    have := K_lt; have : 0 ≤ p ^ 2 * (1 - 2 / π) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have wl : ww (ss a) ≤ (∑ A : Finset (Fin n) with A.card = 3, Hc (dir a) A * Qv p (dir a) A) - √((1 - y ^ 2) * (0.02 + p ^ 2 * (1 - 2 / π))) := by
    rw [ww, ← hp]
    have : k0 * (3 * y0 (ss a) - √(3 + 17 * ss a ^ 2) - (1 + p) * hh (ss a)) ≤ 6 * ∑ A : Finset (Fin n) with A.card = 3, Hc (dir a) A * Qv p (dir a) A := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ k0_pos.le) cub
      have := mul_le_mul_of_nonneg_left pe2 (show 0 ≤ 1 + p by linarith)
      rw [← mul_div_assoc] at this; linarith
    refine sub_le_sub ?_ sq1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact this.trans (le_of_eq (mul_comm _ _))
  have xy : k0 * y0 (ss a) ≤ nx a * y := mul_le_mul F.one y1 yp.le x0.le
  have q : 1 - 2 * p = 0.9 := by rw [hp]; norm_num
  rw [q] at raw
  refine raw.trans ?_
  rw [E9, ← hp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := (add_le_add xy (mul_le_mul_of_nonneg_left wl p0.le)).trans low
  rw [sub_sub]
  exact sub_le_sub_left this _
end
end Every.Nine
