import Band.Dual.Signed.Bridge
import Band.Dual.Norms.Moment

/-! # The pointwise bounds integrated: `Signed` from `PtLow`, `PtUp`, `PtMark`, `TailAll` -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure MeasureTheory OP Nrm
open scoped Nat
noncomputable section
variable {n : ℕ} {m r C : ℝ} {v : Fin n → ℝ}

/-- Polynomial bounds against a weight with a small negative part. -/
theorem key {M : Mo} (hZ : 1 * M.Z < 1) (G : Good M) {A T : ℝ → ℝ} {a1 a2 a3 a4 b1 b2 b3 b4 g : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4) (hg : 0 ≤ g)
    (hi : IntegrableOn (fun x => M.W x * A x) (Set.Ioi 0)) (hT : IntegrableOn T (Set.Ioi (15 / 4)))
    (hn : ∀ x, 0 < x → M.W x < 0 → -A x ≤ exp (x ^ 2 / 2) * (b1 * x ^ 2 + b2 * (x ^ 2) ^ 2 + b3 * (x ^ 2) ^ 3 + b4 * (x ^ 2) ^ 4))
    (hp : ∀ x, 0 < x → 0 ≤ M.W x → M.W x * A x ≤
      M.W x * (exp (x ^ 2 / 2) * (a1 * x ^ 2 + a2 * (x ^ 2) ^ 2 + a3 * (x ^ 2) ^ 3 + a4 * (x ^ 2) ^ 4 - g * (x ^ 2) ^ 2)) + (Set.Ioi (15 / 4)).indicator T x) :
    Ko * (∫ x in Set.Ioi (0 : ℝ), M.W x * A x) ≤ a1 * M.ps 1 1 + a2 * M.ps 1 2 + a3 * M.ps 1 3 + a4 * M.ps 1 4 +
      (b1 * M.ng 1 1 + b2 * M.ng 1 2 + b3 * M.ng 1 3 + b4 * M.ng 1 4) - g * M.sg 1 2 + Ko * ∫ x in Set.Ioi (15 / 4 : ℝ), T x := by
  let P : ℕ → ℝ → ℝ := fun i x => x ^ (2 * i) * exp (1 * x ^ 2 / 2) * M.W x
  let Q : ℕ → ℝ → ℝ := fun i x => x ^ (2 * i) * exp (1 * x ^ 2 / 2) * max 0 (-M.W x)
  have hP (i : ℕ) : HI (P i) (M.sg 1 i / Ko) := by
    obtain ⟨u, w, -⟩ := G.1 1 zero_le_one hZ i
    exact ⟨u, by rw [eq_div_iff Ko_pos.ne', mul_comm]; exact w⟩
  have hQ (i : ℕ) : HI (Q i) (∫ x in Set.Ioi (0 : ℝ), Q i x) := by
    refine ⟨?_, rfl⟩
    have e : Q i = fun x => max (-P i x) 0 := by
      funext x
      have : 0 ≤ x ^ (2 * i) * exp (1 * x ^ 2 / 2) := by rw [pow_mul]; positivity
      simp only [P, Q]; rw [mul_max_of_nonneg _ _ this, mul_zero, max_comm, mul_neg]
    rw [e]; exact (hP i).1.neg.pos_part
  have hq (i : ℕ) : Ko * (∫ x in Set.Ioi (0 : ℝ), Q i x) ≤ M.ng 1 i := (G.1 1 zero_le_one hZ i).2.2
  have hI : HI ((Set.Ioi (15 / 4)).indicator T) (∫ x in Set.Ioi (15 / 4 : ℝ), T x) := by
    refine ⟨(hT.integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 (by norm_num)]
  have F := (((((hP 1).mul a1).add ((hQ 1).mul (a1 + b1))).add (((hP 2).mul (a2 - g)).add ((hQ 2).mul (a2 + b2)))).add
    ((((hP 3).mul a3).add ((hQ 3).mul (a3 + b3))).add (((hP 4).mul a4).add ((hQ 4).mul (a4 + b4))))).add hI
  have k := setIntegral_mono_on hi F.1 measurableSet_Ioi fun x hx => ?_
  · rw [F.2] at k
    have k' := mul_le_mul_of_nonneg_left k Ko_pos.le
    have c1 := mul_le_mul_of_nonneg_left (hq 1) (add_nonneg ha1 hb1)
    have c2 := mul_le_mul_of_nonneg_left (hq 2) (add_nonneg ha2 hb2)
    have c3 := mul_le_mul_of_nonneg_left (hq 3) (add_nonneg ha3 hb3)
    have c4 := mul_le_mul_of_nonneg_left (hq 4) (add_nonneg ha4 hb4)
    have d (i : ℕ) : Ko * (M.sg 1 i / Ko) = M.sg 1 i := mul_div_cancel₀ _ Ko_pos.ne'
    have d1 := d 1; have d2 := d 2; have d3 := d 3; have d4 := d 4
    simp only [Mo.ps]
    linear_combination k' + c1 + c2 + c3 + c4 + a1 * d1 + (a2 - g) * d2 + a3 * d3 + a4 * d4
  · have x0 : 0 < x := hx
    have E : exp (1 * x ^ 2 / 2) = exp (x ^ 2 / 2) := by rw [one_mul]
    have N0 := exp_pos (x ^ 2 / 2)
    rcases le_or_gt 0 (M.W x) with h | h
    · refine (hp x x0 h).trans (le_of_eq ?_)
      simp only [P, Q, E]; rw [max_eq_left (by linarith : -M.W x ≤ 0)]; ring
    · have hx2 : x ^ 2 < 0.51 := by by_contra! q; exact absurd (G.2 x q) (not_le.2 h)
      have : x ∉ Set.Ioi (15 / 4 : ℝ) := fun q => by
        have : (15 / 4 : ℝ) < x := q
        nlinarith
      rw [Set.indicator_of_notMem this]
      have a := mul_le_mul_of_nonneg_left (hn x x0 h) (by linarith : 0 ≤ -M.W x)
      have b : 0 ≤ g * (-M.W x) * (exp (x ^ 2 / 2) * (x ^ 2) ^ 2) := mul_nonneg (mul_nonneg hg (by linarith)) (by positivity)
      simp only [P, Q, E]; rw [max_eq_right (by linarith : 0 ≤ -M.W x)]
      linear_combination a + b

/-- Beyond the range. -/
theorem far_pt (hT : TailPt) (hC : 0 < C) (hv : ∑ i, v i ^ 2 = 1) (hm : 1 ≤ m) {x : ℝ} (x0 : 0 < x) (hx : Yo ^ 2 * C < x ^ 4 * B4 v) :
    |Ag m v x - Rf m v x| ≤ exp (x ^ 2 / 2) * (B4 v * tlg C (|m - 3| / 6) 0 x) := by
  have k0p : 0 < k0 := k0_pos
  have B0 := B4_nonneg v
  have N0 := exp_pos (x ^ 2 / 2)
  have hY : 0 < Yo := by rw [Yo]; norm_num
  have a1 := hT.1 n v m x hv hm x0
  have a2 := hT.2 x x0
  have a3 := (AA_one (b := sq2 v) (x := x) (fun i => sq_nonneg _) hv).1
  have a4 : 0 ≤ AA (sq2 v) x fun _ => 1 := by
    have := AA_mono (b := sq2 v) (x := x) (fun i => sq_nonneg _) (h := fun _ => 0) (k := fun _ => 1) fun _ => zero_le_one
    simpa [AA] using this
  have e : Ag m v x = AA (sq2 v) x (fun S => GX m v S ∅ x) - AA (sq2 v) x fun _ => 1 := by
    have := AA_add (sq2 v) x (fun S => GX m v S ∅ x) fun _ => -1 * 1
    rw [AA_mul (sq2 v) x (-1) fun _ => 1] at this
    rw [Ag, sub_eq_add_neg, ← neg_one_mul (AA (sq2 v) x fun _ => 1), ← this]; congr 1; funext S; ring
  have f0 : 0 ≤ F0 x := tsum_nonneg fun l => wt_nonneg x l
  have f1 := F0_le x
  have t : 2 * (exp (x ^ 2 / 2) / (k0 * x)) ≤ exp (x ^ 2 / 2) * (B4 v * (2.51 * x ^ 3 / (C * Yo ^ 2))) := by
    have kk : 2 ≤ 2.51 * k0 := by
      have h1 := k0_sq
      have h2 : 0.636 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2, pi_lt_d4]
      nlinarith
    have q : 2 * (C * Yo ^ 2) ≤ 2.51 * x ^ 3 * B4 v * (k0 * x) := by
      have := mul_le_mul kk hx.le (by positivity) (by positivity)
      linear_combination this
    rw [show 2 * (exp (x ^ 2 / 2) / (k0 * x)) = exp (x ^ 2 / 2) * (2 / (k0 * x)) by ring,
      show B4 v * (2.51 * x ^ 3 / (C * Yo ^ 2)) = 2.51 * x ^ 3 * B4 v / (C * Yo ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ N0.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact q
  have g : |Rf m v x| ≤ exp (x ^ 2 / 2) * (B4 v * (|m - 3| / 6 * (x ^ 2 + x ^ 4 / 4))) := by
    have : |(x ^ 2) ^ 2 * F0 x / 24 - x ^ 2 * exp (x ^ 2 / 2) / 6| ≤ exp (x ^ 2 / 2) * ((x ^ 2 + x ^ 4 / 4) / 6) := by
      have h1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ (x ^ 2) ^ 2)
      have h2 : 0 ≤ (x ^ 2) ^ 2 * F0 x := by positivity
      have h3 : 0 ≤ x ^ 2 * exp (x ^ 2 / 2) := by positivity
      have h4 : 0 ≤ x ^ 4 * exp (x ^ 2 / 2) := by positivity
      rw [abs_le]; constructor <;> nlinarith
    rw [Rf, abs_mul, abs_mul, abs_of_nonneg B0]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    ring
  rw [e, tlg]
  rw [abs_le] at a1 g ⊢
  constructor
  · linarith [a1.1, g.2]
  · linarith [a1.2, g.1]

/-- The bounds on the range, the tail and the moments together; `A` is the error of the main term, with either sign. -/
theorem comb (hT : TailAll) (h : Dom r C) {M : Mo} (hM : Wts r M) (hZ : 1 * M.Z < 1) (hS : Small C v) (hm : 1 ≤ m) {A : ℝ → ℝ}
    (hA : ∀ x, |A x| = |Ag m v x - Rf m v x|) {a1 a2 a3 a4 b1 b2 b3 b4 g e : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hge : g ≤ B4 v * e) (hi : IntegrableOn (fun x => M.W x * A x) (Set.Ioi 0))
    (hn : ∀ x, 0 < x → M.W x < 0 → -A x ≤ exp (x ^ 2 / 2) * (b1 * x ^ 2 + b2 * (x ^ 2) ^ 2 + b3 * (x ^ 2) ^ 3 + b4 * (x ^ 2) ^ 4))
    (hp : ∀ x, 0 < x → x ^ 4 * B4 v ≤ Yo ^ 2 * C → A x ≤
      exp (x ^ 2 / 2) * (a1 * x ^ 2 + a2 * (x ^ 2) ^ 2 + a3 * (x ^ 2) ^ 3 + a4 * (x ^ 2) ^ 4 - g * (x ^ 2) ^ 2)) :
    k0 * Ko * (∫ x in Set.Ioi (0 : ℝ), M.W x * A x) ≤ k0 * (a1 * M.ps 1 1 + a2 * M.ps 1 2 + a3 * M.ps 1 3 + a4 * M.ps 1 4 +
      (b1 * M.ng 1 1 + b2 * M.ng 1 2 + b3 * M.ng 1 3 + b4 * M.ng 1 4) - g * M.sg 1 2) + B4 v * M.st C (|m - 3| / 6) e := by
  have G : Good M := moment r h.lo h.hi M hM
  have B0 := B4_nonneg v
  have a0 : 0 ≤ |m - 3| / 6 := by positivity
  have C0 := h.pos
  have hY : Yo = (15 / 4) ^ 2 := rfl
  obtain ⟨t1, t2⟩ := hT.2 r C (|m - 3| / 6) e M h hM a0 he
  have tn (x : ℝ) (x0 : 0 < x) : 0 ≤ tlg C (|m - 3| / 6) e x := by rw [tlg]; positivity
  have k := key hZ G (T := fun x => B4 v * (tlg C (|m - 3| / 6) e x * exp (x ^ 2 / 2) * M.W x)) ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hg hi (t1.const_mul _) hn fun x x0 hW => ?_
  · rw [integral_const_mul] at k
    have k' := mul_le_mul_of_nonneg_left k k0_pos.le
    have t3 := mul_le_mul_of_nonneg_left t2 B0
    linear_combination k' + t3
  · have N0 := exp_pos (x ^ 2 / 2)
    rcases le_or_gt (x ^ 4 * B4 v) (Yo ^ 2 * C) with q | q
    · refine (mul_le_mul_of_nonneg_left (hp x x0 q) hW).trans (le_add_of_nonneg_right ?_)
      refine Set.indicator_apply_nonneg fun hx => ?_
      have := tn x x0
      positivity
    · have hx : 15 / 4 < x := by
        by_contra! w
        have w2 : x ^ 4 ≤ Yo ^ 2 := by rw [hY, ← pow_mul]; exact pow_le_pow_left₀ x0.le w 4
        have := mul_le_mul w2 hS.2 B0 (by positivity)
        linarith
      rw [Set.indicator_of_mem (show x ∈ Set.Ioi (15 / 4 : ℝ) from hx)]
      have f := (le_abs_self _).trans ((hA x).le.trans (far_pt hT.1 C0 hS.1 hm x0 q))
      have p0 : 0 ≤ exp (x ^ 2 / 2) * (a1 * x ^ 2 + a2 * (x ^ 2) ^ 2 + a3 * (x ^ 2) ^ 3 + a4 * (x ^ 2) ^ 4) := by positivity
      have g0 := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ exp (x ^ 2 / 2) * x ^ 4)
      have : A x ≤ exp (x ^ 2 / 2) * (a1 * x ^ 2 + a2 * (x ^ 2) ^ 2 + a3 * (x ^ 2) ^ 3 + a4 * (x ^ 2) ^ 4 - g * (x ^ 2) ^ 2) +
          exp (x ^ 2 / 2) * (B4 v * tlg C (|m - 3| / 6) e x) := by
        rw [tlg] at f ⊢; linear_combination f + p0 + g0
      refine (mul_le_mul_of_nonneg_left this hW).trans (le_of_eq ?_)
      ring

/-- A pair as two singles. -/
theorem pair_split {z p L h D : ℝ} (hD : D ≠ 0) (hp : 0 < p) {f : ℝ → ℝ} (a : IntegrableOn (fun x => (oneM √p).W x * f x) (Set.Ioi 0))
    (b : IntegrableOn (fun x => (oneM z).W x * f x) (Set.Ioi 0)) :
    IntegrableOn (fun x => (pairM z p L h D).W x * f x) (Set.Ioi 0) ∧
    D * (∫ x in Set.Ioi (0 : ℝ), (pairM z p L h D).W x * f x) = L * (∫ x in Set.Ioi (0 : ℝ), (oneM z).W x * f x) - ∫ x in Set.Ioi (0 : ℝ), (oneM √p).W x * f x := by
  have e (x : ℝ) : (pairM z p L h D).W x * f x = 1 / D * (L * ((oneM z).W x * f x) - (oneM √p).W x * f x) := by
    simp only [pairM, oneM]; rw [sq_sqrt hp.le]; field_simp
  simp only [e]
  have i := (b.const_mul L).sub a
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub (b.const_mul L) a, integral_const_mul]; field_simp

theorem Wt (hS : Small C v) (h : Dom r C) : 0 ≤ √C ∧ √C ≤ 1 ∧ D6 v ≤ √C * B4 v :=
  ⟨sqrt_nonneg _, sqrt_le_one.2 (by linarith [h.cap]), D6_le hS.2⟩

theorem signedA (hL : PtLow) (hU : PtUp) (hT : TailAll) : SignedA := by
  intro n v r C h hr hS
  have r0 : 0 < r := by linarith [h.lo]
  have r1 : r < 1 := by linarith [h.hi]
  have D0 : 0 < Dl r := by rw [Dl]; linarith [h.lo]
  have p0 := h.pp_pos
  obtain ⟨s0, s1, hD⟩ := Wt hS h
  have B0 := B4_nonneg v
  have D60 := D6_nonneg v
  have C0 := h.pos
  obtain ⟨i1, e1⟩ := bridge_o h.dd_pos h.dd_lt hS.1
  obtain ⟨i2, e2⟩ := bridge_o r0 r1 hS.1
  obtain ⟨j1, f1⟩ := main_int h.dd_pos h.dd_lt 1 v
  obtain ⟨j2, f2⟩ := main_int r0 r1 1 v
  obtain ⟨u1, u2⟩ := pair_split (L := 2 * dd r) (h := (1 + r) / 2) D0.ne' p0 i1 i2
  obtain ⟨w1, w2⟩ := pair_split (L := 2 * dd r) (h := (1 + r) / 2) D0.ne' p0 j1 j2
  rw [show pairM r (pp r) (2 * dd r) ((1 + r) / 2) (Dl r) = pA r from rfl] at u1 u2 w1 w2
  have k := comb (m := 1) (A := fun x => Ag 1 v x - Rf 1 v x) (a1 := 0) (a2 := 0) (a3 := B4 v * (C * 0.126) + D6 v * ((1 - √C) / 6 * ((1 - √C) * √C / 4))) (a4 := B4 v * (C / 288))
    (b1 := 0) (b2 := B4 v * (√C / 3 + C / 6)) (b3 := B4 v * (0.035 * √C + C / 6 + 0.17 * C / 3)) (b4 := 0) (g := D6 v * ((1 - √C) / 6)) (e := √C / 6)
    hT h (Or.inl ⟨hr, rfl⟩) (by change 1 * r ^ 2 < 1; nlinarith) hS le_rfl (fun _ => rfl) le_rfl le_rfl
    (by have : 0 ≤ 1 - √C := by linarith
        positivity) (by positivity) le_rfl (by positivity) (by positivity) le_rfl
    (mul_nonneg D60 (by linarith)) (by positivity)
    (by have := mul_le_mul hD (show (1 - √C) / 6 ≤ 1 / 6 by linarith) (by linarith) (by positivity)
        linarith)
    (by simp only [mul_sub]; exact u1.sub w1)
    (fun x x0 hW => ?_) fun x x0 hx => ?_
  · have i : ∫ x in Set.Ioi (0 : ℝ), (pA r).W x * (Ag 1 v x - Rf 1 v x) = (∫ x in Set.Ioi (0 : ℝ), (pA r).W x * Ag 1 v x) - ∫ x in Set.Ioi (0 : ℝ), (pA r).W x * Rf 1 v x := by
      simp only [mul_sub]; exact integral_sub u1 w1
    rw [i, show |(1 : ℝ) - 3| / 6 = 1 / 3 by norm_num [abs_of_neg]] at k
    have k' := mul_le_mul_of_nonneg_left k D0.le
    have l : ∑ S, Hr v S * ea r v S = (∑ S, Hr v S * eo (dd r) v S) - 2 * dd r * ∑ S, Hr v S * eo r v S := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by rw [ea]; ring
    rw [l, e1, e2, sA, sA', s15]
    simp only [dd] at *
    linear_combination k' - k0 * Ko * u2 + k0 * Ko * w2 + 2 * √(pp r) * f2 - f1
  · have y1 : x ^ 2 < 0.51 := by
      by_contra! q
      exact absurd ((moment r h.lo h.hi (pA r) (Or.inl ⟨hr, rfl⟩)).2 x q) (not_le.2 hW)
    have := hL n v C x h.cap hS x0 (by
      have a : x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
      have b := mul_le_mul a hS.2 B0 zero_le_one
      have : (1 : ℝ) ≤ Yo ^ 2 := by rw [Yo]; norm_num
      nlinarith)
    rw [low1] at this
    linear_combination this
  · have := hU n v C x h.cap hS x0 hx
    linear_combination this

theorem signedD (hL : PtLow) (hT : TailAll) : SignedD := by
  intro n v r C h hr hS
  obtain ⟨s0, s1, hD⟩ := Wt hS h
  have B0 := B4_nonneg v
  have C0 := h.pos
  obtain ⟨i1, e1⟩ := bridge_o h.dd_pos h.dd_lt hS.1
  obtain ⟨j1, f1⟩ := main_int h.dd_pos h.dd_lt 1 v
  have k := comb (M := oneM (dd r)) (m := 1) (A := fun x => -(Ag 1 v x - Rf 1 v x)) (a1 := 0) (a2 := B4 v * (√C / 3 + C / 6)) (a3 := B4 v * (0.035 * √C + C / 6 + 0.17 * C / 3)) (a4 := 0)
    (b1 := 0) (b2 := 0) (b3 := 0) (b4 := 0) (g := 0) (e := √C / 6)
    hT h (Or.inr (Or.inr rfl)) (by change 1 * dd r ^ 2 < 1; rw [h.dd_sq]; linarith [h.pp_lt]) hS le_rfl (fun _ => abs_neg _) le_rfl (by positivity) (by positivity)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by positivity) (by positivity)
    (by simp only [mul_neg, mul_sub]; exact (i1.sub j1).neg)
    (fun x x0 hW => absurd (oneW h.dd_pos x) (not_le.2 hW)) fun x x0 hx => ?_
  · have i : ∫ x in Set.Ioi (0 : ℝ), (oneM (dd r)).W x * -(Ag 1 v x - Rf 1 v x) = (∫ x in Set.Ioi (0 : ℝ), (oneM (dd r)).W x * Rf 1 v x) - ∫ x in Set.Ioi (0 : ℝ), (oneM (dd r)).W x * Ag 1 v x := by
      rw [← integral_sub j1 i1]; exact integral_congr_ae (.of_forall fun x => by ring)
    rw [i, show |(1 : ℝ) - 3| / 6 = 1 / 3 by norm_num [abs_of_neg]] at k
    have l : -∑ S, Hr v S * eo (dd r) v S = -(k0 * Ko * ∫ x in Set.Ioi (0 : ℝ), (oneM (dd r)).W x * Ag 1 v x) := by rw [e1]
    rw [sD, s15, l]
    have ps (i : ℕ) : (oneM (dd r)).ps 1 i = (oneM (dd r)).sg 1 i := add_zero _
    simp only [ps] at k
    linear_combination k - f1
  · have := hL n v C x h.cap hS x0 hx
    rw [low1] at this
    linear_combination this

theorem signedT (hM : PtMark) (hT : TailAll) : SignedT := by
  intro n v r C h hS
  have D0 : 0 < Dl r := by rw [Dl]; linarith [h.lo]
  have p0 := h.pp_pos
  have p1 := h.pp_lt
  have z0 : (0 : ℝ) < 1 / 2 := by norm_num
  have z1 : (1 / 2 : ℝ) < 1 := by norm_num
  have m4 : 4 ≤ mm r := by rw [mm, le_div_iff₀ p0]; linarith
  have m20 : mm r ≤ 20 := by rw [mm, div_le_iff₀ p0, pp]; linarith [h.hi]
  have s0 := sqrt_nonneg C
  have B0 := B4_nonneg v
  have C0 := h.pos
  have b0 : 0 ≤ bT (mm r) := by have := le_max_left 0 ((mm r - 8) * 0.15); rw [bT]; linarith
  have a0 : 0 ≤ (mm r - 3) / 6 := by linarith
  obtain ⟨i1, e1⟩ := bridge_s p0 (by linarith) h.dd_pos h.dd_lt hS.1
  obtain ⟨i2, e2⟩ := bridge_s p0 (by linarith) z0 z1 hS.1
  rw [show 1 / pp r = mm r from rfl] at i1 e1 i2 e2
  obtain ⟨j1, f1⟩ := main_int h.dd_pos h.dd_lt (mm r) v
  obtain ⟨j2, f2⟩ := main_int z0 z1 (mm r) v
  obtain ⟨u1, u2⟩ := pair_split (L := 2 * be r) (h := 1 / 4) D0.ne' p0 i1 i2
  obtain ⟨w1, w2⟩ := pair_split (L := 2 * be r) (h := 1 / 4) D0.ne' p0 j1 j2
  rw [show pairM (1 / 2) (pp r) (2 * be r) (1 / 4) (Dl r) = pT r from rfl] at u1 u2 w1 w2
  have pt := fun x x0 => hM n v (mm r) C x m4 m20 h.cap h.far h.mC hS x0
  have k := comb (m := mm r) (A := fun x => Ag (mm r) v x - Rf (mm r) v x) (a1 := 0) (a2 := B4 v * (((mm r - 3) / 6 + bT (mm r)) * √C + (mm r - 3) / 6 * C / 2))
    (a3 := B4 v * ((mm r - 3) / 6 * C / 2 + (mm r / 6) ^ 2 * C / 2 + 0.0375 * √C)) (a4 := B4 v * (0.56 * (mm r / 24) ^ 2 * C))
    (b1 := B4 v * (0.002 * ((mm r - 3) / 6))) (b2 := B4 v * (0.225 * 1.002 * √C + (mm r - 3) / 6 / 4)) (b3 := 0) (b4 := 0) (g := 0) (e := 0)
    hT h (Or.inr (Or.inl rfl)) (by change 1 * (1 / 2 : ℝ) ^ 2 < 1; norm_num) hS (by linarith) (fun _ => rfl) le_rfl
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl (by simp)
    (by simp only [mul_sub]; exact u1.sub w1)
    (fun x x0 hW => ?_) fun x x0 hx => ?_
  · have i : ∫ x in Set.Ioi (0 : ℝ), (pT r).W x * (Ag (mm r) v x - Rf (mm r) v x) = (∫ x in Set.Ioi (0 : ℝ), (pT r).W x * Ag (mm r) v x) - ∫ x in Set.Ioi (0 : ℝ), (pT r).W x * Rf (mm r) v x := by
      simp only [mul_sub]; exact integral_sub u1 w1
    rw [i, abs_of_nonneg (by linarith : 0 ≤ mm r - 3)] at k
    have k' := mul_le_mul_of_nonneg_left k D0.le
    have l : ∑ S, Hr v S * eb r v S = (∑ S, Hr v S * es (pp r) (dd r) v S) - 2 * be r * ∑ S, Hr v S * es (pp r) (1 / 2) v S := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun S _ => by rw [eb]; ring
    rw [l, e1, e2, sT]
    simp only [dd] at *
    linear_combination k' - k0 * Ko * u2 + k0 * Ko * w2 + 2 * be r * f2 - f1
  · have y1 : x ^ 2 ≤ 0.51 := by
      by_contra! q
      exact absurd ((moment r h.lo h.hi (pT r) (Or.inr (Or.inl rfl))).2 x q.le) (not_le.2 hW)
    have := (pt x x0).2 y1
    rw [lowm] at this
    linear_combination this
  · have := (pt x x0).1 hx
    rw [upm] at this
    linear_combination this

/-- `Moment`, `Factors` and `Coef` are proved and used as theorems. -/
theorem signed (hL : PtLow) (hU : PtUp) (hM : PtMark) (hT : TailAll) : Signed := ⟨signedA hL hU hT, signedD hL hT, signedT hM hT⟩

end
end Every.Band.Dual.Sig
