import Band.Fifteen.Leaf

/-! # A passed test proves the bound of `Fifteen` on its interval -/
set_option linter.unusedSectionVars false
namespace Every.Band.Fix
open Real Finset Noise Every.Erasure

theorem le_of_ble {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) (h : I.hi ≤ J.lo) : x ≤ y := by
  have : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast h
  nlinarith [hx.2, hy.1]
theorem lt_of_ble {x y : ℝ} {I J : Iv} (hx : Mem x I) (hy : Mem y J) (h : Nat.succ I.hi ≤ J.lo) : x < y := by
  have : ((I.hi + 1 : ℕ) : ℝ) ≤ J.lo := by exact_mod_cast h
  push_cast at this
  nlinarith [hx.2, hy.1]
theorem pos_of_ble {x : ℝ} {I : Iv} (hx : Mem x I) (h : 1 ≤ I.lo) : 0 < x := by
  have : (1 : ℝ) ≤ I.lo := by exact_mod_cast h
  nlinarith [hx.1]
theorem scale' (p q : ℕ) (hq : 0 < q) {x y : ℝ} {I : Iv} (hx : Mem x I) (e : (p : ℝ) / q * x = y) : Mem y (I.scale p q) := e ▸ scale_mem p hq hx
theorem rat' (p q : ℕ) (hq : 0 < q) {y : ℝ} (e : (p : ℝ) / q = y) : Mem y (rat p q) := e ▸ rat_mem p hq

theorem C5_mem : Mem (4 * k0 * (5 + 1 / 5) * exp (-(25 / 2))) C5 := by
  have h : Mem (exp (-(25 / 2))) (expN (rat 25 2)) := expN_mem (by simpa using rat_mem 25 two_pos) (by decide +kernel)
  have h2 := scale' 104 5 (by norm_num) (mul_mem K1_mem h) (y := 4 * k0 * (5 + 1 / 5) * exp (-(25 / 2))) (by push_cast; ring)
  refine ⟨by simpa [C5] using nonneg h2, h2.2.trans ?_⟩
  exact_mod_cast (show ((K1.mul (expN (rat 25 2))).scale 104 5).hi ≤ 61849000 by decide +kernel)

variable {r C h Xi R e d : ℝ} {rI E Γ s CI M RI XI eI dI' : Iv}

section
variable (h0 : 3 / 5 ≤ r) (h1 : r ≤ 9 / 10) (mr : Mem r rI)
include h0 h1 mr

theorem tI_mem : Mem (1 - r) (tI rI) := sub_mem one_mem mr (by linarith)
theorem r2_mem' : Mem (r ^ 2) (r2 rI) := by rw [sq]; exact mul_mem mr mr
theorem dI_mem : Mem (2 * r - 1) (dI rI) := sub_mem (scale' 2 1 one_pos mr (by push_cast; ring)) one_mem (by linarith)
theorem gI_mem : Mem (gg r 0.05) (gI rI) := by
  have := add_mem (rat' 9 40 (by norm_num) rfl) (scale' 1 20 (by norm_num) mr rfl)
  rwa [show ((9 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) * r = gg r 0.05 by unfold gg; push_cast; ring] at this
theorem aI_mem (c : 1 ≤ (r2 (r2 rI)).lo) : Mem (stA r) (aI rI) := by
  have t := tI_mem h0 h1 mr
  have t2 : Mem ((1 - r) ^ 2) (r2 (tI rI)) := by rw [sq]; exact mul_mem t t
  have rr := r2_mem' h0 h1 mr
  have r4 : Mem (r ^ 4) (r2 (r2 rI)) := by rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]; exact mul_mem rr rr
  exact div_mem (sub_mem (add_mem rr t2) (scale' 11 20 (by norm_num) (mul_mem t t2) (y := 0.55 * (1 - r) ^ 3) (by push_cast; ring))
    (by nlinarith [pow_nonneg (show 0 ≤ 1 - r by linarith) 3, sq_nonneg (1 - r)])) r4 c
theorem bI_mem (c : 1 ≤ (r2 rI).lo) : Mem (stB r) (bI rI) :=
  div_mem (mul_mem (gI_mem h0 h1 mr) (tI_mem h0 h1 mr)) (r2_mem' h0 h1 mr) c
end

/-- The price: `prI` is a lower bound in units `10^(-12)`. -/
theorem price_mem (h0 : 3 / 5 ≤ r) (h1 : r ≤ 9 / 10) (mr : Mem r rI) (mC : Mem C CI) (mM : Mem (h ^ 2) M) (hM : h ^ 2 ≤ 1)
    (c1 : 1 ≤ (gI rI).lo) (c2 : 1 ≤ (tI rI).lo) (c3 : 1 ≤ rI.lo) (c4 : 1 ≤ (Iv.mul (Iv.scale 4 1 (gI rI)) (Iv.mul (dI rI) (FI rI M))).lo)
    (c5 : 1 ≤ (Iv.sub one (Iv.scale 15 1 (r2 (ppI rI)))).lo) (c6 : 1 ≤ (r2 (Iv.scale 1 2 (tI rI))).lo) (c7 : 1 ≤ (Iv.scale 1 2 (tI rI)).lo)
    (c8 : (Iv.mul (Iv.scale 2 1 rI) M).hi ≤ (dI rI).lo) :
    Price r C (h ^ 2) 0.05 ((prI rI M CI : ℕ) / 10 ^ 12) := by
  have t := tI_mem h0 h1 mr
  have g := gI_mem h0 h1 mr
  have dd := dI_mem h0 h1 mr
  have t1 : 0 < 1 - r := by linarith
  have k1 : 0 < k0 := pos_of_ble K1_mem (by decide +kernel)
  have p := scale' 1 2 two_pos t (y := (1 - r) / 2) (by push_cast; ring)
  have p2 : Mem (((1 - r) / 2) ^ 2) (r2 (Iv.scale 1 2 (tI rI))) := by rw [sq]; exact mul_mem p p
  have mz := div_mem (scale' 11 40 (by norm_num) K1_mem (y := (1 / 4 + 0.05 / 2) * k0) (by push_cast; ring)) g c1
  -- the denominator F
  have hu : ust r (h ^ 2) = h ^ 2 := by
    have := le_of_ble (mul_mem (scale' 2 1 one_pos mr (y := 2 * r) (by push_cast; ring)) mM) dd c8
    exact min_eq_left (by rw [le_div_iff₀ (by linarith)]; linarith)
  have mF : Mem (Fst r (h ^ 2)) (FI rI M) := by
    have := mul_mem (sub_mem one_mem mM (by linarith)) (add_mem one_mem (mul_mem (div_mem mr t c2) mM))
    rwa [show (1 - h ^ 2) * (1 + r / (1 - r) * h ^ 2) = Fst r (h ^ 2) by rw [Fst, hu]; ring] at this
  have mv := div_mem mr (mul_mem (scale' 4 1 one_pos g rfl) (mul_mem dd mF)) c4
  rw [show r / (((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * gg r 0.05 * ((2 * r - 1) * Fst r (h ^ 2))) = r / (4 * gg r 0.05 * (2 * r - 1) * Fst r (h ^ 2)) by push_cast; ring] at mv
  -- U0
  have mp : Mem (max 0 ((1 - r) / 2 - 1 / 6)) (ppI rI) := sub_max p (rat' 1 6 (by norm_num) (by push_cast; ring))
  have mp2 : Mem (max 0 ((1 - r) / 2 - 1 / 6) ^ 2) (r2 (ppI rI)) := by rw [sq]; exact mul_mem mp mp
  have b1 : max 0 ((1 - r) / 2 - 1 / 6) ≤ 1 / 30 := max_le (by norm_num) (by linarith)
  have b0 : 0 ≤ max 0 ((1 - r) / 2 - 1 / 6) := le_max_left _ _
  have b2 : max 0 ((1 - r) / 2 - 1 / 6) ^ 2 ≤ 1 / 900 := (pow_le_pow_left₀ b0 b1 2).trans (by norm_num)
  have mU : Mem (U0 r) (UI rI) := by
    have m1 := sub_mem one_mem (scale' 15 1 one_pos mp2 rfl) (by push_cast; linarith)
    have m2 := div_mem (rat' 1 2 two_pos rfl) m1 c5
    have e : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / (1 - ((15 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * max 0 ((1 - r) / 2 - 1 / 6) ^ 2) = 1 / (2 * (1 - 15 * max 0 ((1 - r) / 2 - 1 / 6) ^ 2)) := by
      push_cast; rw [div_div, div_one]
    rw [e] at m2
    refine mul_mem K1_mem (sub_mem one_mem m2 ?_)
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  -- u0
  have mu : Mem (u0 r (h ^ 2)) (u0I rI M) := by
    have m1 := div_mem (scale' 1 24 (by norm_num) (mul_mem K1_mem (sub_mem one_mem (scale' 3 2 two_pos t rfl) (by push_cast; linarith))) rfl) p c7
    have m2 := div_mem (scale' 21 10000 (by norm_num) (mul_mem K1_mem mM) rfl) p2 c6
    have m3 := sub_max m1 m2
    have e : k0 / ((1 - r) / 2) * ((1 - 3 * ((1 - r) / 2)) / 24 - 0.0021 * h ^ 2 / ((1 - r) / 2)) =
        ((1 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) * (k0 * (1 - ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (1 - r))) / ((1 - r) / 2) -
          ((21 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) * (k0 * h ^ 2) / ((1 - r) / 2) ^ 2 := by push_cast; field_simp; ring
    rwa [← e] at m3
  have mw := add_mem mC (div_mem t mr c3)
  have mwu := mul_mem mw mu
  intro u hu'
  -- the rational numbers behind the bound
  have T : (0 : ℝ) < 10 ^ 12 := by positivity
  set z' : ℝ := ((zI rI).lo : ℝ) / 10 ^ 12
  set v' : ℝ := ((vI rI M).lo : ℝ) / 10 ^ 12
  set U' : ℝ := ((UI rI).lo : ℝ) / 10 ^ 12
  set w' : ℝ := ((wwI rI CI).hi : ℝ) / 10 ^ 12
  set y' : ℝ := ((u0I rI M).lo : ℝ) / 10 ^ 12
  set s' : ℝ := ((s1 rI M CI : ℕ) : ℝ) / 10 ^ 12 with hs'
  have hz : z' ≤ (1 / 4 + 0.05 / 2) * k0 / gg r 0.05 := by rw [div_le_iff₀ T]; exact mz.1
  have hv : v' ≤ r / (4 * gg r 0.05 * (2 * r - 1) * Fst r (h ^ 2)) := by rw [div_le_iff₀ T]; exact mv.1
  have hU : U' ≤ U0 r := by rw [div_le_iff₀ T]; exact mU.1
  have hw : C + (1 - r) / r ≤ w' := by rw [le_div_iff₀ T]; exact mw.2
  have hy : y' ≤ u0 r (h ^ 2) := by rw [div_le_iff₀ T]; exact mu.1
  have y0 : 0 ≤ y' := by positivity
  have s0 : 0 ≤ s' := by positivity
  have w0 : 0 < C + (1 - r) / r := by have := nonneg mC; positivity
  have w1 : 0 < w' := w0.trans_le hw
  have key : 2 * v' * s' * w' ≤ z' := by
    have a : s1 rI M CI * (2 * ((vI rI M).lo * (wwI rI CI).hi)) ≤ (zI rI).lo * (D * D) :=
      (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    have b : ((s1 rI M CI : ℕ) : ℝ) * (2 * ((vI rI M).lo * (wwI rI CI).hi)) ≤ (zI rI).lo * (10 ^ 12 * 10 ^ 12) := by rw [← Dr]; exact_mod_cast a
    rw [show 2 * v' * s' * w' = ((s1 rI M CI : ℕ) : ℝ) * (2 * ((vI rI M).lo * (wwI rI CI).hi)) / (10 ^ 12 * 10 ^ 12) / 10 ^ 12 by simp only [v', s', w']; ring]
    refine div_le_div_of_nonneg_right ?_ T.le
    rw [div_le_iff₀ (by positivity)]; exact b
  refine le_trans ?_ (price_tangent hz hv (by positivity) hU hw y0 (hy.trans hu') s0 key)
  have c1 : (((prI rI M CI : ℕ)) : ℝ) ≤ (zI rI).lo * (u0I rI M).lo / 10 ^ 12 +
      (vI rI M).lo * ((s1 rI M CI : ℕ) * ((2 * d0 rI M CI - s1 rI M CI : ℕ) : ℝ)) / (10 ^ 12 * 10 ^ 12) := by
    change ((Nat.div ((zI rI).lo * (u0I rI M).lo) D + Nat.div ((vI rI M).lo * (s1 rI M CI * (2 * d0 rI M CI - s1 rI M CI))) (D * D) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    refine add_le_add ((div_lo _ _).trans_eq ?_) ((div_lo _ _).trans_eq ?_) <;> push_cast <;> rw [Dr]
  have sd : s1 rI M CI ≤ d0 rI M CI := Nat.min_le_left _ _
  have c2 : (((2 * d0 rI M CI - s1 rI M CI : ℕ)) : ℝ) = 2 * (d0 rI M CI : ℕ) - (s1 rI M CI : ℕ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c2] at c1
  have c3 : s' * ((d0 rI M CI : ℕ) / 10 ^ 12) ≤ s' * (U' - w' * y') := by
    by_cases hd : d0 rI M CI = 0
    · have : s1 rI M CI = 0 := by omega
      simp [hs', this]
    · refine mul_le_mul_of_nonneg_left ?_ s0
      have hd1 : (Iv.mul (wwI rI CI) (u0I rI M)).hi ≤ (UI rI).lo := by
        by_contra hc
        exact hd (Nat.sub_eq_zero_of_le (by omega))
      have e : ((d0 rI M CI : ℕ) : ℝ) = (UI rI).lo - (Iv.mul (wwI rI CI) (u0I rI M)).hi := Nat.cast_sub hd1
      have f : ((wwI rI CI).hi : ℝ) * (u0I rI M).lo / 10 ^ 12 ≤ (Iv.mul (wwI rI CI) (u0I rI M)).hi := by
        refine le_trans ?_ (div_hi _ (by norm_num [D]))
        change _ ≤ (((wwI rI CI).hi * (u0I rI M).hi : ℕ) : ℝ) / _
        rw [Dr]; push_cast
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) T.le
        exact mu.1.trans mu.2
      rw [e, show w' * y' = ((wwI rI CI).hi : ℝ) * (u0I rI M).lo / 10 ^ 12 / 10 ^ 12 by simp only [w', y']; ring, sub_div]
      exact sub_le_sub_left (div_le_div_of_nonneg_right f T.le) _
  have v0 : 0 ≤ v' := by positivity
  have c4 := mul_le_mul_of_nonneg_left c3 (mul_nonneg two_pos.le v0)
  have c5 := div_le_div_of_nonneg_right c1 T.le
  refine c5.trans ?_
  rw [show ((zI rI).lo * (u0I rI M).lo / 10 ^ 12 + (vI rI M).lo * ((s1 rI M CI : ℕ) * (2 * (d0 rI M CI : ℕ) - (s1 rI M CI : ℕ))) / (10 ^ 12 * 10 ^ 12)) / 10 ^ 12 =
    z' * y' + v' * s' * (2 * ((d0 rI M CI : ℕ) / 10 ^ 12) - s') by simp only [v', s', z', y']; ring]
  linear_combination c4

/-- Everything `Fifteen` needs, and the bound it gives. -/
theorem test_sound (h0 : 3 / 5 ≤ r) (h1 : r ≤ 9 / 10) (mr : Mem r rI) (mE : Mem (EE r) E) (mG : Mem (Gam r) Γ) (ms : Mem √(1 - r ^ 2) s)
    (mC : Mem C CI) (mM : Mem (h ^ 2) M) (hM : h ^ 2 ≤ 1) (mR : Mem R RI) (mX : Mem Xi XI) (me : Mem e eI) (md : Mem d dI')
    (hE : 2 / π ≤ EE r) (H : test rI E Γ s CI M RI XI eI dI' = true) :
    ∃ P, Price r C (h ^ 2) 0.05 P ∧ 0 < stA r ∧ stB r < stL r * r ^ 2 ∧ 2 * stL r / r < 5 * k0 * (stA r + stB r - 25 * stB r / 3) ∧
      0 < P - stB r * e ^ 2 / (1 - stB r / (stL r * r ^ 2)) - stL r / r * (R + 2 * k0 * sig r * Xi) ∧
      SS r - 0.55 * (2 / 3 - 2 / π) / (4 * gg r 0.05) - stA r / 2 * (EE r - 2 / π) + stB r * (2 / π) / 6 + 4 * stB r * k0 * (5 + 1 / 5) * exp (-(25 / 2)) ≤
        d * (P - stB r * e ^ 2 / (1 - stB r / (stL r * r ^ 2)) - stL r / r * (R + 2 * k0 * sig r * Xi)) := by
  simp only [test, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩, a16⟩, a17⟩, a18⟩, a19⟩ := H
  have r0 : 0 < r := by linarith
  have rr := r2_mem' h0 h1 mr
  have g := gI_mem h0 h1 mr
  have dd := dI_mem h0 h1 mr
  have ma := aI_mem h0 h1 mr a1
  have mb := bI_mem h0 h1 mr a2
  have mab := add_mem ma mb
  have ml : Mem (stL r) (lI rI s) := scale' 1 2 two_pos (mul_mem ms mab) (by unfold stL; push_cast; ring)
  have mlr := mul_mem ml rr
  have lpos := pos_of_ble mlr a6
  have bl := lt_of_ble mb mlr a16
  have b0 := nonneg mb
  have spos : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith only [h0, h1])
  have mfee := div_mem (mul_mem mb (mul_mem me me)) (sub_mem one_mem (div_mem mb mlr a6) (by rw [sub_nonneg, div_le_one lpos]; exact bl.le)) a7
  have mch : Mem (stL r / r * (R + 2 * k0 * sig r * Xi)) (chI rI s RI XI) := by
    have := mul_mem mab (add_mem (scale' 1 2 two_pos (div_mem (mul_mem ms mR) mr a8) rfl) (mul_mem K1_mem mX))
    rwa [show (stA r + stB r) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (√(1 - r ^ 2) * R / r) + k0 * Xi) = stL r / r * (R + 2 * k0 * sig r * Xi) by
      unfold stL sig; push_cast; field_simp] at this
  have mf := add_mem mfee mch
  set P : ℝ := ((prI rI M CI : ℕ) : ℝ) / 10 ^ 12
  have hP := price_mem h0 h1 mr mC mM hM a4 a5 a8 a9 a10 a11 a12 a15
  have T : (0 : ℝ) < 10 ^ 12 := by positivity
  rw [← sq e] at mf mfee
  refine ⟨P, hP, pos_of_ble ma a13, bl, ?_, ?_, ?_⟩
  · have h := lt_of_ble (add_mem (div_mem (mul_mem ms mab) mr a8) (scale' 125 3 (by norm_num) (mul_mem K1_mem mb) rfl)) (scale' 5 1 one_pos (mul_mem K1_mem mab) rfl) a17
    push_cast at h
    rw [show 2 * stL r / r = √(1 - r ^ 2) * (stA r + stB r) / r by unfold stL; ring]
    linarith
  · have : (((Iv.add (feeI rI s eI) (chI rI s RI XI)).hi + 1 : ℕ) : ℝ) ≤ (prI rI M CI : ℕ) := by exact_mod_cast a18
    push_cast at this
    have h2 : _ ≤ (((Iv.add (feeI rI s eI) (chI rI s RI XI)).hi : ℕ) : ℝ) := mf.2
    have : stB r * e ^ 2 / (1 - stB r / (stL r * r ^ 2)) + stL r / r * (R + 2 * k0 * sig r * Xi) < P := by rw [lt_div_iff₀ T]; linarith
    linarith
  · have t1 : 0 < 2 * r - 1 := by linarith
    have mS : Mem (max 0 (EE r / 2 + 1 / 3 - Gam r) / (2 * r - 1)) (Iv.div (Iv.sub (Iv.add (Iv.scale 1 2 E) (rat 1 3)) Γ) (dI rI)) :=
      div_mem (sub_max (add_mem (scale' 1 2 two_pos mE (by push_cast; ring)) (rat' 1 3 (by norm_num) (by push_cast; ring))) mG) dd a3
    have hS : SS r ≤ max 0 (EE r / 2 + 1 / 3 - Gam r) / (2 * r - 1) := by
      rw [show SS r = (EE r / 2 + 1 / 3 - Gam r) / (2 * r - 1) by unfold SS; field_simp; ring]
      exact div_le_div_of_nonneg_right (le_max_right _ _) t1.le
    have mup := add_mem mS (mul_mem mb (add_mem (scale' 1 6 (by norm_num) K2_mem (y := 2 / π / 6) (by push_cast; ring)) C5_mem))
    have k23 : (2 / π : ℝ) ≤ 2 / 3 := le_of_ble K2_mem (rat' 2 3 (by norm_num) (by push_cast; ring)) (by decide +kernel)
    have mdn := add_mem (div_mem (scale' 11 80 (by norm_num) (sub_mem (rat' 2 3 (by norm_num) (y := 2 / 3) (by push_cast; ring)) K2_mem (by linarith)) rfl) g a4)
      (scale' 1 2 two_pos (mul_mem ma (sub_mem mE K2_mem (by linarith))) rfl)
    have mL := add_mem mup (mul_mem md mf)
    have hh := (Nat.cast_le (α := ℝ)).2 a19
    have q := div_lo (dI'.lo * prI rI M CI) D
    rw [Dr] at q
    have q2 : ((dI'.lo * prI rI M CI : ℕ) : ℝ) / 10 ^ 12 ≤ d * P * 10 ^ 12 := by
      rw [div_le_iff₀ T, show d * P * 10 ^ 12 * 10 ^ 12 = d * 10 ^ 12 * (prI rI M CI : ℕ) by simp only [P]; field_simp]
      push_cast; exact mul_le_mul_of_nonneg_right md.1 (Nat.cast_nonneg _)
    change _ ≤ (((dnI rI E).lo + Nat.div (dI'.lo * prI rI M CI) D : ℕ) : ℝ) at hh
    rw [Nat.cast_add] at hh
    have h3 := mL.2.trans (hh.trans (add_le_add mdn.1 (q.trans q2)))
    push_cast at h3
    have h4 : (0.55 * (2 / 3 - 2 / π) / (4 * gg r 0.05) : ℝ) = 11 / 80 * (2 / 3 - 2 / π) / gg r 0.05 := by rw [← div_div]; ring
    have h5 := le_of_mul_le_mul_right (h3.trans_eq (add_mul _ _ _).symm) T
    rw [h4]; linear_combination h5 + hS

end Every.Band.Fix
