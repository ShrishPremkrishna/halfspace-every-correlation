import Band.Polar.PosDef

/-! # The positive factor for `a ≤ 0`: no table is needed -/
noncomputable section
namespace Band
open Real
variable {r v T : ℝ}

lemma exp_two_sub {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x-2)*exp x+x+2 := by
  have h1 := chain (F := fun x => (x-1)*exp x+1) (G := fun x => x*exp x) (fun x =>
    ((((hasDerivAt_id' x).sub_const 1).mul (hasDerivAt_exp x)).add_const 1).congr_deriv (by ring))
    (by simp) (fun x hx => by positivity)
  exact chain (F := fun x => (x-2)*exp x+x+2) (G := fun x => (x-1)*exp x+1) (fun x =>
    (((((hasDerivAt_id' x).sub_const 2).mul (hasDerivAt_exp x)).add (hasDerivAt_id' x)).add_const
    2).congr_deriv (by ring)) (by simp) h1 x hx

lemma vv_neg (h0 : 0 < r) (h1 : r ≤ 0.9) (v0 : 0 ≤ v) :
    vv r (-v) = 8*v^3/45+Ww r (-v) ∧ pp r (-v)*v/2 ≤ vv r (-v) := by
  have hw : 0 < 1-r^2 := by nlinarith
  have hE := Ee_nonneg (a := -v) h0 (by linarith : r < 1)
  have hv : 0 ≤ (7-6*r^2)*v := mul_nonneg (by nlinarith) v0
  have hW : 0 ≤ Ww r (-v) := by
    unfold Ww
    have : 0 ≤ r^2-(7-6*r^2)*(-v) := by nlinarith [sq_nonneg r]
    positivity
  have e : vv r (-v) = 8*v^3/45+Ww r (-v) := by unfold vv; rw [neg_neg,max_eq_left v0,max_eq_left hW]
  refine ⟨e,?_⟩
  rw [e]; unfold pp Ww
  have k : v/2 ≤ 2/15*((r^2-(7-6*r^2)*(-v))/(1-r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hw]; nlinarith [mul_nonneg v0 (sq_nonneg r)]
  have := mul_le_mul_of_nonneg_left k hE
  have : 0 ≤ v^3 := by positivity
  linarith

lemma pp_le (h : 1/2 ≤ r) (h1 : r ≤ 0.9) (v0 : 0 ≤ v) : pp r (-v) ≤ 0.2+7.6*vv r (-v) := by
  have h0 : 0 < r := by linarith
  have hw : 0 < 1-r^2 := by nlinarith
  have hw' : 1/4 ≤ r^2 := by nlinarith
  have hE := Ee_nonneg (a := -v) h0 (by linarith : r < 1)
  rw [(vv_neg h0 h1 v0).1]
  have k1 : v^2/3 ≤ 0.01+7.6*(8*v^3/45) := by nlinarith [mul_nonneg v0 (sq_nonneg (v-0.165)),sq_nonneg (v-0.165)]
  have k2 : Ee r (-v) ≤ 0.19+7.6*Ww r (-v) := by
    have e : Ee r (-v)-7.6*Ww r (-v) =
        (r^2+v)^2*(1-r^2-7.6*2/15*(r^2+(7-6*r^2)*v))/(6*(1-r^2)^2) := by
      unfold Ww Ee; field_simp; ring
    suffices Ee r (-v)-7.6*Ww r (-v) ≤ 0.19 by linarith
    rw [e,div_le_iff₀ (by positivity)]
    have hv : v ≤ (7-6*r^2)*v := by nlinarith [mul_nonneg v0 hw.le]
    rcases le_total (1-r^2-7.6*2/15*(r^2+(7-6*r^2)*v)) 0 with h|h
    · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r^2+v)) h
      nlinarith [sq_nonneg (1-r^2)]
    · have h2 : r^2+v ≤ 1-r^2 := by linarith [sq_nonneg r]
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      have h4 := mul_le_mul h3 (show 1-r^2-7.6*2/15*(r^2+(7-6*r^2)*v) ≤ 1 by linarith [sq_nonneg r]) h
        (by positivity)
      nlinarith [sq_nonneg (1-r^2)]
  unfold pp; linarith

theorem pos_neg {d : ℝ} (hd : 0.01 ≤ d) (h : 1/2 ≤ r) (h1 : r ≤ 0.9) (v0 : 0 ≤ v) (hv : v ≤ r) (hT : 0 ≤ T) :
    exp (-v*T)*|gg r (-v) T| ≤ 1-pp r (-v)*T^2+(d+vv r (-v))*T^3*exp (T^2/2) := by
  have h0 : 0 < r := by linarith
  obtain ⟨eV,hV⟩ := vv_neg h0 h1 v0
  have hP : 0 ≤ pp r (-v) := by have := Ee_nonneg (a := -v) h0 (by linarith : r < 1); unfold pp; positivity
  have hP' := pp_le h h1 v0
  have up := gg_up (T := T) h0 h1 (neg_le_neg hv) (by nlinarith : -v ≤ r^2) hT
  have lo := (gg_low (T := T) (a := -v) h0 h1 (neg_le_neg hv) hT).1
  have hR : -8*(-v)^3/45+Ww r (-v) = vv r (-v) := by rw [eV]; ring
  rw [hR] at up
  generalize vv r (-v) = R at *
  generalize pp r (-v) = p at *
  have R0 : 0 ≤ R := le_trans (by positivity) hV
  have ev : exp (-v*T)*exp (v*T) = 1 := by rw [← exp_add]; simp
  have hx : 0 ≤ v*T := by positivity
  have E2 := add_one_le_exp (T^2/2)
  have main : gg r (-v) T ≤ exp (v*T)*(1-p*T^2+(d+R)*T^3*exp (T^2/2)) := by
    refine up.trans ?_
    have s1 := exp_two_sub hx
    have s3 : 1+v*T+(v*T)^2/2+(v*T)^3/6 ≤ exp (v*T) := by
      have := sum_le_exp_of_nonneg hx 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at this; linarith
    have s0 := add_one_le_exp (v*T)
    have t1 : p*T^2*(exp (v*T)-1-v*T) ≤ R*T^3*(exp (v*T)-1) := by
      have a1 := mul_le_mul_of_nonneg_right hV (show 0 ≤ T^3*(exp (v*T)-1) by
        have : 0 ≤ exp (v*T)-1 := by linarith
        positivity)
      have a2 := mul_nonneg (show 0 ≤ p*T^2/2 by positivity) s1
      linarith
    have t2 : 0.00025*T^4+(d-0.01)*T^3*exp (v*T)+R*T^3*exp (v*T) ≤
        exp (v*T)*((d+R)*T^3*exp (T^2/2)) := by
      have a1 : 0.00025*T^4 ≤ 0.01*T^3*exp (T^2/2)*exp (v*T) := by
        have b1 : 0.025*T ≤ exp (T^2/2)*exp (v*T) := by
          have := mul_le_mul E2 (show 1 ≤ exp (v*T) by linarith) zero_le_one (exp_pos _).le
          nlinarith [sq_nonneg (T-0.025)]
        have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 0.01*T^3 by positivity)
        linarith
      have a2 := mul_le_mul_of_nonneg_left (show 1 ≤ exp (T^2/2) by linarith [sq_nonneg T])
        (show 0 ≤ ((d-0.01)+R)*T^3*exp (v*T) by have := sub_nonneg.mpr hd; positivity)
      have : 0 ≤ T^3 := by positivity
      linarith
    have : 0 ≤ (d-0.01)*T^3*exp (v*T) := by have := sub_nonneg.mpr hd; positivity
    linarith
  have M := mul_le_mul_of_nonneg_left main (exp_pos (-v*T)).le
  rw [← mul_assoc,ev,one_mul] at M
  rcases le_or_gt 0 (gg r (-v) T) with g|g
  · rwa [abs_of_nonneg g]
  · rw [abs_of_neg g]
    have c0 : 1 < (r+-v)/2*T := by linarith
    have c1 : (r+-v)/2*T ≤ 0.45*T := by gcongr; linarith
    have T1 : 20/9 ≤ T := by linarith
    have e1 : exp (-v*T) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have l1 : exp (-v*T)*-gg r (-v) T ≤ 0.45*T-1 :=
      (mul_le_of_le_one_left (by linarith) e1).trans (by linarith)
    refine l1.trans ?_
    have d0 : 0 ≤ d := by linarith
    have l2 := mul_le_mul_of_nonneg_left E2 (show 0 ≤ (d+R)*T^3 by positivity)
    have l3 : 0.01*T^3*(T^2/2+1) ≤ d*T^3*(T^2/2+1) := by gcongr
    have l4 : 7.6*(R*T^2) ≤ R*T^3*(T^2/2+1) := by
      have : 7.6 ≤ T*(T^2/2+1) := by nlinarith [mul_self_nonneg (T-20/9)]
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ R*T^2 by positivity)
      linarith
    have l5 := mul_le_mul_of_nonneg_right hP' (sq_nonneg T)
    have l6 : 0 ≤ 2-0.45*T-0.2*T^2+0.01*T^3*(T^2/2+1) := by
      have T0 : 0 ≤ T := hT
      nlinarith [mul_nonneg hT (sq_nonneg (T^2-7.8)),mul_nonneg hT (sq_nonneg (T-2.8)),sq_nonneg (T-2.8)]
    linarith
end Band
