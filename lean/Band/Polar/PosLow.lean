import Band.Polar.PosPos

/-! # The other sign of the positive factor for `a ≥ 0`, from the tables `okLow` (`T ≤ 3`) and `okFar` -/
noncomputable section
namespace Band
open Real PosTab
variable {r a T d : ℝ}

lemma phi_mono {x y : ℝ} (h : x ≤ y) : x-x^2/9+2*x^3/405 ≤ y-y^2/9+2*y^3/405 := by
  have : 0 ≤ (y-x)*(1-(x+y)/9+2*(x^2+x*y+y^2)/405) := by
    refine mul_nonneg (sub_nonneg.mpr h) ?_
    nlinarith [sq_nonneg (x-y),sq_nonneg (x+y-15)]
  linarith

lemma low_poly {c b T : ℝ} (hb : 2/3*c ≤ b) (hc : 0 ≤ c) (hb1 : b ≤ 0.81) (hT : 0 ≤ T) (hT3 : T ≤ 3) :
    c*T*(1-b*T/6+(b*T)^2/90) ≤ c*T-(c*T)^2/9+2*(c*T)^3/405 := by
  have h1 : 2/3*(c*T) ≤ b*T := by linarith [mul_le_mul_of_nonneg_right hb hT]
  have h2 : b*T ≤ 2.43 := by nlinarith
  have h0 : 0 ≤ c*T := by positivity
  have : 0 ≤ (b*T-2/3*(c*T))*(1/6-(b*T+2/3*(c*T))/90) := mul_nonneg (by linarith) (by linarith)
  have := mul_nonneg h0 this
  linarith

lemma exp_inv_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ ((1+y/64)^64)⁻¹ := by
  rw [exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have := pow_le_pow_left₀ (by positivity) (add_one_le_exp (y/64)) 64
  rw [← exp_natCast_mul,add_comm (y/64),show ((64:ℕ):ℝ)*(y/64) = y by push_cast; ring] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem pos_low {R d : ℚ} (hd : Row R d) (h : 1/2 ≤ r) (hr : r ≤ R) (a0 : 0 ≤ a) (ha : a ≤ r^2) (hT : 0 ≤ T)
    (hg : gg r a T < 0) :
    exp (a*T)*-gg r a T ≤ 1-pp r a*T^2+(d+vv r a)*T^3*exp (T^2/2) := by
  have hR : (R:ℝ) ≤ 0.9 ∧ (0:ℝ) < d ∧ (0:ℝ) < R := by
    rcases row_mem hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have h0 : 0 < r := by linarith
  have h1 : r ≤ 0.9 := hr.trans hR.1
  have hW : r^2 ≤ (R:ℝ)^2 := pow_le_pow_left₀ h0.le hr 2
  have hW1 : (R:ℝ)^2 ≤ 0.81 := by nlinarith [hR.1,hR.2.2]
  obtain ⟨i,hi,c1,c2⟩ := cell_a (n := 16) (by norm_num) (W := (R:ℝ)^2) (pow_pos hR.2.2 2) a0 (ha.trans hW)
  have b0 : 0 ≤ (R:ℝ)^2*((i:ℝ)/16) := by positivity
  push_cast at c1 c2
  have P := pp_cell h0 hr hR.1 b0 c1 c2 ha
  have P0 := pp_nonneg (a := a) h0 (by linarith : r < 1)
  have V0 : 0 ≤ vv r a := by unfold vv; positivity
  obtain ⟨l1,l3⟩ := gg_low (a := a) h0 h1 (by linarith) hT
  have hc : 0 ≤ (r+a)/2 := by linarith
  have cR : (r+a)/2 ≤ (R+(R:ℝ)^2*((i+1)/16))/2 := by linarith
  have T1 : 1 ≤ T := by
    by_contra hlt
    have : (r+a)/2*T ≤ 1*1 := mul_le_mul (by nlinarith) (by linarith) hT zero_le_one
    linarith
  have drop : 1-pp r a*T^2+d*T^3*exp (T^2/2) ≤ 1-pp r a*T^2+(d+vv r a)*T^3*exp (T^2/2) := by
    have : 0 ≤ vv r a*T^3*exp (T^2/2) := by positivity
    linarith
  refine le_trans ?_ drop
  clear drop
  rcases le_total T 3 with T3|T3
  · obtain ⟨k,hk,u1,u2⟩ := cell_ex (n := 32) (by norm_num) (x := (T-1)/2) (by linarith) (by linarith)
    push_cast at u1 u2
    have hu1 : 1+2*(((k:ℝ)+1)/32) ≤ 3 := by
      have : (k:ℝ)+1 ≤ 32 := by exact_mod_cast hk
      linarith
    have hx1 : (R:ℝ)^2*(((i:ℝ)+1)/16) ≤ 1 := by
      have : (i:ℝ)+1 ≤ 16 := by exact_mod_cast hi
      nlinarith
    have ex := one_sub_div_pow_le_exp_neg (n := 64) (t := (R:ℝ)^2*(((i:ℝ)+1)/16)*(1+2*(((k:ℝ)+1)/32))) (by
      have := mul_le_mul hx1 hu1 (by positivity) zero_le_one
      push_cast; linarith)
    push_cast at ex
    have tab := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp okLow_all _ hd) i
      (List.mem_range.mpr hi)) k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at tab
    obtain ⟨t1,t2⟩ := tab
    have t1' := (Rat.cast_nonneg (K := ℝ)).mpr t1
    have t2' := (Rat.cast_nonneg (K := ℝ)).mpr t2
    clear t1 t2
    unfold low rhs PP EE at t1'
    unfold rhs PP EE at t2'
    push_cast at t1' t2'
    unfold PP EE at P
    generalize (1-(R:ℝ)^2*(((i:ℝ)+1)/16)*(1+2*(((k:ℝ)+1)/32))/64)^64 = e0 at *
    have p0' : 0 ≤ 1+2*((k:ℝ)/32) := by positivity
    have v1 : 1+2*((k:ℝ)/32) ≤ T := by linarith
    have v2 : T ≤ 1+2*(((k:ℝ)+1)/32) := by linarith
    generalize (R:ℝ)^2*((i:ℝ)/16) = x0 at *
    generalize (R:ℝ)^2*(((i:ℝ)+1)/16) = x1 at *
    generalize x1^2/3+((R:ℝ)^2-x0)^2/(6*(1-(R:ℝ)^2)) = P1 at *
    generalize 1+2*((k:ℝ)/32) = t at *
    generalize 1+2*(((k:ℝ)+1)/32) = u at *
    generalize pp r a = p at *
    have hb : 2/3*((r+a)/2) ≤ r*(r+a)/(1+r) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ r+a by linarith) (show 0 ≤ 2*r-1 by linarith)]
    have hb1 : r*(r+a)/(1+r) ≤ 0.81 := by
      rw [div_le_iff₀ (by linarith)]
      have : r*(r+a) ≤ r*(r+r^2) := by gcongr
      have := mul_le_mul_of_nonneg_right (show r^2 ≤ 0.81 by nlinarith) (show 0 ≤ 1+r by linarith)
      linarith
    have s1 := low_poly hb hc hb1 hT T3
    have x1' := a0.trans c2
    have s2 := phi_mono (mul_le_mul cR v2 hT (hc.trans cR))
    have E8 := sum_le_exp_of_nonneg (show 0 ≤ T^2/2 by positivity) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at E8
    have r1 : 1-P1*u^2+d*t^3*(1+t^2/2+t^4/8+t^6/48) ≤ 1-p*T^2+d*T^3*exp (T^2/2) := by
      have a1 : p*T^2 ≤ P1*u^2 := mul_le_mul P (pow_le_pow_left₀ hT v2 2) (by positivity) (P0.trans P)
      have a2 : 1+t^2/2+t^4/8+t^6/48 ≤ exp (T^2/2) := by
        have : 1+t^2/2+t^4/8+t^6/48 ≤ 1+T^2/2+T^4/8+T^6/48 := by gcongr
        linarith
      have a3 : d*t^3*(1+t^2/2+t^4/8+t^6/48) ≤ d*T^3*exp (T^2/2) := by
        have := hR.2.1.le
        gcongr
      linarith
    have ex2 : exp (-(x1*u)) ≤ exp (-(a*T)) := exp_le_exp.mpr (neg_le_neg (mul_le_mul c2 v2 hT x1'))
    have fin : -gg r a T ≤ exp (-(a*T))*(1-p*T^2+d*T^3*exp (T^2/2)) := by
      have := mul_le_mul (ex.trans ex2) r1 t2' (exp_pos _).le
      linarith
    have M := mul_le_mul_of_nonneg_left fin (exp_pos (a*T)).le
    rwa [← mul_assoc,show exp (a*T)*exp (-(a*T)) = 1 by rw [← exp_add]; simp,one_mul] at M
  · have x1u : (R:ℝ)^2*(((i:ℝ)+1)/16) ≤ 0.81 := by
      have : (i:ℝ)+1 ≤ 16 := by exact_mod_cast hi
      nlinarith
    have e1 := exp_inv_le (y := 9/2-3*((R:ℝ)^2*(((i:ℝ)+1)/16))) (by linarith)
    have e2 := exp_inv_le (y := 9/2) (by norm_num)
    have tab := List.all_eq_true.mp (List.all_eq_true.mp okFar_all _ hd) i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at tab
    have t := (Rat.cast_nonneg (K := ℝ)).mpr tab
    clear tab
    unfold far PP EE at t
    push_cast at t
    unfold PP EE at P
    generalize (R:ℝ)^2*((i:ℝ)/16) = x0 at *
    generalize (R:ℝ)^2*(((i:ℝ)+1)/16) = x1 at *
    generalize x1^2/3+((R:ℝ)^2-x0)^2/(6*(1-(R:ℝ)^2)) = P1 at *
    generalize pp r a = p at *
    generalize ((1+(9/2-3*x1)/64)^64)⁻¹ = q1 at *
    generalize ((1+(9/2:ℝ)/64)^64)⁻¹ = q2 at *
    set Y := exp (T^2/2) with hY
    have Y0 : 0 < Y := exp_pos _
    have f1 : exp (a*T) ≤ q1*Y := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right e1 Y0.le)
      rw [hY,← exp_add]; apply exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr T3) (show 0 ≤ (T+3)/2-a by nlinarith)]
    have f2 : 1 ≤ q2*Y := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right e2 Y0.le)
      rw [hY,← exp_add]; apply one_le_exp; nlinarith
    have q0 : 0 ≤ q1 := (exp_pos _).le.trans e1
    have q0' : 0 ≤ q2 := (exp_pos _).le.trans e2
    have T9 : 9*T ≤ T^3 := by nlinarith
    have T33 : 3*T^2 ≤ T^3 := by nlinarith [sq_nonneg T]
    have g1 : -gg r a T ≤ (R+x1)/2*(T^3/9) := by
      have := mul_le_mul cR (show T ≤ T^3/9 by linarith) hT (hc.trans cR)
      linarith
    have cR0 := hc.trans cR
    have g2 := mul_le_mul f1 g1 (by linarith) (by positivity)
    have g3 : p*T^2 ≤ P1*(T^3/3)*(q2*Y) := by
      have a1 := mul_le_mul P (show T^2 ≤ T^3/3 by linarith) (sq_nonneg T) (P0.trans P)
      have a2 : 0 ≤ P1*(T^3/3) := mul_nonneg (P0.trans P) (by positivity)
      linarith [mul_le_mul_of_nonneg_left f2 a2]
    have g4 := mul_nonneg t (show 0 ≤ T^3*Y by positivity)
    linarith
end Band
