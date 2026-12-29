import Band.Polar.Cert.Pick

/-! # `Good` on a cell: the bound of `val` for every `B` up to the cap -/
noncomputable section
namespace Band.Cert
open Real

variable {l u c i s d100 : ℕ} {r q B D : ℝ}

lemma good_cell (hl : (l:ℝ)/1000 ≤ r) (hu : r ≤ (u:ℝ)/1000) (h5 : 1/2 ≤ r) (hu9 : u ≤ 900)
    (hq0 : 2*(i:ℝ)*128/(128*128+i*i) ≤ q) (hq1 : q ≤ 2*((i:ℝ)+1)*128/(128*128+(i+1)*(i+1))) (q0 : 0 < q) (q1 : q ≤ 1)
    (hB : 0 < B) (hc0 : 0 < c) (hc : c ≤ 3000) (hC : B ≤ (c:ℝ)/100000) (hs : c*(N*N) ≤ s*s*100000)
    (hD0 : 0 ≤ D) (hD : D ≤ √B*B) (ok : okU u c i = true) :
    Good r q B D ((d100:ℝ)/100) (q*B*((cellU l u c s d100 i : ℕ)/N)) := by
  obtain ⟨ok1,ok2,ok3⟩ := all_ok ok
  have u9 : (u:ℝ) ≤ 900 := by exact_mod_cast hu9
  have c0 : (0:ℝ) < c := Nat.cast_pos.mpr hc0
  have c3 : (c:ℝ) ≤ 3000 := by exact_mod_cast hc
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 0.9 := by linarith
  have y0 : 0 < r*q := by positivity
  have y1 : r*q ≤ 0.9 := by nlinarith
  have hz : 0 < 1-r*q := by linarith
  have hZ : 0 < 1+r*q := by linarith
  set C : ℝ := (c:ℝ)/100000 with hCd
  have C0 : 0 < C := by positivity
  have C3 : C ≤ 0.03 := by rw [hCd]; linarith
  -- the ingredients
  have R := r_up r0.le hu
  have W := w_up r0.le hu
  have W' := w_lo hl
  have Q := q_up q0.le hq1
  have Q' := q_lo hq0
  have Y : Up (r*q) (yU u i) := R.mul Q
  have Y' := y_lo hl Q'
  have P := P_up r0.le (by linarith) W W' Y Y'
  have V := V_up r0.le (by linarith) W' Y
  have H := H_up W Y
  have B' : Up B (cU c) := .rat hB.le (by exact_mod_cast hC)
  have δ := δ_up hB hC hD0 hD hs
  have dd : Up ((d100:ℝ)/100) (du (d100*N) 100) := .rat (by positivity) (by norm_num)
  have hy2 : r*q*(r*q) ≤ 1 := by nlinarith
  have σ : Up (1/(1-r*q*(r*q))) (du (N*N) (N-mu (yU u i) (yU u i))) :=
    inv_up (Lo.sub (by simp) (Y.mul Y) hy2) ok1
  have zL : Lo (1-r*q) (N-yU u i) := Lo.sub (by simp) Y (by linarith)
  have ZL : Lo (1+r*q) (N+yL l i) := by unfold Lo at *; push_cast; linarith
  have zU : Up (1-r*q) (N-yL l i) := ⟨hz.le,diff_up .one Y'⟩
  have ZU : Up (1+r*q) (N+yU u i) := Up.one.add Y
  have npos : 0 < N := by norm_num [N]
  have j : Up (1/(1+r*q)) (du (N*N) (N+yL l i)) := inv_up ZL (by omega)
  have I : Up (1/(1-r*q)) (du (N*N) (N-yU u i)) := inv_up zL (Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at ok2; norm_num [N] at ok2)
  have aU := a_lo h5 hu hu9 q0.le q1 Q
  have apos : 0 < 1-r^2-(r-r^2)*q := by nlinarith [mul_le_mul_of_nonneg_left q1 (show 0 ≤ r-r^2 by nlinarith)]
  have ia : Up (1/(1-r^2-(r-r^2)*q)) (du (N*N) (aL u i)) := inv_up aU (Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at ok3; norm_num [N] at ok3)
  -- the radius of the cut
  set T : ℝ := 1.4/(B*(1+r*q)) with hT
  set S : ℝ := 1.4/(C*(1+r*q)) with hS
  have T0 : 0 < T := by positivity
  have S0 : 0 < S := by positivity
  have ST : S ≤ T := by rw [hT,hS]; gcongr
  have SU : Up S (TU c (yL l i)) := T_up hc0 y0.le Y'
  have SL : Lo S (TL c (yU u i)) := T_lo hc0 Y
  have e : Up (exp (-(0.3848/C))) (eU c) := by
    refine exp_up ((div_lo _ _).trans (le_of_eq ?_)) (by positivity)
    rw [hCd]; push_cast; field_simp; norm_num
  have f2 : Up (exp (-(0.3848/B))*T^2) (mu (eU c) (mu (TU c (yL l i)) (TU c (yL l i)))) := by
    refine (e.mul (SU.mul SU)).mono (by positivity) ?_
    rw [← pow_two]; exact f_le hB hC hZ 2 (by push_cast; linarith)
  have f3 : Up (exp (-(0.3848/B))*T^3) (mu (mu (eU c) (mu (TU c (yL l i)) (TU c (yL l i)))) (TU c (yL l i))) := by
    refine ((e.mul (SU.mul SU)).mul SU).mono (by positivity) ?_
    rw [mul_assoc,show S*S*S = S^3 by ring]; exact f_le hB hC hZ 3 (by push_cast; linarith)
  have f4 : Up (exp (-(0.3848/B))*T^4) (mu (mu (mu (eU c) (mu (TU c (yL l i)) (TU c (yL l i)))) (TU c (yL l i))) (TU c (yL l i))) := by
    refine (((e.mul (SU.mul SU)).mul SU).mul SU).mono (by positivity) ?_
    rw [mul_assoc,mul_assoc,show S*S*(S*S) = S^4 by ring]; exact f_le hB hC hZ 4 (by push_cast; linarith)
  -- the tail of the products
  set a : ℝ := 1-r^2-(r-r^2)*q with ha
  have ea := exp_up (aU.mul SL apos.le) (by positivity)
  have aS : 1 ≤ a*S := by simpa using one_le_of (k := 1) aU SL apos.le (by simpa using ok3)
  have ea' : Up (exp (-(a*T))) (expU (aL u i*TL c (yU u i)/N)) :=
    ea.mono (exp_pos _).le (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ST apos.le)))
  have eB : Up (exp (-(a*T))/B) (du (100000*expU (aL u i*TL c (yU u i)/N)) c) := by
    have h : Up (100000*exp (-(a*S))/(c:ℝ)) (du (100000*expU (aL u i*TL c (yU u i)/N)) c) := (ea.nmul (by norm_num)).ndiv rfl
    refine h.mono (by positivity) ((g_le hB hC hZ aS).trans_eq ?_)
    generalize exp (-(a*S)) = E
    rw [hCd]; field_simp
  obtain ⟨τ,τ0,gτ,uτ⟩ := pickτ (i := i) (ε := exp (-(a*T))/B*(1/a)) r0 q0 T0
    (fun hi => by
      have h : 2/T*(exp (-(a*T))/B*(1/a)) = 10*(1+r*q)/7*exp (-(a*T))*(1/a) := by rw [hT]; field_simp; norm_num
      rw [h]
      exact (iq_up q0 hq0 hi).mul ((((ZU.nmul (k := 10) (by norm_num)).ndiv (k := 7) (by norm_num)).mul ea').mul ia))
    ((R.mul (eB.mul ia)).nmul (k := 2) (by norm_num))
  -- the tail of the reference
  set t : ℝ := (TL c (yU u i) : ℝ)/N with ht
  have tU : Up t (TL c (yU u i)) := .mk' (div_nonneg (Nat.cast_nonneg _) N0.le) le_rfl
  have tL : Lo t (TL c (yU u i)) := (div_mul_cancel₀ _ N0.ne').ge
  have tT : t ≤ T := ((div_le_iff₀ N0).mpr SL).trans ST
  have zt : 2 ≤ (1-r*q)*t := by exact_mod_cast one_le_of (k := 2) zL tL hz.le ok2
  have t0 : 0 < t := by
    rcases tU.nn.eq_or_lt with h|h
    · rw [← h] at zt; norm_num at zt
    · exact h
  have ez := exp_up (zL.mul tL hz.le) (by positivity)
  have E0 : Up (exp (-((1-r*q)*T))) (expU ((N-yU u i)*TL c (yU u i)/N)) :=
    ez.mono (exp_pos _).le (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left tT hz.le)))
  have E1 : Up (exp (-((1-r*q)*T))*T) (mu (expU ((N-yU u i)*TL c (yU u i)/N)) (TL c (yU u i))) := by
    refine (ez.mul tU).mono (by positivity) ?_
    have := pow_exp_anti (c := 1-r*q) (x0 := t) (x := T) 1 t0 (by push_cast; linarith) tT
    linarith
  have E2 : Up (exp (-((1-r*q)*T))*T^2) (mu (expU ((N-yU u i)*TL c (yU u i)/N)) (mu (TL c (yU u i)) (TL c (yU u i)))) := by
    refine (ez.mul (tU.mul tU)).mono (by positivity) ?_
    have := pow_exp_anti (c := 1-r*q) (x0 := t) (x := T) 2 t0 (by push_cast; linarith) tT
    linarith
  obtain ⟨dA,dB,dA0,dB0,gd,ud⟩ := pick (i := i) (α := exp (-((1-r*q)*T))*T*(1/(1-r*q))+exp (-((1-r*q)*T))*(1/(1-r*q)*(1/(1-r*q))))
    (β := exp (-((1-r*q)*T))*T^2*(1/(1-r*q))+2*(exp (-((1-r*q)*T))*T*(1/(1-r*q)*(1/(1-r*q))))+
          2*(exp (-((1-r*q)*T))*(1/(1-r*q)*(1/(1-r*q))*(1/(1-r*q))))) r0 q0
    (fun hi => (iq_up q0 hq0 hi).mul ((E1.mul I).add (E0.mul (I.mul I))))
    ((R.mul (((E2.mul I).add ((E1.mul (I.mul I)).nmul (k := 2) (by norm_num))).add
      ((E0.mul ((I.mul I).mul I)).nmul (k := 2) (by norm_num)))).nmul (k := 2) (by norm_num))
  -- the first error
  set κ : ℝ := Vq r q+(d100:ℝ)/100*(1-r*q)^3 with hκ
  have K : Up κ (VU (wL l) (yU u i)+mu (du (d100*N) 100) (cube (N-yL l i))) := V.add (dd.mul zU.cube)
  have Kz : Up (κ*(1/(1-r*q))^3) (mu (VU (wL l) (yU u i)) (cube (du (N*N) (N-yU u i)))+du (d100*N) 100) := by
    have h : κ*(1/(1-r*q))^3 = Vq r q*(1/(1-r*q))^3+(d100:ℝ)/100 := by rw [hκ]; field_simp
    rw [h]; exact (V.mul I.cube).add dd
  have K3 : Up (κ*(1/(1-r*q*(r*q)))^3) (mu (VU (wL l) (yU u i)) (cube (du (N*N) (N-mu (yU u i) (yU u i))))+
      mu (du (d100*N) 100) (cube (du (N*N) (N+yL l i)))) := by
    have h : κ*(1/(1-r*q*(r*q)))^3 = Vq r q*(1/(1-r*q*(r*q)))^3+(d100:ℝ)/100*(1/(1+r*q))^3 := by
      rw [hκ,show 1-r*q*(r*q) = (1-r*q)*(1+r*q) by ring]; field_simp
    rw [h]; exact (V.mul σ.cube).add (dd.mul j.cube)
  have m7 : Up (mR B 7) (mU c 8 105) := m_up 7 hB hC (by decide)
  have m8 : Up (mR B 8) (mU c 9 840) := m_up 8 hB hC (by decide)
  have m9 : Up (mR B 9) (mU c 10 7560) := m_up 9 hB hC (by decide)
  obtain ⟨cA,cB,cA0,cB0,gc,uc⟩ := pick (i := i) r0 q0 (fun hi => (iq_up q0 hq0 hi).mul (α_up K Kz m8 f3))
    ((R.mul (β_up K Kz I m9 f4)).nmul (k := 2) (by norm_num))
  have tot := (((((t1_up R P B' (Y.mul Y) σ).add (t2_up R δ K3 (br_up (Y.mul Y) B' (j.mul j)))).add (δ.mul uc)).add
    (t4_up R W B' (j.mul j) m7 f2)).add (t5_up R H δ B' ((j.mul j).mul j) m8 f3)).add uτ |>.add (P.mul ud)
  refine ⟨cA,cB,τ,dA,dB,cA0,cB0,τ0,dA0,dB0,gc,gd,gτ,?_⟩
  rw [← hT,val_eq q0 hB hz hZ]
  exact mul_le_mul_of_nonneg_left tot.le' (by positivity)
end Band.Cert
