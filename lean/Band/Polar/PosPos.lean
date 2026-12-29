import Band.Polar.PosDef
import Band.Polar.PosTab

/-! # The positive factor for `a ≥ 0`, from the table -/
noncomputable section
namespace Band
open Real PosTab
variable {r a T d : ℝ}

/-- A band of `r` with its `d`. -/
def Row (R d : ℚ) : Prop := (R,d) ∈ rows

lemma cell_ex {n : ℕ} (hn : 0 < n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ i < n, (i:ℝ)/n ≤ x ∧ x ≤ ((i:ℝ)+1)/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases h1.eq_or_lt with rfl|h
  · refine ⟨n-1,by omega,?_,?_⟩ <;> rw [Nat.cast_sub hn] <;> field_simp <;> simp
  · refine ⟨⌊x*n⌋₊,(Nat.floor_lt (by positivity)).mpr (by nlinarith),?_,?_⟩
    · rw [div_le_iff₀ hn']; exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hn']; exact (Nat.lt_floor_add_one _).le

lemma cell_a {n : ℕ} (hn : 0 < n) {W : ℝ} (hW : 0 < W) (h0 : 0 ≤ a) (h1 : a ≤ W) :
    ∃ i < n, W*((i:ℝ)/n) ≤ a ∧ a ≤ W*(((i:ℝ)+1)/n) := by
  obtain ⟨i,hi,k1,k2⟩ := cell_ex hn (div_nonneg h0 hW.le) ((div_le_one hW).mpr h1)
  exact ⟨i,hi,by rw [le_div_iff₀ hW] at k1; linarith,by rw [div_le_iff₀ hW] at k2; linarith⟩

lemma row_mem {R d : ℚ} (h : Row R d) : (R = 71/100 ∧ d = 1/100) ∨ (R = 4/5 ∧ d = 1/50) ∨ (R = 9/10 ∧ d = 1/20) := by
  simpa [Row,rows] using h

set_option linter.unusedSectionVars false
section cell
variable {R a0 a1 : ℝ} (h0 : 0 < r) (hr : r ≤ R) (hR : R ≤ 0.9) (b0 : 0 ≤ a0) (h1 : a0 ≤ a) (h2 : a ≤ a1) (h3 : a ≤ r^2)
include h0 hr hR b0 h1 h2 h3

lemma Ee_cell : Ee r a ≤ EE (R^2) a0 := by
  have : r^2 ≤ R^2 := pow_le_pow_left₀ h0.le hr 2
  have : R^2 ≤ 0.81 := by nlinarith
  unfold Ee EE
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by linarith)

lemma pp_cell : pp r a ≤ PP (R^2) a0 a1 := by
  have := Ee_cell h0 hr hR b0 h1 h2 h3
  have := pow_le_pow_left₀ (b0.trans h1) h2 2
  unfold pp PP; linarith

lemma Ww_cell : max (Ww r a) 0 ≤ max (WW (R^2) a0) 0 := by
  have e := Ee_cell h0 hr hR b0 h1 h2 h3
  have e0 := Ee_nonneg (a := a) h0 (by linarith)
  have k1 : r^2 ≤ R^2 := pow_le_pow_left₀ h0.le hr 2
  have k2 : R^2 ≤ 0.81 := by nlinarith
  have q : (r^2-(7-6*r^2)*a)/(1-r^2) ≤ (R^2-(7-6*R^2)*a0)/(1-R^2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have a := mul_nonneg (sub_nonneg.mpr k1) (show 0 ≤ 1-a by linarith)
    have b := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 7-6*R^2 by linarith)) (show 0 ≤ 1-r^2 by linarith)
    linarith
  rcases le_total ((r^2-(7-6*r^2)*a)/(1-r^2)) 0 with h|h
  · have : Ww r a ≤ 0 := by unfold Ww; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    rw [max_eq_right this]; exact le_max_right _ _
  · refine max_le_max ?_ le_rfl
    unfold Ww WW
    exact mul_le_mul (by linarith) q h (by linarith)
end cell

lemma pp_nonneg (h0 : 0 < r) (h1 : r < 1) : 0 ≤ pp r a := by
  have := Ee_nonneg (a := a) h0 h1; unfold pp; positivity

theorem pos_up {R d : ℚ} (hd : Row R d) (h0 : 0 < r) (hr : r ≤ R) (a0 : 0 ≤ a) (ha : a ≤ r^2) (hT : 0 ≤ T) :
    exp (a*T)*gg r a T ≤ 1-pp r a*T^2+(d+vv r a)*T^3*exp (T^2/2) := by
  have hR : (R:ℝ) ≤ 0.9 ∧ (0:ℝ) < d ∧ (0:ℝ) < R := by
    rcases row_mem hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have hW : r^2 ≤ (R:ℝ)^2 := pow_le_pow_left₀ h0.le hr 2
  obtain ⟨i,hi,c1,c2⟩ := cell_a (n := 64) (by norm_num) (W := (R:ℝ)^2) (pow_pos hR.2.2 2) a0 (ha.trans hW)
  have tab := List.all_eq_true.mp okUp_all _ hd
  have tab2 := List.all_eq_true.mp tab i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at tab2
  obtain ⟨t1,t2⟩ := tab2
  have t1' : (0:ℝ) ≤ PosTab.up ((R:ℝ)^2) d ((R:ℝ)^2*(i/64)) ((R:ℝ)^2*((i+1)/64)) 0 := by
    have := (Rat.cast_nonneg (K := ℝ)).mpr t1
    unfold PosTab.up PP EE at this ⊢; push_cast at this; exact this
  have t2' : (0:ℝ) ≤ PosTab.up ((R:ℝ)^2) d ((R:ℝ)^2*(i/64)) ((R:ℝ)^2*((i+1)/64)) (max (WW ((R:ℝ)^2) ((R:ℝ)^2*(i/64))) 0) := by
    have := (Rat.cast_nonneg (K := ℝ)).mpr t2
    unfold PosTab.up PP WW EE at this ⊢; push_cast at this; exact this
  have b0 : 0 ≤ (R:ℝ)^2*((i:ℝ)/64) := by positivity
  push_cast at c1 c2
  have P := pp_cell h0 hr hR.1 b0 c1 c2 ha
  have V := Ww_cell h0 hr hR.1 b0 c1 c2 ha
  have tV : (0:ℝ) ≤ PosTab.up ((R:ℝ)^2) d ((R:ℝ)^2*(i/64)) ((R:ℝ)^2*((i+1)/64)) (max (WW ((R:ℝ)^2) ((R:ℝ)^2*(i/64))) 0) := t2'
  clear t1' t1 t2 tab
  have P0 := pp_nonneg (a := a) h0 (by linarith : r < 1)
  have hv : vv r a = max (Ww r a) 0 := by unfold vv; rw [max_eq_right (by linarith : -a ≤ 0)]; ring
  have hl := le_max_left (Ww r a) 0
  have hl0 := le_max_right (Ww r a) 0
  have up := gg_up (T := T) h0 (hr.trans hR.1) (by linarith) ha hT
  rw [hv]
  generalize max (Ww r a) 0 = v0 at *
  generalize max (WW ((R:ℝ)^2) ((R:ℝ)^2*(i/64))) 0 = V1 at *
  generalize (R:ℝ)^2*((i:ℝ)/64) = x0 at *
  generalize (R:ℝ)^2*(((i:ℝ)+1)/64) = x1 at *
  unfold PosTab.up at tV
  generalize PP ((R:ℝ)^2) x0 x1 = P1 at *
  generalize pp r a = p at *
  have d0 := hR.2.1
  have hx : 0 ≤ a*T := by positivity
  set k := a*(d+v0)+p*a^2/2+1/4000 with hk
  have k0 : 0 ≤ k := by positivity
  have P1' := P0.trans P
  have x1' := a0.trans c2
  have k1 : k ≤ x1*(d+V1)+P1*x1^2/2+1/4000 := by rw [hk]; gcongr
  have k2 : k^2 ≤ 2*d*(d+8*a^3/45) := by
    have := pow_le_pow_left₀ k0 k1 2
    have : 2*d*(d+8*x0^3/45) ≤ 2*(d:ℝ)*(d+8*a^3/45) := by gcongr
    linarith
  have quad : 0 ≤ (d+8*a^3/45)-k*T+d*T^2/2 := by
    have : 0 ≤ 2*d*((d+8*a^3/45)-k*T+d*T^2/2) := by linarith [sq_nonneg (d*T-k)]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have E2 := add_one_le_exp (T^2/2-a*T)
  have L3 := sin_free hx
  have ev : exp (a*T)*exp (-(a*T)) = 1 := by rw [← exp_add]; simp
  have e3 : exp (T^2/2-a*T) = exp (T^2/2)*exp (-(a*T)) := by rw [← exp_add]; ring_nf
  rw [e3] at E2
  have main : gg r a T ≤ exp (-(a*T))*(1-p*T^2+(d+v0)*T^3*exp (T^2/2)) := by
    refine up.trans ?_
    have m1 := mul_le_mul_of_nonneg_left L3.2 (show 0 ≤ p*T^2 by positivity)
    have m2 := mul_le_mul_of_nonneg_left E2 (show 0 ≤ (d+v0)*T^3 by positivity)
    have m3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ T^3 by positivity)
    have m4 := mul_nonneg (show 0 ≤ T^3 by positivity) quad
    have m5 : 0 ≤ v0*T^5 := by positivity
    rw [hk] at m4
    linarith [L3.1]
  have M := mul_le_mul_of_nonneg_left main (exp_pos (a*T)).le
  rwa [← mul_assoc,ev,one_mul] at M
where
  sin_free {x : ℝ} (hx : 0 ≤ x) : 1-x+x^2/2-x^3/6 ≤ exp (-x) ∧ exp (-x) ≤ 1-x+x^2/2 := by
    have de (x : ℝ) : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x :=
      ((hasDerivAt_neg x).exp).congr_deriv (by ring)
    have h1 := chain (F := fun x => exp (-x)-(1-x)) (G := fun x => 1-exp (-x)) (fun x =>
      ((de x).sub ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))).congr_deriv (by ring)) (by simp)
      (fun x hx => by linarith [exp_le_one_iff.mpr (by linarith : -x ≤ 0)])
    have h2 := chain (F := fun x => (1-x+x^2/2)-exp (-x)) (G := fun x => exp (-x)-(1-x)) (fun x =>
      ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).add (dpow 1 2 x)).sub (de x)).congr_deriv
      (by push_cast; ring)) (by simp) h1
    have h3 := chain (F := fun x => exp (-x)-(1-x+x^2/2-x^3/6)) (G := fun x => (1-x+x^2/2)-exp (-x)) (fun x =>
      ((de x).sub ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).add (dpow 1 2 x)).sub
      (dpow 2 6 x))).congr_deriv (by push_cast; ring)) (by simp) h2
    exact ⟨by linarith [h3 x hx],by linarith [h2 x hx]⟩

end Band
