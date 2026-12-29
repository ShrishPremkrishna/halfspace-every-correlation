import Below.Grid.Goal
import Below.Grid.GoalCover
import Below.Grid.Damped
import Below.Grid.Six
import Below.Price.Final
import Below.Copy.Final
import Below.Nine.Sparse
import Below.One.Join

/-! # From the parts and the tables to `One.GridTop` -/
namespace Every.Band.Grid
open Real Finset Noise Every.Erasure Every.Band.Dual.Cert Wide MeasureTheory
noncomputable section

theorem JJ_eq (N : ℕ) : One.JJ N = Copy.Jn N := by
  ext j; rw [Copy.mem_Jn, One.JJ, mem_filter, mem_range]; tauto
theorem bst_eq (q : ℝ) (N j : ℕ) : One.bst q N j = Copy.bst q N j := by
  unfold One.bst Copy.bst; rw [JJ_eq]; rfl
theorem Pn_eq {n : ℕ} (f : Cube n → ℝ) (N : ℕ) (θ : ℕ → ℝ) : One.Pn f N θ = Copy.Pn f N θ := by
  unfold One.Pn Copy.Pn; rw [JJ_eq]

theorem abs_le_EM {n : ℕ} {T : ℝ} (hT : 0 < T) (v : Fin n → ℝ) : (Ex fun x => |lin v x|) ≤ Copy.EM km T v := by
  refine le_trans (le_of_eq (Ex_congr fun x => ?_)) (Copy.EM_ge kmult hT v (f := fun x => if 0 ≤ lin v x then 1 else -1) fun x => ?_)
  · split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  · split_ifs <;> simp

theorem sign_abs (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num

/-- What `side` says. -/
structure Side (r : K.Row) : Prop where
  a0 : 0 < r.a
  b1 : r.b ≤ 1300
  R0 : 0 < r.R
  H0 : 0 < r.H
  H1 : r.H ≤ 1000
  ρ0 : 0 < r.ρ
  hH : r.H = 1000 ∨ K.le (Iv.sub (Iv.nat 1) (K.lop r.d)) (Iv.mul (K.sq r.Hv) (Iv.sub (Iv.nat 1) r.sb)) = true
  hM : r.M = 6 ∧ r.b ≤ 450 ∨ r.M = 5 ∧ r.b ≤ 1000 ∨ r.M = 4
theorem side_spec {r : K.Row} (h : r.side = true) : Side r := by
  unfold K.Row.side at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨a0, b1⟩, R0, H0, H1⟩, ⟨_, ρ0⟩, ⟨hH, _⟩, _, hM⟩ := h
  exact ⟨a0, b1, R0, H0, H1, ρ0, hH, hM⟩

theorem rows_R : ∀ r ∈ K.rows, r.R ≤ 1000 ∧ 0 < r.nx := by decide +kernel

theorem gridTop_of (Q : QuadSound) (P : DegSound) (T : ∀ r ∈ K.rows, r.ok = true) : One.GridTop := by
  intro n a ρ F s0 s1
  have hx : 0 < nx a := lt_of_lt_of_le (by unfold k0; positivity) F.one
  set v := dir a with hv
  obtain ⟨s, hs⟩ : ∃ s, s = One.ss a := ⟨_, rfl⟩
  rw [← hs] at s0 s1
  have sp : 0 < s := by linarith
  have hB : BB a = s ^ 2 := by rw [hs, One.ss_sq]
  have D : Dir v s (Dual.D6 v / s ^ 3) := ⟨dir_unit hx, sp, s1, hB, by field_simp⟩
  set d := Dual.D6 v / s ^ 3
  have sd := D.s_le_d
  have d1 := D.d1
  obtain ⟨r, hr, m⟩ := K.covering s d s0 s1 sd d1
  have ok := T r hr
  unfold K.Row.ok K.Row.main at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hside, ⟨⟨g1, g2⟩, g3⟩, hpr⟩ := ok
  have S := side_spec hside
  have H0 : 0 < r.Hr := by have : (0 : ℝ) < r.H := by exact_mod_cast S.H0
                           unfold K.Row.Hr; positivity
  have H1 : r.Hr ≤ 1 := by have : (r.H : ℝ) ≤ 1000 := by exact_mod_cast S.H1
                           unfold K.Row.Hr; linarith
  have R0 : 0 < r.Rr := by have : (0 : ℝ) < r.R := by exact_mod_cast S.R0
                           unfold K.Row.Rr; positivity
  have ρ0 : 0 < r.ρr := by have : (0 : ℝ) < r.ρ := by exact_mod_cast S.ρ0
                           unfold K.Row.ρr; positivity
  have L0 := LH_pos sp H0
  -- the second damping bound applies
  have hd : (1 - d) / (1 - s) ≤ r.Hr ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    rcases S.hH with h | h
    · have : r.Hr = 1 := by unfold K.Row.Hr; rw [h]; norm_num
      rw [this]; linarith
    · have o := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
      have od : (K.lop r.d).ok = true := (Bool.and_eq_true_iff.1 (show (and (Iv.nat 1).ok (K.lop r.d).ok) = true from o)).2
      have k1 : In (((K.lop r.d).lo : ℝ) / N) (K.lop r.d) := fun _ => by
        have := N0; rw [div_mul_cancel₀ _ this.ne']; exact ⟨le_rfl, le_rfl⟩
      have k2 : In ((r.a : ℝ) / 10000) r.sa := .rat (by push_cast; rfl)
      have k3 : In (max ((r.c : ℝ) / 1000) (r.a / 10000)) (Iv.max (Iv.rat r.c 1000) r.sa) := In.max (.rat (by push_cast; rfl)) k2
      have k4 : ((K.lop r.d).lo : ℝ) / N ≤ d := by
        rw [div_le_iff₀ N0]
        refine ((k3 (Bool.and_eq_true_iff.1 (show (and (Iv.max (Iv.rat r.c 1000) r.sa).ok r.db.ok) = true from od)).1).1).trans (mul_le_mul_of_nonneg_right (max_le m.d0 (m.s0.trans sd)) N0.le)
      have k5 := Gl.le_of (In.one.sub k1) ((Gl.In.sq (x := r.Hr) (.rat (by unfold K.Row.Hr; push_cast; rfl))).mul (In.one.sub (y := (r.b : ℝ) / 10000) (.rat (by push_cast; rfl)))) h
      have k6 : r.Hr ^ 2 * (1 - (r.b : ℝ) / 10000) ≤ r.Hr ^ 2 * (1 - s) := mul_le_mul_of_nonneg_left (by linarith [m.s1]) (sq_nonneg _)
      linarith
  -- the integrals
  obtain ⟨E1, E2, E3⟩ := damped n v s d r.Hr r.Rr D H0 H1 hd R0
  obtain ⟨⟨J, J1, J2⟩, ⟨μ, μ1, μ2⟩, ⟨τ, τ1, τ2⟩⟩ := Q r s d hside m sd
  have J00 : 0 ≤ J0D r.Hr s := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (km_nn _) (exp_pos _).le)
  have τ0 : 0 ≤ TtD r.Hr r.Rr s := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (mul_nonneg (km_nn _) (exp_pos _).le) (R0.trans ht).le)
  have bB : B4 v = s ^ 2 := D.B
  have hρ : In r.ρr (Iv.rat r.ρ 100) := .rat (by unfold K.Row.ρr; push_cast; rfl)
  have c1 : In (4 * r.ρr * J / (64 * 0.91 ^ 7)) r.coef := by
    unfold K.Row.coef
    exact (((In.ofNat 4).mul hρ).mul J2).div ((In.ofNat 64).mul (In.pow (.rat (by norm_num)) 7))
  have μ3 : μ ≤ 0.27 := Gl.le_of μ2 (In.rat (by norm_num)) g1
  have c2 : 0.05 ≤ 4 * r.ρr * J / (64 * 0.91 ^ 7) := Gl.le_of (In.rat (by norm_num)) c1 g2
  obtain ⟨hg, hdeg⟩ := P r n v s d hside (rows_R r hr).1 (rows_R r hr).2 m D hpr
  have M4 : 4 ≤ r.M := by rcases S.hM with h | h | h <;> omega
  refine ⟨r.M, M4, fun θ hθ => ?_⟩
  have hθ' : ∀ j ∈ Copy.Jn r.M, 0 ≤ θ j ∧ θ j ≤ Copy.bst 0.9 r.M j := fun j hj => by rw [← bst_eq]; exact hθ j (by rw [JJ_eq]; exact hj)
  have f1 : ∀ x, |sgn a x| ≤ 1 := fun x => sign_abs _
  have hEM : Copy.EM km (LH r.Hr s) v ≤ k0 + μ * B4 v := E1.trans (by rw [bB]; linarith [mul_le_mul_of_nonneg_right μ1 (sq_nonneg s)])
  have lv := Copy.levels_from_copy kmult L0 (l := 0.91) (by norm_num) (by norm_num) (dir_unit hx) (f := sgn a) f1 (q := 0.9) (by norm_num) (N := r.M) (θ := θ) (fun j hj => (hθ' j hj).2)
    (ρ := r.ρr) (ν := 40) (m0 := μ) (J0 := J) (Tt := τ) ρ0 (by norm_num) (J00.trans J1) hg (fun S => Copy.Ev km (LH r.Hr s) r.Rr v S - 1) hEM (E2.trans J1)
    ((E3 r.M).trans (by rw [bB]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ τ0 τ1 2) (sq_nonneg s)))
  -- the scalar part
  have hE : (Ex fun x => |lin v x|) ≤ k0 + 0.27 * BB a := by
    refine (abs_le_EM L0 v).trans (hEM.trans ?_)
    rw [hB, bB]; linarith [mul_le_mul_of_nonneg_right μ3 (sq_nonneg s)]
  have ssq : √(BB a) = s := by rw [hs]; rfl
  obtain ⟨p, hp, hpI⟩ : ∃ p : ℝ, (r.M = 4 ∧ p = 0.00382 ∨ r.M = 5 ∧ √(BB a) ≤ 0.1 ∧ p = 0.0046 ∨ r.M = 6 ∧ √(BB a) ≤ 0.045 ∧ p = 0.0046) ∧
      In p (cond (Nat.beq r.M 4) (Iv.rat 382 100000) (Iv.rat 460 100000)) := by
    have sb := m.s1
    rw [ssq]
    rcases S.hM with ⟨h, h'⟩ | ⟨h, h'⟩ | h <;> rw [h]
    · have : (r.b : ℝ) ≤ 450 := by exact_mod_cast h'
      exact ⟨0.0046, Or.inr (Or.inr ⟨rfl, by linarith, rfl⟩), (In.rat (by norm_num) : In 0.0046 (Iv.rat 460 100000))⟩
    · have : (r.b : ℝ) ≤ 1000 := by exact_mod_cast h'
      exact ⟨0.0046, Or.inr (Or.inl ⟨rfl, by linarith, rfl⟩), (In.rat (by norm_num) : In 0.0046 (Iv.rat 460 100000))⟩
    · exact ⟨0.00382, Or.inl ⟨rfl, rfl⟩, (In.rat (by norm_num) : In 0.00382 (Iv.rat 382 100000))⟩
  have sc := scalar_price n a d F.strict F.one (by rw [ssq]; exact s0) (by rw [ssq]; exact D) hE r.M p hp θ hθ'
  -- the sum
  obtain ⟨y, y1, y2⟩ := hdeg θ hθ'
  set W := ∑ i ∈ Ico 1 r.M, (1 / 2 : ℝ) ^ (2 * i) * Erasure.aj (2 * i + 1) * Copy.Ek v (2 * i + 1) fun S =>
    Copy.pk (Copy.bst 0.9 r.M S.card) (Copy.gk 0.91 r.ρr 40 S.card) (Copy.Ev km (LH r.Hr s) r.Rr v S - 1) (Copy.zP v r.M θ S)
  have hW : W ≤ y * s ^ 2 := by rwa [div_le_iff₀ (by positivity)] at y1
  set cc := 4 * r.ρr * J / (64 * 0.91 ^ 7)
  have big : In (cc * μ + 40 * τ ^ 2 + p + y) (Iv.add r.base (r.costs 1 r.lam)) := by
    unfold K.Row.base
    exact (((c1.mul μ2).add ((In.ofNat 40).mul (Gl.In.sq τ2))).add hpI).add y2
  have M456 : r.M = 4 ∨ r.M = 5 ∨ r.M = 6 := by rcases S.hM with h | h | h <;> omega
  have ab : r.a ≤ r.b := by
    have : (r.a : ℝ) / 10000 ≤ r.b / 10000 := m.s0.trans m.s1
    have : (r.a : ℝ) ≤ r.b := by linarith
    exact_mod_cast this
  have fin := Gl.goalSound r.M r.a r.b _ s _ M456 S.a0 ab S.b1 m.s0 m.s1 ⟨_, le_rfl, big⟩ g3
  have hmean : (Ex fun x => sgn a x * lin v x) = nx a := mean_dir hx
  have key : Copy.Pn (sgn a) r.M θ ≤ (cc * μ + 40 * τ ^ 2 + p + y) * s ^ 2 := by
    rw [hmean, bB] at lv
    rw [hB] at sc
    have ξ := mul_le_mul_of_nonneg_right c2 (sub_nonneg.2 F.one)
    linarith
  rw [Pn_eq, ← hs, hB]
  have b0 := One.bet_nonneg (q := 0.9) (by norm_num) r.M 7
  have := mul_le_mul_of_nonneg_left key b0
  linarith

end
end Every.Band.Grid
