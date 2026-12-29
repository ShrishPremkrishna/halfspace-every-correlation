import Band.Dual.Norms.Level

/-! # The near degrees on the two cubes: `tO` and `tS` -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C q : ℝ} {v : Fin n → ℝ} {M : Mo}

theorem prod_low {ι : Type*} (s : Finset ι) {a : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, (1 - a i) ≤ ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have k := ih (fun j hj => h0 j (mem_insert_of_mem hj)) fun j hj => h1 j (mem_insert_of_mem hj)
    have p1 : ∏ i ∈ s, a i ≤ 1 := prod_le_one₀ (fun j hj => h0 j (mem_insert_of_mem hj)) fun j hj => h1 j (mem_insert_of_mem hj)
    have a1 := h1 i (mem_insert_self i s)
    nlinarith

theorem exp_sub_one (u : ℝ) : exp u - 1 ≤ u * exp u := by
  have h := add_one_le_exp (-u)
  have e : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos u).le]

theorem GX_e (m : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) : GX m v S ∅ x = ∏ i, if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else Fl m (v i ^ 2 * x ^ 2) := by
  simp [GX]
theorem sum_B (v : Fin n → ℝ) (c x : ℝ) : ∑ i, c * (v i ^ 2 * x ^ 2) ^ 2 = c * B4 v * x ^ 4 := by
  rw [B4, mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
theorem sum_w (v : Fin n → ℝ) (S : Finset (Fin n)) (c x : ℝ) : ∑ i, (if i ∈ S then c * (v i ^ 2 * x ^ 2) else 0) = c * (wS v S * x ^ 2) := by
  rw [sum_ite_mem, univ_inter, wS, sum_mul, mul_sum]

theorem near_w {x : ℝ} (hx : x ∈ Nr C (B4 v)) (i : Fin n) : v i ^ 2 * x ^ 2 ≤ Yo * √C := by
  have := mul_le_mul_of_nonneg_right (v_le v i) (sq_nonneg x)
  linarith [hx.2]
theorem Yo_s (hC : C ≤ 0.005) : Yo * √C ≤ 1 := by
  have : √C ≤ 0.0711 := by rw [sqrt_le_left (by norm_num)]; norm_num at hC ⊢; linarith
  rw [Yo]; linarith

/-- The ordinary products near one. -/
theorem GX_ord (hC : C ≤ 0.005) (S : Finset (Fin n)) {x : ℝ} (hx : x ∈ Nr C (B4 v)) :
    |GX 1 v S ∅ x - 1| ≤ 0.17 * B4 v * x ^ 4 + x ^ 2 / 3 * (wS v S * exp (wS v S * x ^ 2 / 3)) := by
  have w0 (i : Fin n) : 0 ≤ v i ^ 2 * x ^ 2 := by positivity
  have f (i : Fin n) := factors.1 _ (w0 i) ((near_w hx i).trans (Yo_s hC))
  have b0 : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
  have s0 := wS_nonneg v S
  rw [GX_e]
  have up : (∏ i, if i ∈ S then Tl 1 (v i ^ 2 * x ^ 2) else Fl 1 (v i ^ 2 * x ^ 2)) ≤ exp (wS v S * x ^ 2 / 3) := by
    have e : exp (wS v S * x ^ 2 / 3) = ∏ i, exp (if i ∈ S then 1 / 3 * (v i ^ 2 * x ^ 2) else 0) := by rw [← exp_sum, sum_w]; congr 1; ring
    rw [e]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · split_ifs
      · linarith [(f i).2.2.2.2.1]
      · exact (f i).1
    · split_ifs
      · rw [show 1 / 3 * (v i ^ 2 * x ^ 2) = v i ^ 2 * x ^ 2 / 3 by ring]; exact (f i).2.2.2.2.2.1
      · rw [exp_zero]; exact (f i).2.1
  have low : 1 - 0.17 * B4 v * x ^ 4 ≤ ∏ i, if i ∈ S then Tl 1 (v i ^ 2 * x ^ 2) else Fl 1 (v i ^ 2 * x ^ 2) := by
    have k := prod_low univ (a := fun i => if i ∈ S then 1 else Fl 1 (v i ^ 2 * x ^ 2)) (fun i _ => by split_ifs; exacts [zero_le_one, (f i).1]) (fun i _ => by split_ifs; exacts [le_rfl, (f i).2.1])
    have k2 : ∑ i, (1 - if i ∈ S then 1 else Fl 1 (v i ^ 2 * x ^ 2)) ≤ 0.17 * B4 v * x ^ 4 := by
      rw [← sum_B]
      refine sum_le_sum fun i _ => ?_
      split_ifs
      · rw [sub_self]; positivity
      · exact (f i).2.2.2.1
    refine (le_trans (by linarith) k).trans (prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
    · split_ifs
      exacts [zero_le_one, (f i).1]
    · split_ifs
      exacts [(f i).2.2.2.2.1, le_rfl]
  have ex := exp_sub_one (wS v S * x ^ 2 / 3)
  have p1 : 0 ≤ x ^ 2 / 3 * (wS v S * exp (wS v S * x ^ 2 / 3)) := by positivity
  have p2 : 0 ≤ 0.17 * B4 v * x ^ 4 := by positivity
  rw [abs_le]; constructor <;> linarith

theorem lvl0 (hW : Good M) (_ : 0 ≤ M.Z) (l : ℕ) : IntegrableOn (fun x => x ^ (2 * l + 4) * |M.W x|) (Set.Ioi 0) ∧ Ko * (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * l + 4) * |M.W x|) ≤ M.ab 0 (l + 2) := by
  have k := abs_mom hW le_rfl (by rw [zero_mul]; exact one_pos) (l + 2)
  simpa only [zero_mul, zero_div, exp_zero, mul_one, show 2 * (l + 2) = 2 * l + 4 by ring] using k

/-- One degree on the ordinary cube. -/
theorem near_ord (cW : Continuous M.W) (hW : Good M) (z0 : 0 ≤ M.Z) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (hC : C ≤ 0.005) (hq1 : 4 * √C / 3 * M.Z < 1) (q0 : 0 ≤ q) (l : ℕ) :
    (∀ S : Finset (Fin n), S.card = 2 * l + 1 → IntegrableOn (fun x => Ko * ((∏ i ∈ S, v i) * (M.W x * (x ^ (S.card - 1) * (GX 1 v S ∅ x - 1))))) (Nr C (B4 v))) ∧
    q ^ (2 * l) * lv (2 * l + 1) (fun S => nE M.W (Nr C (B4 v)) 1 v S ^ 2) ≤ B4 v * tO M C q l := by
  have b0 := B4_pos hv
  have A1 := As_ge (sqrt_nonneg C)
  have C0 : 0 < C := by linarith
  have Q0 : 0 ≤ QO C l := by rw [QO]; positivity
  obtain ⟨i1, b1⟩ := lvl0 hW z0 l
  obtain ⟨i2, b2⟩ := abs_mom hW (q := 4 * √C / 3) (by positivity) hq1 (l + 1)
  have e (x : ℝ) : x ^ (2 * l) * (x ^ 2 / 3 * exp (4 * √C / 3 * x ^ 2 / 2)) * |M.W x| = 1 / 3 * (x ^ (2 * (l + 1)) * exp (4 * √C / 3 * x ^ 2 / 2) * |M.W x|) := by ring
  have k := level_bd (C := C) (m := 1) cW hv l (A := 0.17 * B4 v) (Q := B4 v * QO C l) (I1 := M.ab 0 (l + 2)) (I2 := M.ab (4 * √C / 3) (l + 1) / 3)
    (ψ := fun x => x ^ 2 / 3 * exp (4 * √C / 3 * x ^ 2 / 2)) (φ := fun S x => x ^ 2 / 3 * (wS v S * exp (wS v S * x ^ 2 / 3)))
    (by positivity) (by positivity) (fun S x => by have := wS_nonneg v S; positivity) (fun x => by positivity) (fun S => by fun_prop) i1 b1
    (by simp only [e]; exact i2.const_mul _) (by simp only [e]; rw [integral_const_mul]; linarith)
    (fun S _ x hx => GX_ord hC S hx)
    (fun x hx => by
      have d := drawO hv hB hx l
      have e1 : lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * (x ^ 2 / 3 * (wS v S * exp (wS v S * x ^ 2 / 3)))) ^ 2) = (x ^ 2 / 3) ^ 2 * lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * (wS v S * exp (wS v S * x ^ 2 / 3))) ^ 2) := by
        rw [lv, lv, mul_sum]; exact sum_congr rfl fun S _ => by ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left d (sq_nonneg (x ^ 2 / 3))
      linarith)
  refine ⟨k.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left k.2 (pow_nonneg q0 _)).trans ?_
  have B2 : B4 v ^ 2 ≤ B4 v * √C ^ 2 := by rw [sq_sqrt C0.le, sq]; exact mul_le_mul_of_nonneg_left hB b0.le
  have h1 : (0.17 * B4 v * M.ab 0 (l + 2)) ^ 2 ≤ B4 v * (0.17 * √C * M.ab 0 (l + 2)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right B2 (sq_nonneg (0.17 * M.ab 0 (l + 2)))
    linarith
  calc _ ≤ q ^ (2 * l) * ((8 * (B4 v * (0.17 * √C * M.ab 0 (l + 2)) ^ 2) + 8 / 7 * (B4 v * QO C l * (M.ab (4 * √C / 3) (l + 1) / 3) ^ 2)) / ((2 * l + 1).factorial : ℝ)) := by gcongr
    _ = _ := by rw [tO, QO]; ring

/-! ## The sparse cube -/

theorem GX_sp (h4 : 4 ≤ m) (h20 : m ≤ 20) (hC : B4 v ≤ C) (hf : m * √C * Yo ≤ 9.8) (S : Finset (Fin n)) {x : ℝ} (hx : x ∈ Nr C (B4 v)) :
    |GX m v S ∅ x - 1| ≤ m * B4 v / 24 * exp (m * C * Yo ^ 2 / 24) * x ^ 4 + ((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2 * wS v S := by
  have b0 : 0 ≤ B4 v := sum_nonneg fun i _ => by positivity
  have C0 : 0 ≤ C := by linarith
  have Y := Yo_pos
  have w0 (i : Fin n) : 0 ≤ v i ^ 2 * x ^ 2 := by positivity
  have s0 := wS_nonneg v S
  have x0 : 0 < x := hx.1
  have m0 : 0 ≤ (m - 3) / 6 := by linarith
  have f (i : Fin n) := factors.2 m _ h4 h20 (w0 i)
  have g (i : Fin n) := (f i).2 (by have := mul_le_mul_of_nonneg_left (near_w hx i) (by linarith : 0 ≤ m); linarith)
  have F1 (i : Fin n) := (f i).1.1
  rw [GX_e]
  have bx : B4 v * x ^ 4 ≤ C * Yo ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hx.2 2
    rwa [mul_pow, mul_pow, sq_sqrt b0, sq_sqrt C0, ← pow_mul, mul_comm, mul_comm (Yo ^ 2)] at this
  have up : (∏ i, if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else Fl m (v i ^ 2 * x ^ 2)) ≤ exp (m * B4 v * x ^ 4 / 24) := by
    have e : exp (m * B4 v * x ^ 4 / 24) = ∏ i, exp (m / 24 * (v i ^ 2 * x ^ 2) ^ 2) := by rw [← exp_sum, sum_B]; congr 1; ring
    rw [e]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · split_ifs
      · exact (g i).1
      · linarith [F1 i]
    · split_ifs
      · exact (g i).2.1.trans (one_le_exp (by positivity))
      · have := (f i).1.2.1
        rw [log_le_iff_le_exp (by linarith [F1 i])] at this
        rw [show m / 24 * (v i ^ 2 * x ^ 2) ^ 2 = m * (v i ^ 2 * x ^ 2) ^ 2 / 24 by ring]; exact this
  have low : 1 - ((m - 3) / 6 + 0.10 * √C * x ^ 2) * (wS v S * x ^ 2) ≤ ∏ i, if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else Fl m (v i ^ 2 * x ^ 2) := by
    have k := prod_low univ (a := fun i => if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else 1) (fun i _ => by split_ifs; exacts [(g i).1, zero_le_one]) (fun i _ => by split_ifs; exacts [(g i).2.1, le_rfl])
    have k2 : ∑ i, (1 - if i ∈ S then Tl m (v i ^ 2 * x ^ 2) else 1) ≤ ((m - 3) / 6 + 0.10 * √C * x ^ 2) * (wS v S * x ^ 2) := by
      rw [← sum_w]
      refine sum_le_sum fun i _ => ?_
      split_ifs
      · refine (g i).2.2.1.trans ?_
        have : v i ^ 2 * x ^ 2 ≤ √C * x ^ 2 := mul_le_mul_of_nonneg_right ((v_le v i).trans (sqrt_le_sqrt hC)) (sq_nonneg x)
        have := mul_le_mul_of_nonneg_right this (w0 i)
        linarith
      · rw [sub_self]
    refine (le_trans (by linarith) k).trans (prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
    · split_ifs
      exacts [(g i).1, zero_le_one]
    · split_ifs
      exacts [le_rfl, F1 i]
  have ex := exp_sub_one (m * B4 v * x ^ 4 / 24)
  have u0 : 0 ≤ m * B4 v * x ^ 4 / 24 := by have : 0 ≤ m := by linarith
                                            positivity
  have ex2 : m * B4 v * x ^ 4 / 24 * exp (m * B4 v * x ^ 4 / 24) ≤ m * B4 v * x ^ 4 / 24 * exp (m * C * Yo ^ 2 / 24) := by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) u0
    have := mul_le_mul_of_nonneg_left bx (by linarith : 0 ≤ m); linarith
  have p1 : 0 ≤ ((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2 * wS v S := by positivity
  have p2 : 0 ≤ m * B4 v * x ^ 4 / 24 * exp (m * C * Yo ^ 2 / 24) := by positivity
  rw [abs_le]; constructor <;> linarith

theorem drawS (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (l : ℕ) :
    ((2 * l + 1).factorial : ℝ) * lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * wS v S) ^ 2) ≤ B4 v * ((2 * l + 1) * √C + (2 * l + 1) * (2 * l) * C) := by
  have b0 := B4_pos hv
  have k := draw2 (c := fun i => v i ^ 2) (b := fun i => v i ^ 2) (fun i => sq_nonneg _) (fun i => sq_nonneg _) (2 * l + 1)
  rw [hv, one_pow, one_pow, mul_one, mul_one] at k
  have e : lv (2 * l + 1) (fun S => (∏ i ∈ S, v i ^ 2) * (∑ i ∈ S, v i ^ 2) ^ 2) = lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * wS v S) ^ 2) :=
    sum_congr rfl fun S _ => by beta_reduce; rw [prod_pow, mul_pow]; rfl
  rw [e] at k
  have D : ∑ i, (v i ^ 2) ^ 2 * v i ^ 2 ≤ √C * B4 v := by
    rw [B4, mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [show (v i ^ 2) ^ 2 * v i ^ 2 = v i ^ 2 * v i ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right ((v_le v i).trans (sqrt_le_sqrt hB)) (by positivity)
  have E : ∑ i, v i ^ 2 * v i ^ 2 = B4 v := sum_congr rfl fun i _ => by ring
  rw [E] at k
  refine k.trans ?_
  push_cast; rw [add_sub_cancel_right]
  have a := mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ 2 * (l : ℝ) + 1)
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB b0.le) (by positivity : 0 ≤ (2 * (l : ℝ) + 1) * (2 * l))
  nlinarith

theorem near_sp (cW : Continuous M.W) (hW : Good M) (z0 : 0 ≤ M.Z) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (h4 : 4 ≤ m) (h20 : m ≤ 20) (hf : m * √C * Yo ≤ 9.8) (q0 : 0 ≤ q) (l : ℕ) :
    (∀ S : Finset (Fin n), S.card = 2 * l + 1 → IntegrableOn (fun x => Ko * ((∏ i ∈ S, v i) * (M.W x * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))))) (Nr C (B4 v))) ∧
    q ^ (2 * l) * lv (2 * l + 1) (fun S => nE M.W (Nr C (B4 v)) m v S ^ 2) ≤ B4 v * tS M m C q l := by
  have b0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have m0 : 0 ≤ (m - 3) / 6 := by linarith
  have mp : 0 ≤ m := by linarith
  obtain ⟨i1, b1⟩ := lvl0 hW z0 l
  have k0 := abs_mom hW le_rfl (by rw [zero_mul]; exact one_pos) (l + 1)
  simp only [zero_mul, zero_div, exp_zero, mul_one] at k0
  obtain ⟨i3, b3⟩ := k0
  have e (x : ℝ) : x ^ (2 * l) * (((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2) * |M.W x| = (m - 3) / 6 * (x ^ (2 * (l + 1)) * |M.W x|) + 0.10 * √C * (x ^ (2 * l + 4) * |M.W x|) := by ring
  have k := level_bd (C := C) (m := m) cW hv l (A := m * B4 v / 24 * exp (m * C * Yo ^ 2 / 24)) (Q := B4 v * ((2 * l + 1) * √C + (2 * l + 1) * (2 * l) * C)) (I1 := M.ab 0 (l + 2))
    (I2 := M.ab 0 (l + 1) * (m - 3) / 6 + M.ab 0 (l + 2) * 0.10 * √C)
    (ψ := fun x => ((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2) (φ := fun S x => ((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2 * wS v S)
    (by positivity) (by positivity) (fun S x => by have := wS_nonneg v S; positivity) (fun x => by positivity) (fun S => by fun_prop) i1 b1
    (by simp only [e]; exact (i3.const_mul _).add (i1.const_mul _))
    (by
      simp only [e]; rw [integral_add (i3.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
      have a := mul_le_mul_of_nonneg_left b3 m0
      have b := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 0.10 * √C)
      linarith)
    (fun S _ x hx => GX_sp h4 h20 hB hf S hx)
    (fun x _ => by
      have e1 : lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * (((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2 * wS v S)) ^ 2) = (((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2) ^ 2 * lv (2 * l + 1) (fun S => ((∏ i ∈ S, v i) * wS v S) ^ 2) := by
        rw [lv, lv, mul_sum]; exact sum_congr rfl fun S _ => by ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left (drawS hv hB l) (sq_nonneg (((m - 3) / 6 + 0.10 * √C * x ^ 2) * x ^ 2))
      linarith)
  refine ⟨k.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left k.2 (pow_nonneg q0 _)).trans ?_
  have B2 : B4 v ^ 2 ≤ B4 v * √C ^ 2 := by rw [sq_sqrt C0.le, sq]; exact mul_le_mul_of_nonneg_left hB b0.le
  have h1 : (m * B4 v / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 2)) ^ 2 ≤ B4 v * (√C * m / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 2)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right B2 (sq_nonneg (m / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 2)))
    linarith
  calc _ ≤ q ^ (2 * l) * ((8 * (B4 v * (√C * m / 24 * exp (m * C * Yo ^ 2 / 24) * M.ab 0 (l + 2)) ^ 2) + 8 / 7 * (B4 v * ((2 * l + 1) * √C + (2 * l + 1) * (2 * l) * C) * (M.ab 0 (l + 1) * (m - 3) / 6 + M.ab 0 (l + 2) * 0.10 * √C) ^ 2)) / ((2 * l + 1).factorial : ℝ)) := by gcongr
    _ = _ := by rw [tS]; ring

end
end Every.Band.Dual.Nrm
