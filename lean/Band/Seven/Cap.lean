import Band.Seven.Sound
import Band.Seven.TableA
import Band.Seven.TableB
import Band.Seven.TableC
import Band.Seven.TableD

/-! # `Cap0`: the caps from the degree-seven test -/
namespace Every.Band
open Real Finset Noise Every.Erasure
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {r : ℝ}

namespace Q
theorem up {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h
theorem ups {x y : ℚ} (h : x < y) : (x : ℝ) < y := Rat.cast_lt.2 h

set_option maxHeartbeats 1600000 in
/-- One step of the certificate. -/
theorem step (hMask : Mask) (hSeven : Seven) (hLev : LevelOne) {z : Zell} {C : ℚ} {t : Stp} (hz : ZOK z) (ht : SOK z C t) (hM : ∀ i, |dir a i| ≤ 0.628)
    (h2 : 1 / 2 < r) (hl : (z.l : ℝ) ≤ r) (hu : r ≤ z.u) (hF : Failure r a) (hB : BB a ≤ C) : BB a ≤ t.D := by
  obtain ⟨S1, S2⟩ := S_le hz h2 hl hu
  obtain ⟨⟨a1, a2, a3, -⟩, -⟩ := hz
  obtain ⟨⟨m0, m1, m2, h0, b0, e0, c0, s0, C0⟩, hd, hA, w3, w5, w7, hq, hρ, hg⟩ := ht
  have u1 := up a3
  have l1 := up a1
  push_cast at u1 l1
  have m0' : (0 : ℝ) < t.m := by exact_mod_cast m0
  have h0' : (0 : ℝ) ≤ t.h := by exact_mod_cast h0
  have b0' : (0 : ℝ) < t.b := by exact_mod_cast b0
  have e0' : (0 : ℝ) < t.e := by exact_mod_cast e0
  have c0' : (0 : ℝ) < t.c := by exact_mod_cast c0
  have s0' : (0 : ℝ) ≤ t.s := by exact_mod_cast s0
  have C0' : (0 : ℝ) ≤ C := by exact_mod_cast C0
  have m1' : (t.m : ℝ) ≤ 0.628 := by have := up m1; push_cast at this; exact this
  have k0p : 0 < k0 := kl_pos.trans_le k_ge
  have hB0 : 0 < BB a := BB_pos (k0p.trans_le (hLev n a hF.1))
  have hdir : ∀ i, dir a i ^ 2 ≤ (t.m : ℝ) ^ 2 := fun i => by
    rcases m2 with h | h
    · rw [← sq_abs (dir a i), show (t.m : ℝ) = 0.628 by rw [h]; norm_num]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
    · have h4 := up h; push_cast at h4
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (dir a i ^ 2) ^ 2 = dir a i ^ 4 := by ring
        _ ≤ (t.m : ℝ) ^ 4 := (pow_le_BB a i).trans (hB.trans h4)
        _ = _ := by ring
  have r1 : r < 1 := by linarith
  have ff0 : 0 ≤ Band.f7 t.b t.e t.c := by unfold Band.f7; positivity
  have hA' := ups hA; push_cast [c_f7] at hA'
  have hAr : 1 / 2 - (2 * (z.u : ℝ) - 1) * Band.f7 t.b t.e t.c ≤ 1 / 2 - (2 * r - 1) * Band.f7 t.b t.e t.c := by nlinarith
  have hw : Weights r t.h t.b t.e t.c := by
    have w3' := up w3; have w5' := up w5; have w7' := up w7
    push_cast [c_f7] at w3' w5' w7'
    have p2 : r ^ 2 ≤ (z.u : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
    have p4 : r ^ 4 ≤ (z.u : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hu 4
    have p6 : r ^ 6 ≤ (z.u : ℝ) ^ 6 := pow_le_pow_left₀ (by linarith) hu 6
    have q2 : (z.l : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hl 2
    have t3 : (1 - r) ^ 3 ≤ (1 - (z.l : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have t5 : (1 - r) ^ 5 ≤ (1 - (z.l : ℝ)) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have t3' : (1 - (z.u : ℝ)) ^ 3 ≤ (1 - r) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have m1 : (z.l : ℝ) ^ 2 * ((1 + z.l) / 4) ≤ r ^ 2 * ((1 + r) / 4) := mul_le_mul q2 (by linarith) (by linarith) (by positivity)
    have m2 : (z.l : ℝ) ^ 2 * (z.l ^ 2 * ((1 + z.l) / 4) + (1 - z.u) / 4) ≤ r ^ 2 * (r ^ 2 * ((1 + r) / 4) + (1 - r) / 4) :=
      mul_le_mul q2 (by linarith) (add_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left p2 ff0, mul_le_mul_of_nonneg_left hl h0']
    · linarith [mul_le_mul_of_nonneg_left p4 ff0, mul_le_mul_of_nonneg_left t3 h0']
    · linarith [mul_le_mul_of_nonneg_left p6 ff0, mul_le_mul_of_nonneg_left t5 h0']
  have M0 : (0 : ℝ) ≤ (t.m : ℝ) ^ 2 := by positivity
  have hF0 := Fst_pos h2 r1 M0
  have hF1 := Fst_le h2 hu (by linarith) M0
  have g0 : 0 < Band.gg r t.h := by unfold Band.gg; nlinarith
  have g1 : Band.gg r t.h ≤ Band.gg z.u t.h := by unfold Band.gg; nlinarith
  have hk : 0 < 1 / 4 + (t.h : ℝ) / 2 := by positivity
  have hP := price_ge (r := r) (C := C) (M := (t.m : ℝ) ^ 2) (η := t.h) (a := alo z.u t.h) (β := blo z.l z.u t.h (t.m ^ 2)) (s := t.s)
    (w := (C + (1 - z.l) / z.l : ℚ)) (U := (kl * Ulo z.l : ℚ)) (v := (kl * ulo z.l z.u (t.m ^ 2) : ℚ)) ?_ ?_ ?_ s0' ?_ ?_ ?_ (by exact_mod_cast up hq)
  · have hX := feeX_le b0'.le e0'.le c0'.le m0'
    have hT := twelve hMask hSeven hLev h2 (by linarith) hF h0' b0' e0' c0' (by have := up hd; push_cast [c_L3, c_L5, c_L7] at this; exact this)
      (hA'.trans_le hAr) hw hB hdir (pow_le_pow_left₀ m0'.le m1' 2) hF0 hX le_rfl le_rfl hP
    have hfee : (fee z C t : ℝ) = Band.fee7 ((t.m : ℝ) ^ 2) C (Band.Xup t.b t.e t.c ((t.m : ℝ) ^ 2) (Band.Jup t.m) (4 * (t.m : ℝ) ^ 2 * 0.1013212))
        (Band.feeH t.b t.e t.c ((t.m : ℝ) ^ 2)) (Band.feeZ t.b t.e t.c ((t.m : ℝ) ^ 2) C) +
        (2 * z.u - 1) * t.b ^ 2 * C / (9 * (1 / 2 - (2 * z.u - 1) * Band.f7 t.b t.e t.c)) := by
      unfold fee; push_cast [c_fee7, c_Xup, c_Jup, c_feeH, c_feeZ, c_f7]; norm_num
    have hP2 : (rate z C t : ℝ) = Band.Plo (alo z.u t.h) (blo z.l z.u t.h (t.m ^ 2)) t.s (C + (1 - z.l) / z.l : ℚ) (kl * Ulo z.l : ℚ)
        (kl * ulo z.l z.u (t.m ^ 2) : ℚ) - Ku * fee z C t := by unfold rate; rw [Rat.cast_sub, c_Plo, Rat.cast_mul Ku]
    have f0 : 0 ≤ Band.fee7 ((t.m : ℝ) ^ 2) C (Band.Xup t.b t.e t.c ((t.m : ℝ) ^ 2) (Band.Jup t.m) (4 * (t.m : ℝ) ^ 2 * 0.1013212))
        (Band.feeH t.b t.e t.c ((t.m : ℝ) ^ 2)) (Band.feeZ t.b t.e t.c ((t.m : ℝ) ^ 2) C) := by
      unfold Band.fee7
      have := mul_nonneg M0 (le_max_left 0 (Band.Xup t.b t.e t.c ((t.m : ℝ) ^ 2) (Band.Jup t.m) (4 * (t.m : ℝ) ^ 2 * 0.1013212) +
        (t.m : ℝ) ^ 2 * (Band.feeH t.b t.e t.c ((t.m : ℝ) ^ 2) + min 0 (Band.feeH t.b t.e t.c ((t.m : ℝ) ^ 2)))))
      have h2 := mul_nonneg C0' (le_max_left 0 (Band.feeZ t.b t.e t.c ((t.m : ℝ) ^ 2) C))
      have h3 := mul_nonneg (neg_nonneg.2 (min_le_left 0 (Band.feeH t.b t.e t.c ((t.m : ℝ) ^ 2)))) (sq_nonneg ((t.m : ℝ) ^ 2))
      linarith
    generalize Band.fee7 _ _ _ _ _ = FE at hT hfee f0
    generalize Band.Plo _ _ _ _ _ _ = PP at hT hP2
    have hK : 0 < 2 / π := by positivity
    have x1 : (2 * r - 1) * (t.b : ℝ) ^ 2 * C / (9 * (1 / 2 - (2 * r - 1) * Band.f7 t.b t.e t.c)) ≤
        (2 * z.u - 1) * t.b ^ 2 * C / (9 * (1 / 2 - (2 * z.u - 1) * Band.f7 t.b t.e t.c)) :=
      div_le_div₀ (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) C0') (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) C0')
        (by positivity) (by linarith)
    have x0 : 0 ≤ (2 * r - 1) * (t.b : ℝ) ^ 2 * C / (9 * (1 / 2 - (2 * r - 1) * Band.f7 t.b t.e t.c)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) C0') (by linarith)
    generalize (2 * r - 1) * (t.b : ℝ) ^ 2 * C / (9 * (1 / 2 - (2 * r - 1) * Band.f7 t.b t.e t.c)) = Y at hT x1 x0
    have y1 : (rate z C t : ℝ) ≤ PP - 2 / π * (FE + Y) := by
      rw [hP2, hfee]
      have := mul_le_mul K_le (add_le_add_right x1 FE) (by linarith) (hK.le.trans K_le)
      linarith
    have y2 : SS r - (1 / 4 + (t.h : ℝ) / 2) * (2 / 3 - 2 / π) / (2 * Band.gg r t.h) - Band.f7 t.b t.e t.c * (EE r - 2 / π)
        - 2 / π * (t.b / 6 + 3 * t.e / 40 + 5 * t.c / 112) ≤ gap z t := by
      have v1 : (1 / 4 + (t.h : ℝ) / 2) * (2 / 3 - Ku) / (2 * Band.gg z.u t.h) ≤ (1 / 4 + (t.h : ℝ) / 2) * (2 / 3 - 2 / π) / (2 * Band.gg r t.h) :=
        div_le_div₀ (mul_nonneg hk.le (by linarith [K_le, Ku_lt])) (mul_le_mul_of_nonneg_left (by linarith [K_le]) hk.le) (by linarith) (by linarith)
      have v2 := mul_le_mul_of_nonneg_left S2 ff0
      have v3 := mul_le_mul_of_nonneg_right K_ge (show (0 : ℝ) ≤ t.b / 6 + 3 * t.e / 40 + 5 * t.c / 112 by positivity)
      unfold gap; push_cast [c_f7, c_gg]; linarith
    have hg' := up hg; push_cast at hg'
    have hρ' : (0 : ℝ) < rate z C t := by exact_mod_cast hρ
    refine le_of_mul_le_mul_left ?_ hρ'
    linarith [mul_le_mul_of_nonneg_right y1 hB0.le]
  · unfold alo; push_cast [c_gg]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left k_ge hk.le) g0 g1
  · unfold blo; push_cast [c_gg, c_Fup]
    refine div_le_div₀ (by linarith) hl (mul_pos (mul_pos (by linarith) (by linarith)) hF0) ?_
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) hF1 hF0.le (mul_nonneg (by linarith) (by linarith))
  · unfold blo; push_cast [c_gg, c_Fup]
    exact div_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hF0.le.trans hF1))
  · push_cast
    refine add_le_add_right ?_ _
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · push_cast [c_Ulo]
    refine le_trans (mul_le_mul_of_nonneg_right k_ge ?_) (U0_ge hl l1 r1)
    have b : max 0 ((1 - (z.l : ℝ)) / 2 - 1 / 6) ≤ 1 / 12 := max_le (by norm_num) (by linarith)
    have c : 0 ≤ max 0 ((1 - (z.l : ℝ)) / 2 - 1 / 6) := le_max_left _ _
    unfold Band.Ulo
    have : max 0 ((1 - (z.l : ℝ)) / 2 - 1 / 6) ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ c b 2
    rw [sub_nonneg, div_le_one (by nlinarith)]; nlinarith
  · push_cast [c_ulo]
    rcases le_total 0 (Band.ulo z.l z.u ((t.m : ℝ) ^ 2)) with h | h
    · exact (mul_le_mul_of_nonneg_right k_ge h).trans (u0_ge M0 hl hu (by linarith))
    · exact (mul_nonpos_of_nonneg_of_nonpos kl_pos.le h).trans (le_max_left _ _)

theorem chain_le (hMask : Mask) (hSeven : Seven) (hLev : LevelOne) {z : Zell} (hz : ZOK z) (hM : ∀ i, |dir a i| ≤ 0.628)
    (h2 : 1 / 2 < r) (hl : (z.l : ℝ) ≤ r) (hu : r ≤ z.u) (hF : Failure r a) :
    ∀ (L : List Stp) (C T : ℚ), chain z C L T → BB a ≤ C → BB a ≤ T
  | [], _, _, h, hB => hB.trans (up h)
  | _ :: L, _, T, h, hB => chain_le hMask hSeven hLev hz hM h2 hl hu hF L _ T h.2 (step hMask hSeven hLev hz h.1 hM h2 hl hu hF hB)

theorem cover_le (hMask : Mask) (hSeven : Seven) (hLev : LevelOne) (hM : ∀ i, |dir a i| ≤ 0.628) (h2 : 1 / 2 < r) (hF : Failure r a) {T : ℚ} :
    ∀ (L : List Zell) (l u : ℚ), cover T l L u → (l : ℝ) ≤ r → r ≤ u → L ≠ [] → BB a ≤ T
  | [], _, _, _, _, _, h => absurd rfl h
  | z :: L, l, u, h, hl, hu, _ => by
    obtain ⟨⟨h1, hz, hc⟩, h3⟩ := h
    have go : r ≤ z.u → BB a ≤ T := fun hr => by
      refine chain_le hMask hSeven hLev hz hM h2 ((up h1).trans hl) hr hF z.L _ T hc ?_
      have k0p : 0 < k0 := kl_pos.trans_le k_ge
      have hd := dir_unit (k0p.trans_le (hLev n a hF.1))
      have h5 : ∑ i, dir a i ^ 4 ≤ ∑ i, 0.628 ^ 2 * dir a i ^ 2 := sum_le_sum fun i _ => by
        have h6 := pow_le_pow_left₀ (abs_nonneg _) (hM i) 2
        rw [sq_abs] at h6
        nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg (dir a i))]
      rw [← mul_sum, hd, mul_one] at h5
      push_cast; exact h5
    rcases le_total r z.u with hr | hr
    · exact go hr
    · cases L with
      | nil => exact go (hu.trans (up h3))
      | cons y L => exact cover_le hMask hSeven hLev hM h2 hF (y :: L) z.u u h3 hr hu (by simp)
end Q

/-- The first caps, from the mask, the degree-seven test, the level-one theorem and the start. -/
theorem cap0_of (hMask : Mask) (hSeven : Seven) (hLev : LevelOne) (hS : SmallMax) : Cap0 := by
  intro w hw n a r h2 hl hu hF
  have h9 : r ≤ 9 / 10 := by
    refine hu.trans ?_
    have : ∀ w ∈ rows, w.u ≤ 9 / 10 := by decide +kernel
    have := Q.up (this w hw); push_cast at this; exact this
  have hM := hS n a r h2 h9 hF
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover500 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z500])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover600 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z600])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover650 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z650])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover707 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z707])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover750 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z750])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover800 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z800])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover830 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z830])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover850 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z850])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover875 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z875])).trans (by norm_num)
  · exact (Q.cover_le hMask hSeven hLev hM h2 hF _ _ _ Q.cover890 (by norm_num at hl ⊢; exact hl) (by norm_num at hu ⊢; exact hu) (by simp [Q.z890])).trans (by norm_num)

end
end Every.Band
