import Below.Grid.QuadK
import Below.Grid.Meet
import Below.Copy.Damp
import Band.Dual.Cert.SoundA

/-! # One bin of the quadrature: the functions of `Fn.lean` against the damping and the multiplier -/
namespace Every.Band.Grid
open Real Every.Erasure.Wide Every.Band.Dual Every.Band.Dual.Cert Every.Band.Copy
open Every.Band.Dual.Bern (ev)
noncomputable section
variable {x y w H s sa sb t : ℝ} {X Y W I J Hi Sb : Iv}

theorem le_sound (h : K.le I J = true) (hx : In x I) (hy : In y J) : x ≤ y := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h1
  have c : I.hi ≤ J.lo := by have := nn_iff.1 h2; change 0 ≤ J.lo - I.hi at this; omega
  have c' : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast c
  exact le_of_mul_le_mul_right ((hx a).2.trans (c'.trans (hy b).1)) N0
theorem lt_sound (h : K.lt I J = true) (hx : In x I) (hy : In y J) : x < y := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h1
  have c : I.hi < J.lo := by have := nn_iff.1 h2; change 0 ≤ J.lo - I.hi - 1 at this; omega
  have c' : (I.hi : ℝ) < J.lo := by exact_mod_cast c
  exact lt_of_mul_lt_mul_right ((hx a).2.trans_lt (c'.trans_le (hy b).1)) N0.le

theorem qin_int {m : ℤ} {b : ℕ} (h : x = m / b) : In x (K.int m b) := by
  subst h
  cases m with
  | ofNat a => exact In.rat (rfl)
  | negSucc a =>
    have := In.zero.sub (In.rat (x := ((Nat.succ a : ℕ) : ℝ) / b) rfl)
    have e : ((Int.negSucc a : ℤ) : ℝ) / b = 0 - ((Nat.succ a : ℕ) : ℝ) / b := by push_cast; ring
    rw [e]; exact this
theorem qin_sq (h : In x X) : In (x * x) (K.sq X) := h.mul h

/-! ## The mesh -/
def zcR : ℝ := 2 * π / (227 / 100)
def ziR (N i : ℕ) : ℝ := zcR * i / N
theorem zc_pos : 0 < zcR := by unfold zcR; positivity
theorem ziR_nn (N i : ℕ) : 0 ≤ ziR N i := by have := zc_pos; unfold ziR; positivity

theorem in_pi : In π K.pi := by
  have h := (In.ofNat 2).div in_Ko
  have e : (2 : ℝ) / Dual.Ko = π := by unfold Dual.Ko; field_simp
  rwa [e] at h
theorem in_zc : In zcR K.zc := by unfold zcR K.zc; iv [in_pi]
theorem in_zi (N i : ℕ) : In (ziR N i) (K.zi N i) := by unfold ziR K.zi; iv [in_zc]

/-! ## The multiplier -/
def kpR (N i : ℕ) : ℝ := min 1 (kP (i / N))
theorem in_Pp (h : In y Y) : In (ev y Pl) (K.Pp Y) := by
  have e : ev y Pl = 10011 / 10000 + y * (9814 / 10000 + y * (((-3976 : ℤ) : ℝ) / (10000 : ℕ) + y * (12853 / 10000 + y * (7533 / 10000 + y * (((-14971 : ℤ) : ℝ) / (10000 : ℕ) + y * (11637 / 10000)))))) := by
    simp only [Pl, ev]; push_cast; ring
  rw [e]; unfold K.Pp; iv [qin_int rfl]
theorem in_kp (N i : ℕ) : In (kpR N i) (K.kp N i) := by
  unfold kpR kP K.kp; dsimp only; iv [in_Pp]
theorem km_bin {N i : ℕ} (hi : i < N) {L : ℝ} (hL : 0 < L) (h0 : L * i / N < t) (h1 : t ≤ L * (i + 1) / N) : km (t / L) ≤ kpR N i ∧ 0 ≤ kpR N i := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have i1 : (i : ℝ) / N < 1 := by rw [div_lt_one N0]; exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i / N := by positivity
  have p := kP_nonneg i0 i1
  have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have a0 : (i : ℝ) / N < t / L := by rw [lt_div_iff₀ hL]; refine lt_of_eq_of_lt ?_ h0; ring
  have a1 : t / L ≤ 1 := by
    rw [div_le_one hL]; refine h1.trans ?_
    rw [div_le_iff₀ N0]; exact mul_le_mul_of_nonneg_left hiN hL.le
  refine ⟨le_min (km_le _) ?_, le_min zero_le_one p⟩
  rcases a1.lt_or_eq with h | h
  · exact (km_le_kP (i0.trans_lt a0) h).trans (kP_anti i0 a0.le a1)
  · rw [km_out h.ge]; exact p

/-! ## The damping -/
def scR (w : ℝ) : ℝ := 1 - w * ((1 - w * ((1 - w * ((1 - w * ((1 - w / 110) / 72)) / 42)) / 20)) / 6)
theorem in_sc (h : In w W) : In (scR w) (K.sc W) := by unfold scR K.sc; iv
theorem scR_le (h : 0 ≤ w) : scR w ≤ sinc √w := by
  refine le_trans (le_of_eq ?_) (sinc_lo10 √w)
  rw [sq_sqrt h, scR]; ring

theorem Sl_ok (h : In w W) (w0 : 0 ≤ w) : ∃ x, 0 ≤ x ∧ x ≤ Sc w ∧ In x (K.Sl W) := by
  unfold K.Sl
  cases c : K.tst W
  · exact ⟨0, le_rfl, Sc_nn w, In.zero⟩
  · have h1 : w ≤ 985 / 100 := le_sound c h (In.rat (by norm_num))
    refine ⟨max 0 (scR w) * max 0 (scR w), mul_self_nonneg _, ?_, qin_sq (In.zero.max (in_sc h))⟩
    have hp : w ≤ π ^ 2 := h1.trans (by nlinarith [pi_gt_d4])
    rw [Sc, ite_eq_left hp, ← sq]
    rcases le_total 0 (scR w) with g | g
    · rw [max_eq_right g]; exact pow_le_pow_left₀ g (scR_le w0) 2
    · rw [max_eq_left g, zero_pow two_ne_zero]; positivity

theorem mu_ok (hH : In H Hi) (hs : In sb Sb) (H0 : 0 < H) (s1 : sb < 1) (N i : ℕ) :
    ∃ m, 0 ≤ m ∧ In m (K.mu Hi Sb N i) ∧ ∀ s t, 0 < s → s ≤ sb → ziR N i ≤ H * s * t → H * s * t ≤ ziR N (i + 1) → m * (sb / s) ^ 2 ≤ mu0 H s t := by
  obtain ⟨x1, a0, a1, a2⟩ := Sl_ok (qin_sq ((in_zi N (i + 1)).div hH)) (mul_self_nonneg _)
  obtain ⟨x2, b0, b1, b2⟩ := Sl_ok (qin_sq (in_zi N (i + 1))) (mul_self_nonneg _)
  have z0 := ziR_nn N i
  refine ⟨ziR N i * ziR N i / (H * sb * (H * sb)) * max x1 ((1 - sb) * x2), ?_, ?_, fun s t s0 hsb h0 h1 => ?_⟩
  · exact mul_nonneg (div_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (le_max_of_le_left a0)
  · unfold K.mu
    exact ((qin_sq (in_zi N i)).div (qin_sq (hH.mul hs))).mul (a2.max ((In.one.sub hs).mul b2))
  · have sb0 : 0 < sb := s0.trans_le hsb
    have p : 0 < H * s := mul_pos H0 s0
    have t0 : 0 ≤ t := nonneg_of_mul_nonneg_right (z0.trans h0) p
    have z1 : 0 ≤ H * s * t := z0.trans h0
    have e1 : s ^ 2 * t ^ 2 ≤ ziR N (i + 1) / H * (ziR N (i + 1) / H) := by
      have : s * t ≤ ziR N (i + 1) / H := by rw [le_div_iff₀ H0]; linarith
      calc _ = s * t * (s * t) := by ring
        _ ≤ _ := mul_self_le_mul_self (by positivity) this
    have e2 : H ^ 2 * s ^ 2 * t ^ 2 ≤ ziR N (i + 1) * ziR N (i + 1) := by
      calc _ = H * s * t * (H * s * t) := by ring
        _ ≤ _ := mul_self_le_mul_self z1 h1
    have c1 := a1.trans (Sc_anti (by positivity) e1)
    have c2 := b1.trans (Sc_anti (by positivity) e2)
    have c3 : (1 - sb) * x2 ≤ (1 - s) * Sc (H ^ 2 * s ^ 2 * t ^ 2) := mul_le_mul (by linarith) c2 b0 (by linarith)
    have d : ziR N i / (H * s) ≤ t := by rw [div_le_iff₀ p]; linarith
    have d2 : ziR N i * ziR N i / (H * s * (H * s)) ≤ t ^ 2 := by
      rw [← div_mul_div_comm, sq]; exact mul_self_le_mul_self (by positivity) d
    calc _ = ziR N i * ziR N i / (H * s * (H * s)) * max x1 ((1 - sb) * x2) := by field_simp
      _ ≤ t ^ 2 * max (Sc (s ^ 2 * t ^ 2)) ((1 - s) * Sc (H ^ 2 * s ^ 2 * t ^ 2)) := mul_le_mul d2 (max_le_max c1 c3) (le_max_of_le_left a0) (sq_nonneg t)

/-! ## The exponential -/
def eUR (x : ℝ) : ℝ := (1 + x / 64 * (1 + x / 64 / 2 * (1 + x / 64 / 3 * (1 + x / 64 / 4))))⁻¹ ^ 64
theorem in_eU (h : In x X) : In (eUR x) (K.eU X) := by unfold eUR K.eU; dsimp only; iv [In.inv]
theorem eUR_ge (h : 0 ≤ x) : exp (-x) ≤ eUR x := by
  have y0 : 0 ≤ x / 64 := by positivity
  have e : exp (-x) = (exp (x / 64))⁻¹ ^ 64 := by rw [← exp_neg, ← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e, eUR]
  refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) ?_) 64
  have := Real.sum_le_exp_of_nonneg y0 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num [Nat.factorial] at this ⊢; linarith

/-- `b e^(-x b²)` for `1 ≤ b ≤ r`. -/
theorem outer {b r : ℝ} (hx : 0 ≤ x) (b1 : 1 ≤ b) (br : b ≤ r) : b * exp (-(x * b ^ 2)) ≤ exp (-x) * max 1 (r / (1 + 2 * x * (r - 1))) := by
  have p : 0 < 1 + 2 * x * (b - 1) := by have := mul_nonneg hx (sub_nonneg.2 b1); linarith
  have q : 0 < 1 + 2 * x * (r - 1) := by have := mul_nonneg hx (sub_nonneg.2 (b1.trans br)); linarith
  have e : exp (-(x * b ^ 2)) = exp (-x) * (exp (x * (b ^ 2 - 1)))⁻¹ := by rw [← exp_neg, ← exp_add]; congr 1; ring
  have h1 : 1 + 2 * x * (b - 1) ≤ exp (x * (b ^ 2 - 1)) := by
    have := add_one_le_exp (x * (b ^ 2 - 1))
    have h2 := mul_nonneg hx (sq_nonneg (b - 1))
    nlinarith
  rw [e, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h3 : b * (exp (x * (b ^ 2 - 1)))⁻¹ ≤ b / (1 + 2 * x * (b - 1)) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ p h1) (by linarith)
  refine h3.trans ?_
  rcases le_total 1 (2 * x) with c | c
  · refine le_max_of_le_left ?_
    rw [div_le_one p]; nlinarith
  · refine le_max_of_le_right ?_
    rw [div_le_div_iff₀ p q]; nlinarith [mul_nonneg (sub_nonneg.2 br) (sub_nonneg.2 c)]

end
end Every.Band.Grid
