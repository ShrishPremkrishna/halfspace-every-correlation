import Band.Fifteen.LeafSound
import Band.Fifteen.Run

/-! # A passed row of the table proves `Fifteen` on its cell -/
namespace Every.Band.Fix
open Real Finset Noise Every.Erasure

variable {r C : ℝ} {rI CI : Iv}

/-- What `parOk` gives, with `h = C^(1/4)`. -/
theorem par_sound (r0 : 3 / 5 ≤ r) (r1 : r ≤ 9 / 10) (mr : Mem r rI) (mC : Mem C CI) (H : parOk rI CI = true) :
    0 < √√C ∧ √√C < 0.416 ∧ Mem ((√√C) ^ 2) (MI CI) ∧ Mem (e3 r √√C) (e3I rI CI) ∧
      2 / π * (π / (2 * √√C * r) + 1 / (π / (2 * √√C * r))) * exp (-((π / (2 * √√C * r)) ^ 2 / 2)) / (√6 * (√√C) ^ 2) ≤ 0.002 := by
  simp only [parOk, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩, a16⟩, a17⟩ := H
  have mM := root_mem mC a1
  have mh := root_mem mM a2
  set h := √√C
  have hM : h ^ 2 = √C := sq_sqrt (sqrt_nonneg _)
  rw [← hM] at mM
  have h0 := pos_of_ble mh a8
  have h1 : h < 0.416 := by
    have : ((hI CI).hi : ℝ) ≤ 415999999999 := by exact_mod_cast a9
    nlinarith only [mh.2, this]
  have rp : 0 < r := by linarith
  have rr := r2_mem' r0 r1 mr
  have msr : Mem √(1 - r ^ 2) (root 600000000000 (srI rI)) := root_mem (sub_mem one_mem rr (by nlinarith only [r0, r1])) a3
  have mg : Mem (sig r) (sgI rI) := div_mem mr msr a5
  have mg2 : Mem (sig r ^ 2) (r2 (sgI rI)) := by rw [sq]; exact mul_mem mg mg
  have gp : 0 < sig r := sig_pos rp (by linarith)
  have mm : Mem (1 - 2 * r ^ 2 * h ^ 2) (mI rI CI) := sub_mem one_mem (scale' 2 1 one_pos (mul_mem rr mM) (by push_cast; ring))
    (by nlinarith only [mul_le_mul (show r ^ 2 ≤ 1 by nlinarith only [r0, r1]) (show h ^ 2 ≤ 0.2 by nlinarith only [h0, h1]) (sq_nonneg h) zero_le_one])
  have mp := pos_of_ble mm a6
  have mm3 := mul_mem mm (root_mem mm a4)
  have hm1 : (1 - 2 * r ^ 2 * h ^ 2) * √(1 - 2 * r ^ 2 * h ^ 2) ≤ 1 :=
    (mul_le_of_le_one_right mp.le (sqrt_le_one.2 (by nlinarith only [mul_nonneg (sq_nonneg r) (sq_nonneg h)]))).trans
      (by nlinarith only [mul_nonneg (sq_nonneg r) (sq_nonneg h)])
  have mpq : Mem ((π / 2) ^ 2) pqI := scale' 1 4 (by norm_num) (mul_mem pi_mem pi_mem) (by push_cast; ring)
  refine ⟨h0, h1, mM, ?_, ?_⟩
  · have p1 := pos_of_ble mm3 a7
    have ma := mul_mem (div_mem K1_mem R6_mem (by decide +kernel)) (add_mem (div_mem (sub_mem (div_mem one_mem mm3 a7) one_mem (by rw [sub_nonneg, le_div_iff₀ p1]; linarith)) mh a8)
      (scale' 51 20 (by norm_num) (mul_mem mh (mul_mem rr rr)) (y := 2.55 * h * r ^ 4) (by push_cast; ring)))
    have mx := div_mem (scale' 1 2 two_pos mpq rfl) (mul_mem mM mg2) a10
    have me := expN_mem mx (Nat.le_of_ble_eq_true a15 : _ < _)
    have mb := div_mem (mul_mem (mul_mem K2_mem mg2) me) (mul_mem (mul_mem mr rr) mpq) a11
    have := add_mem (add_mem ma mb) (rat' 1 500 (by norm_num) (y := 0.002) (by norm_num))
    have e : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (π / 2) ^ 2 / (h ^ 2 * sig r ^ 2) = π ^ 2 / (8 * h ^ 2 * sig r ^ 2) := by push_cast; field_simp; ring
    rwa [e, show r * r ^ 2 = r ^ 3 by ring] at this
  · have mL := div_mem (scale' 1 2 two_pos pi_mem rfl) (mul_mem mh mr) a12
    have e : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * π / (h * r) = π / (2 * h * r) := by push_cast; field_simp
    rw [e] at mL
    have mL2 : Mem ((π / (2 * h * r)) ^ 2 / 2) (Iv.scale 1 2 (r2 (LI rI CI))) := scale' 1 2 two_pos (mul_mem mL mL) (by push_cast; ring)
    have me := expN_mem mL2 (Nat.le_of_ble_eq_true a16 : _ < _)
    have mc := div_mem (mul_mem (mul_mem K2_mem (add_mem mL (div_mem one_mem mL a13))) me) (mul_mem R6_mem mM) a14
    have h17 : ((cutI rI CI).hi : ℝ) ≤ 2000000000 := by exact_mod_cast a17
    have := mc.2.trans h17
    linarith

/-- The step on one cell. -/
def StepAt (C D' : ℝ) (R Xi r : ℝ) : Prop := ∃ P, Price r C ((√√C) ^ 2) 0.05 P ∧ 0 < stA r ∧ stB r < stL r * r ^ 2 ∧
  2 * stL r / r < 5 * k0 * (stA r + stB r - 25 * stB r / 3) ∧
  0 < P - stB r * e3 r √√C ^ 2 / (1 - stB r / (stL r * r ^ 2)) - stL r / r * (R + 2 * k0 * sig r * Xi) ∧
  SS r - 0.55 * (2 / 3 - 2 / π) / (4 * gg r 0.05) - stA r / 2 * (EE r - 2 / π) + stB r * (2 / π) / 6 + 4 * stB r * k0 * (5 + 1 / 5) * exp (-(25 / 2)) ≤
    D' * (P - stB r * e3 r √√C ^ 2 / (1 - stB r / (stL r * r ^ 2)) - stL r / r * (R + 2 * k0 * sig r * Xi))

theorem EE_ge {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : 2 / π ≤ EE r := by
  have : r ≤ arcsin r := by
    have := sin_le (arcsin_nonneg.2 h0.le); rwa [sin_arcsin (by linarith) h1] at this
  rw [EE, G, mul_div_assoc]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div h0).2 this)

theorem chain_sound {D' R Xi : ℝ} {M RI XI eI dd : Iv} (mC : Mem C CI) (mM : Mem ((√√C) ^ 2) M) (hM : (√√C) ^ 2 ≤ 1) (mR : Mem R RI) (mX : Mem Xi XI)
    (md : Mem D' dd) {b : ℕ} (hb : (b : ℝ) / 128000 ≤ 9 / 10) (l : List (ℕ × ℕ)) : ∀ (n : ℕ) (p : Pt), 3 / 5 ≤ (n : ℝ) / 128000 → PtMem ((n : ℝ) / 128000) p →
      (∀ r, (n : ℝ) / 128000 ≤ r → r ≤ (b : ℝ) / 128000 → Mem (e3 r √√C) eI) → chain CI M RI XI eI dd b n p l = true →
      n < b → ∀ r, (n : ℝ) / 128000 ≤ r → r ≤ (b : ℝ) / 128000 → StepAt C D' R Xi r := by
  induction l with
  | nil => intro n p _ _ _ h hn; exact absurd (Nat.eq_of_beq_eq_true h) hn.ne
  | cons a l ih =>
    obtain ⟨m, Y⟩ := a
    intro n p h0 hp me h hn r hr hr'
    simp only [chain, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hq := pt_mem h1
    have hnm : (n : ℝ) / 128000 ≤ (m : ℝ) / 128000 := by gcongr
    rcases le_total r ((m : ℝ) / 128000) with hc | hc
    · have r1 : r ≤ 9 / 10 := hr'.trans hb
      have r0 := h0.trans hr
      have m1 : (m : ℝ) / 128000 < 1 := by
        simp only [ptOk, Bool.and_eq_true, Nat.ble_eq] at h1
        have : (m : ℝ) ≤ 127999 := by exact_mod_cast h1.1.1.1.1.1.2
        rw [div_lt_one (by norm_num)]; linarith
      have rn : ∀ k : ℕ, Mem ((k : ℝ) / 128000) (xI k) := fun k => rat' k NN (by decide) (by norm_num [NN])
      exact test_sound r0 r1 (hull (rn n) (rn m) hr hc) (hull hp.E hq.E (EE_mono (by linarith) hr (by linarith)) (EE_mono (by linarith) hc m1.le))
        (hull hq.G hp.G (Gam_anti (by linarith) hc m1) (Gam_anti (by linarith) hr (by linarith)))
        (hull hq.s hp.s (sqrt_le_sqrt (by nlinarith only [hc, r0])) (sqrt_le_sqrt (by nlinarith only [hr, h0])))
        mC mM hM mR mX (me r hr hr') md (EE_ge (by linarith) (by linarith)) h3
    · rcases lt_or_ge m b with hmb | hmb
      · exact ih m _ (h0.trans hnm) hq (fun r h h' => me r (hnm.trans h) h') h4 hmb r hc hr'
      · -- the last point is the end
        have hbm : (b : ℝ) / 128000 ≤ (m : ℝ) / 128000 := by gcongr
        have r1 : r ≤ 9 / 10 := hr'.trans hb
        have r0 := h0.trans hr
        have er : r = (m : ℝ) / 128000 := le_antisymm (hr'.trans hbm) hc
        have m1 : (m : ℝ) / 128000 < 1 := by linarith
        have rn : ∀ k : ℕ, Mem ((k : ℝ) / 128000) (xI k) := fun k => rat' k NN (by decide) (by norm_num [NN])
        exact test_sound r0 r1 (hull (rn n) (rn m) hr er.le) (hull hp.E hq.E (EE_mono (by linarith) hr (by linarith)) (EE_mono (by linarith) er.le m1.le))
          (hull hq.G hp.G (Gam_anti (by linarith) er.le m1) (Gam_anti (by linarith) hr (by linarith)))
          (hull hq.s hp.s (sqrt_le_sqrt (by nlinarith only [er.le, r0])) (sqrt_le_sqrt (by nlinarith only [hr, h0])))
          mC mM hM mR mX (me r hr hr') md (EE_ge (by linarith) (by linarith)) h3

/-- One row of the table. -/
theorem row_sound {z : Cell} {i : Bool} {Y : ℕ} {l : List (ℕ × ℕ)} (h : rowOk z i Y l = true) (h1 : 600 ≤ z.l) (h2 : z.l < z.u) (h3 : z.u ≤ 900) (hz : z.mem r) :
    0 < √√((cC z i : ℝ) / 10 ^ 5) ∧ √√((cC z i : ℝ) / 10 ^ 5) < 0.416 ∧
    2 / π * (π / (2 * √√((cC z i : ℝ) / 10 ^ 5) * r) + 1 / (π / (2 * √√((cC z i : ℝ) / 10 ^ 5) * r))) *
      exp (-((π / (2 * √√((cC z i : ℝ) / 10 ^ 5) * r)) ^ 2 / 2)) / (√6 * (√√((cC z i : ℝ) / 10 ^ 5)) ^ 2) ≤ 0.002 ∧
    StepAt ((cC z i : ℝ) / 10 ^ 5) ((cN z i : ℝ) / 10 ^ 5) ((cR z i : ℝ) / 10 ^ 7) ((cX z i : ℝ) / 10 ^ 7) r := by
  simp only [rowOk, Bool.and_eq_true] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  have l0 : (600 : ℝ) ≤ z.l := by exact_mod_cast h1
  have u0 : (z.u : ℝ) ≤ 900 := by exact_mod_cast h3
  have el : ((Nat.mul 128 z.l : ℕ) : ℝ) / 128000 = (z.l : ℝ) / 1000 := by change ((128 * z.l : ℕ) : ℝ) / _ = _; push_cast; ring
  have eu : ((Nat.mul 128 z.u : ℕ) : ℝ) / 128000 = (z.u : ℝ) / 1000 := by change ((128 * z.u : ℕ) : ℝ) / _ = _; push_cast; ring
  have mC : Mem ((cC z i : ℝ) / 10 ^ 5) (CI z i) := rat' _ _ (by norm_num) (by push_cast; ring)
  have inn : ∀ r, (z.l : ℝ) / 1000 ≤ r → r ≤ (z.u : ℝ) / 1000 → Mem r (rI z) := fun r h h' =>
    hull (rat' z.l 1000 (by norm_num) (by push_cast; rfl)) (rat' z.u 1000 (by norm_num) (by push_cast; rfl)) h h'
  have P := fun r (h : (z.l : ℝ) / 1000 ≤ r) (h' : r ≤ (z.u : ℝ) / 1000) => par_sound (by linarith) (by linarith) (inn r h h') mC a
  obtain ⟨p1, p2, p3, p4, p5⟩ := P r hz.1 hz.2
  refine ⟨p1, p2, p5, ?_⟩
  refine chain_sound mC p3 (by nlinarith only [p1, p2]) (rat' _ _ (by norm_num) (by push_cast; ring)) (rat' _ _ (by norm_num) (by push_cast; ring))
    (rat' _ _ (by norm_num) (by push_cast; ring)) (by rw [eu]; linarith) l _ _ (by rw [el]; linarith) (pt_mem b) ?_ c ?_ r (by rw [el]; exact hz.1) (by rw [eu]; exact hz.2)
  · intro r h h'; rw [el] at h; rw [eu] at h'; exact (P r h h').2.2.2.1
  · change 128 * z.l < 128 * z.u; omega

end Every.Band.Fix
