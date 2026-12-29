import Below.Grid.DegMom
import Below.Grid.Env
import Below.Price.Chk
import Below.Small.Dis

/-! # One degree: the tests of `Fn.lean`, the range of `z_S`, the price at the two ends and the four corners -/
namespace Every.Band.Grid
open Real Finset Every.Band.Dual.Cert
open scoped Nat
noncomputable section

/-! ## Tests -/
variable {x y : ℝ} {I J : Iv}
theorem of_le (h : K.le I J = true) (hx : In x I) (hy : In y J) : x ≤ y := by
  obtain ⟨k, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  have a := hx k1; have b := hy k2
  have c : (0 : ℤ) ≤ J.lo - I.hi := nn_iff.1 h2
  have c' : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast (by omega : I.hi ≤ J.lo)
  exact le_of_mul_le_mul_right (a.2.trans (c'.trans b.1)) N0
theorem of_lt (h : K.lt I J = true) (hx : In x I) (hy : In y J) : x < y := by
  obtain ⟨k, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 k
  have a := hx k1; have b := hy k2
  have c : (0 : ℤ) ≤ J.lo - I.hi - 1 := nn_iff.1 h2
  have c' : (I.hi : ℝ) < J.lo := by exact_mod_cast (by omega : I.hi < J.lo)
  exact lt_of_mul_lt_mul_right (a.2.trans_lt (c'.trans_le b.1)) N0.le
theorem ok_mul (h : (Iv.mul I J).ok = true) : I.ok = true ∧ J.ok = true := by
  unfold Iv.mul at h
  cases c : and (nn I.lo) (nn J.lo) <;> rw [c] at h <;> exact Bool.and_eq_true_iff.1 h
theorem ok_and {a b : Bool} (h : and a b = true) : a = true ∧ b = true := Bool.and_eq_true_iff.1 h
theorem of_all {f : ℕ → Bool} : ∀ {k : ℕ}, K.all k f = true → ∀ i < k, f i = true
  | k + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := ok_and (a := f k) (b := K.all k f) h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | c
    · exact of_all h2 i c
    · rw [c]; exact h1
theorem in_sq (h : In x I) : In (x * x) (K.sq I) := h.mul h
theorem in_int (m : ℤ) : In ((m : ℝ) / 10000000) (K.int m 10000000) := by
  rcases m with a | a
  · exact In.rat (by norm_num)
  · have := In.zero.sub (In.rat (x := ((a + 1 : ℕ) : ℝ) / 10000000) (a := a + 1) (b := 10000000) (by norm_num))
    rw [show ((Int.negSucc a : ℤ) : ℝ) / 10000000 = 0 - ((a + 1 : ℕ) : ℝ) / 10000000 by rw [Int.cast_negSucc]; push_cast; ring]
    exact this

/-! ## The multipliers -/

theorem mem_Jn {M l : ℕ} : 2 * l + 1 ∈ Copy.Jn M ↔ 3 ≤ l ∧ l < M := by
  simp only [Copy.Jn, mem_image, mem_Ico]
  constructor
  · rintro ⟨i, h, e⟩; omega
  · intro h; exact ⟨l, h, rfl⟩
theorem cond_iff {M l : ℕ} : (and (Nat.ble 3 l) (Nat.blt l M)) = true ↔ 3 ≤ l ∧ l < M := by
  rw [Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq]
theorem in_bet (M j : ℕ) : In (Copy.bet 0.9 M j) (K.bet M j) := by
  have : (1 / 2 / 0.9 : ℝ) = 5 / 9 := by norm_num
  rw [Copy.bet, this]
  exact In.one.sub ((In.rat (by norm_num)).pow _)
theorem in_bst (M l : ℕ) : In (Copy.bst 0.9 M (2 * l + 1)) (K.bst M l) := by
  unfold Copy.bst K.bst
  by_cases c : 3 ≤ l ∧ l < M
  · rw [ite_eq_left (mem_Jn.2 c), cond_iff.2 c]; exact (in_bet M _).div (in_bet M 7)
  · rw [ite_eq_right fun h => c (mem_Jn.1 h), Bool.eq_false_iff.2 fun h => c (cond_iff.1 h)]; exact In.zero
theorem bet_nn (M j : ℕ) : 0 ≤ Copy.bet 0.9 M j := by
  rw [Copy.bet, sub_nonneg]; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem bst_nn (M j : ℕ) : 0 ≤ Copy.bst 0.9 M j := by
  unfold Copy.bst; split_ifs
  · exact div_nonneg (bet_nn _ _) (bet_nn _ _)
  · exact le_rfl
theorem in_gk {ρ : ℝ} {P : Iv} (h : In ρ P) (l : ℕ) : In (Copy.gk 0.91 ρ 40 (2 * l + 1)) (K.gk P l) := by
  have e : In (2 * 0.91 : ℝ) (.rat 182 100) := In.rat (by norm_num)
  exact ((In.one.div (h.mul ((e.pow _).div (e.pow 7)))).add (In.rat (by norm_num))).inv
theorem in_pk {b g e z : ℝ} {B G E Z : Iv} (hb : In b B) (hg : In g G) (he : In e E) (hz : In z Z) : In (Copy.pk b g e z) (K.pk B G E Z) := by
  have : Copy.pk b g e z = b * (e * e) - 2 * e * z + (b * e - z) * (b * e - z) / (g - b) := by unfold Copy.pk; ring
  rw [this]
  exact ((hb.mul (in_sq he)).sub (((In.ofNat 2).mul he).mul hz)).add ((in_sq ((hb.mul he).sub hz)).div (hg.sub hb))
theorem in_aj (l : ℕ) : In (Erasure.aj (2 * l + 1)) (K.aj l) := by
  have e : Erasure.aj (2 * l + 1) = Dual.Ko * ((2 * l).choose l : ℕ) / ((4 ^ l * (2 * l + 1) : ℕ) : ℝ) := by
    have h := Small.dbl_fac l
    have c := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
    rw [show 2 * l - l = l by omega] at c
    have c' : ((2 * l).choose l : ℝ) * (l ! : ℝ) * (l ! : ℝ) = ((2 * l)! : ℝ) := by exact_mod_cast c
    have h4 : (4 : ℝ) ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
    rw [Small.aj_dbl, Dual.Ko]; push_cast; rw [h4]
    rw [← h] at c'
    have f0 : (l ! : ℝ) ≠ 0 := by positivity
    have c2 : dbl l = ((2 * l).choose l : ℝ) * (l ! : ℝ) / 2 ^ l := by
      rw [eq_div_iff (by positivity)]; refine mul_right_cancel₀ f0 ?_; linarith
    rw [c2]; field_simp
  rw [e]; exact (in_Ko.mul (In.nat _)).div (In.nat _)

/-! ## The range of `z_S` -/

theorem in_part {M l i : ℕ} {θ c : ℝ} {C : Iv} (h0 : 3 ≤ l + i ∧ l + i < M → 0 ≤ θ ∧ θ ≤ Copy.bst 0.9 M (2 * (l + i) + 1)) (hc : In c C) :
    In (if 3 ≤ l + i ∧ l + i < M then θ * ((K.rise l i : ℕ) / ((4 ^ i : ℕ) : ℝ)) * c else 0) (K.part M l i C) := by
  unfold K.part
  by_cases q : 3 ≤ l + i ∧ l + i < M
  · obtain ⟨t0, t1⟩ := h0 q
    rw [ite_eq_left q, show and (Nat.ble 3 (Nat.add l i)) (Nat.blt (Nat.add l i) M) = true from cond_iff.2 q]
    obtain ⟨t, u0, u1, e⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ θ = t * Copy.bst 0.9 M (2 * (l + i) + 1) := by
      rcases (t0.trans t1).eq_or_lt with z | z
      · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; exact le_antisymm (t1.trans z.ge) t0⟩
      · exact ⟨θ / _, div_nonneg t0 z.le, (div_le_one z).2 t1, (div_mul_cancel₀ _ z.ne').symm⟩
    have : θ * ((K.rise l i : ℕ) / ((4 ^ i : ℕ) : ℝ)) * c = t * c * (Copy.bst 0.9 M (2 * (l + i) + 1) * ((K.rise l i : ℕ) / ((4 ^ i : ℕ) : ℝ))) := by rw [e]; ring
    rw [this]
    refine In.mul (in_hull In.zero hc ?_ ?_) ((in_bst M _).mul (In.rat rfl))
    · rcases le_total 0 c with k | k
      · exact .inl (mul_nonneg u0 k)
      · right; nlinarith
    · rcases le_total 0 c with k | k
      · right; nlinarith
      · exact .inl (mul_nonpos_of_nonneg_of_nonpos u0 k)
  · rw [ite_eq_right q, show and (Nat.ble 3 (Nat.add l i)) (Nat.blt (Nat.add l i) M) = false from Bool.eq_false_iff.2 fun h => q (cond_iff.1 h)]; exact In.zero

theorem in_pm {c x : ℝ} {E : Iv} (h : In x E) (hc : |c| ≤ x) : In c (K.pm E) := by
  have := abs_le.1 hc
  exact in_hull (In.zero.sub h) h (.inl (by linarith)) (.inr this.2)

theorem Lc_eq (s a : ℝ) : Lc s a 1 = a / 3 ∧ Lc s a 2 = 1 / 12 * (s * s) + 1 / 20 * (a * s) ∧ Lc s a 3 = 1 / 45 * (s * (s * s)) + 1 / 252 * (a * (s * s)) ∧
    Lc s a 4 = 11 / 3360 * (s * s * (s * s)) + 1 / 12960 * (a * (s * (s * s))) := by
  have f := fun i hi => Price.rep_F i hi
  have t := fun i hi => Price.rep_T i hi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Lc <;> rw [f _ (by norm_num), t _ (by norm_num)] <;> norm_num [Price.fl, Price.tl, abs_of_nonneg, abs_of_neg] <;> ring

variable {s a : ℝ} {S A : Iv}
theorem in_ec3 (hs : In s S) (ha : In a A) : In (ec s a 3) (K.e3 S A) ∧ In (ec s a 4) (K.e4 S A) := by
  obtain ⟨l1, l2, l3, l4⟩ := Lc_eq s a
  have L1 : In (Lc s a 1) (K.L1 A) := by rw [l1]; exact ha.div (In.ofNat 3)
  have L2 : In (Lc s a 2) (K.L2 S A) := by rw [l2]; exact ((In.rat (by norm_num)).mul (in_sq hs)).add ((In.rat (by norm_num)).mul (ha.mul hs))
  have L3 : In (Lc s a 3) (K.L3 S A) := by rw [l3]; exact ((In.rat (by norm_num)).mul (hs.mul (in_sq hs))).add ((In.rat (by norm_num)).mul (ha.mul (in_sq hs)))
  have L4 : In (Lc s a 4) (K.L4 S A) := by rw [l4]; exact ((In.rat (by norm_num)).mul (in_sq (in_sq hs))).add ((In.rat (by norm_num)).mul (ha.mul (hs.mul (in_sq hs))))
  have r0 : ec s a 0 = 1 := exc_zero _
  have r1 : ec s a 1 = Lc s a 1 := by have := exc_succ (Lc s a) 0; norm_num [sum_range_succ, exc_zero] at this; exact this
  have r2 : ec s a 2 = (Lc s a 1 * Lc s a 1 + 2 * Lc s a 2) / 2 := by
    have := exc_succ (Lc s a) 1; norm_num [sum_range_succ] at this; unfold ec at r0 r1 ⊢; rw [r0, r1] at this; linarith
  have r3 : ec s a 3 = (Lc s a 1 * ec s a 2 + 2 * Lc s a 2 * Lc s a 1 + 3 * Lc s a 3) / 3 := by
    have := exc_succ (Lc s a) 2; norm_num [sum_range_succ] at this; unfold ec at r0 r1 ⊢; rw [r0, r1] at this; linarith
  have r4 : ec s a 4 = (Lc s a 1 * ec s a 3 + 2 * Lc s a 2 * ec s a 2 + 3 * Lc s a 3 * Lc s a 1 + 4 * Lc s a 4) / 4 := by
    have := exc_succ (Lc s a) 3; norm_num [sum_range_succ] at this; unfold ec at r0 r1 ⊢; rw [r0, r1] at this; linarith
  have e2 : In (ec s a 2) (K.e2 S A) := by rw [r2]; exact ((in_sq L1).add ((In.ofNat 2).mul L2)).div (In.ofNat 2)
  have e3 : In (ec s a 3) (K.e3 S A) := by rw [r3]; exact (((L1.mul e2).add (((In.ofNat 2).mul L2).mul L1)).add ((In.ofNat 3).mul L3)).div (In.ofNat 3)
  exact ⟨e3, by rw [r4]; exact ((((L1.mul e3).add (((In.ofNat 2).mul L2).mul e2)).add (((In.ofNat 3).mul L3).mul L1)).add ((In.ofNat 4).mul L4)).div (In.ofNat 4)⟩

/-- `z_S` over the levels above `k = 2 l + 1`. -/
theorem zP_eq {n : ℕ} (v : Fin n → ℝ) {M l : ℕ} (hM : M ≤ 6) (l1 : 1 ≤ l) (θ : ℕ → ℝ) (T : Finset (Fin n)) (hT : T.card = 2 * l + 1) :
    Copy.zP v M θ T = ∑ i ∈ Icc 1 4, if 3 ≤ l + i ∧ l + i < M then θ (2 * (l + i) + 1) * ((K.rise l i : ℕ) / ((4 ^ i : ℕ) : ℝ)) * PowerSeries.coeff i (Copy.Cs v T) else 0 := by
  unfold Copy.zP Copy.Jn
  rw [sum_filter, sum_image fun _ _ _ _ h => by omega, ← sum_filter, ← sum_filter, hT]
  refine sum_bij_ne_zero (fun m _ _ => m - l) (fun m hm _ => ?_) (fun m hm _ m' hm' _ h => ?_) (fun i hi _ => ?_) (fun m hm _ => ?_)
  · simp only [mem_filter, mem_Ico, mem_Icc] at hm ⊢; omega
  · simp only [mem_filter, mem_Ico] at hm hm'; omega
  · simp only [mem_filter, mem_Icc] at hi
    refine ⟨l + i, by simp only [mem_filter, mem_Ico]; omega, ?_, by omega⟩
    rename_i h0
    intro h1; refine h0 ?_
    rw [← h1, show 2 * (l + i) + 1 - 2 = 2 * (l + i) - 1 by omega, show 2 * l + 1 - 2 = 2 * l - 1 by omega, Small.dbl_nat, Small.dbl_nat, ← rise_eq, show 2 * (l + i) + 1 - (2 * l + 1) = 2 * i by omega, Nat.mul_div_cancel_left _ (by norm_num), pow_mul]
    have := (Small.dbl_pos l).ne'
    push_cast; norm_num [div_pow]; field_simp; simp
  · simp only [mem_filter, mem_Ico] at hm
    obtain ⟨i, rfl⟩ : ∃ i, m = l + i := ⟨m - l, by omega⟩
    rw [show l + i - l = i by omega, show 2 * (l + i) + 1 - 2 = 2 * (l + i) - 1 by omega, show 2 * l + 1 - 2 = 2 * l - 1 by omega, Small.dbl_nat, Small.dbl_nat, ← rise_eq, show 2 * (l + i) + 1 - (2 * l + 1) = 2 * i by omega,
      Nat.mul_div_cancel_left _ (by norm_num), pow_mul]
    have := (Small.dbl_pos l).ne'
    push_cast; norm_num [div_pow]; field_simp; simp

theorem in_zr {n : ℕ} {v : Fin n → ℝ} {s d : ℝ} (h : Dir v s d) {M l : ℕ} (hM : M ≤ 6) (l1 : 1 ≤ l) {θ : ℕ → ℝ} (hθ : ∀ j ∈ Copy.Jn M, 0 ≤ θ j ∧ θ j ≤ Copy.bst 0.9 M j)
    (T : Finset (Fin n)) (hT : T.card = 2 * l + 1) {Sᵢ U W : Iv} (hs : In s Sᵢ) (hu : In (uS v s T) U) (hw : In (wS v s T) W) : In (Copy.zP v M θ T) (K.zr M l Sᵢ U W) := by
  rw [zP_eq v hM l1 θ T hT, show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), ← add_assoc, ← add_assoc]
  have p : ∀ i, 3 ≤ l + i ∧ l + i < M → 0 ≤ θ (2 * (l + i) + 1) ∧ θ (2 * (l + i) + 1) ≤ Copy.bst 0.9 M (2 * (l + i) + 1) := fun i q => hθ _ (mem_Jn.2 q)
  have s0 := h.s0.ne'
  have ea : Small.aS v T = s * uS v s T := by rw [uS]; field_simp
  have eb : Small.bS v T = s * s * wS v s T := by rw [wS]; field_simp
  have ha := hs.mul hu
  have hB := in_sq hs
  obtain ⟨-, c1, c2⟩ := Small.cS012 v T
  have E := envelope n v s d h T _ hT (by omega)
  have c34 := in_ec3 hs ha
  refine (((in_part (p 1) ?_).add (in_part (p 2) ?_)).add (in_part (p 3) ?_)).add (in_part (p 4) ?_)
  · rw [c1, ea]; exact ha.div (In.ofNat 3)
  · rw [c2, ea, eb, h.B, show (s * uS v s T) ^ 2 / 18 + 7 * (s * s * wS v s T) / 90 - s ^ 2 / 12 = s * uS v s T * (s * uS v s T) / 18 + 7 * (s * s * wS v s T) / 90 - s * s / 12 by ring]
    exact (((in_sq ha).div (In.ofNat 18)).add (((In.ofNat 7).mul (hB.mul hw)).div (In.ofNat 90))).sub (hB.div (In.ofNat 12))
  · exact in_pm c34.1 (E.2.2 3)
  · exact in_pm c34.2 (E.2.2 4)

/-! ## Convexity -/

theorem cvx {A B C p q x D : ℝ} (hA : 0 ≤ A) (h1 : p ≤ x) (h2 : x ≤ q) (hp : A * p ^ 2 + B * p + C ≤ D) (hq : A * q ^ 2 + B * q + C ≤ D) : A * x ^ 2 + B * x + C ≤ D := by
  rcases (h1.trans h2).eq_or_lt with e | e
  · rwa [show x = p by linarith]
  have a := mul_le_mul_of_nonneg_left hp (sub_nonneg.2 h2)
  have b := mul_le_mul_of_nonneg_left hq (sub_nonneg.2 h1)
  have c := mul_nonneg (mul_nonneg hA (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))) (sub_nonneg.2 e.le)
  refine le_of_mul_le_mul_left (?_ : (q - p) * _ ≤ (q - p) * D) (sub_pos.2 e)
  have r : (q - x) * (A * p ^ 2 + B * p + C) + (x - p) * (A * q ^ 2 + B * q + C) - (q - p) * (A * x ^ 2 + B * x + C) = A * ((x - p) * (q - x)) * (q - p) := by ring
  linarith

/-- The two ends in `v'` and the four corners in `(e, z)`. -/
theorem box8 {f b g δ v0 v1 w α β α' β' κ κ' z0 z1 e z : ℝ} (f0 : 0 ≤ f) (b0 : 0 ≤ b) (hg : b < g) (w0 : v0 ≤ w) (w1 : w ≤ v1) (e0 : α + β * w ≤ e) (e1 : e ≤ α' + β' * w) (hz0 : z0 ≤ z) (hz1 : z ≤ z1)
    (h : ∀ v ∈ ({v0, v1} : Set ℝ), ∀ y ∈ ({z0, z1} : Set ℝ), f * Copy.pk b g (α + β * v) y - (κ + κ' * v) ≤ δ ∧ f * Copy.pk b g (α' + β' * v) y - (κ + κ' * v) ≤ δ) :
    f * Copy.pk b g e z - (κ + κ' * w) ≤ δ := by
  have i0 : 0 ≤ (g - b)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hg.le)
  -- in `v'`
  have s1 : ∀ y ∈ ({z0, z1} : Set ℝ), ∀ α β : ℝ, f * Copy.pk b g (α + β * v0) y - (κ + κ' * v0) ≤ δ → f * Copy.pk b g (α + β * v1) y - (κ + κ' * v1) ≤ δ → f * Copy.pk b g (α + β * w) y - (κ + κ' * w) ≤ δ := fun y _ α β h1 h2 => by
    have r : ∀ v, f * Copy.pk b g (α + β * v) y - (κ + κ' * v) = f * (b + b ^ 2 * (g - b)⁻¹) * β ^ 2 * v ^ 2 + (f * (2 * (b + b ^ 2 * (g - b)⁻¹) * α * β - 2 * β * y * (1 + b * (g - b)⁻¹)) - κ') * v +
        (f * ((b + b ^ 2 * (g - b)⁻¹) * α ^ 2 - 2 * α * y * (1 + b * (g - b)⁻¹) + y ^ 2 * (g - b)⁻¹) - κ) := fun v => by unfold Copy.pk; ring
    rw [r] at h1 h2 ⊢; exact cvx (by positivity) w0 w1 h1 h2
  -- in `e`
  have s2 : ∀ y ∈ ({z0, z1} : Set ℝ), f * Copy.pk b g e y - (κ + κ' * w) ≤ δ := fun y hy => by
    have h1 := s1 y hy α β (h v0 (by simp) y hy).1 (h v1 (by simp) y hy).1
    have h2 := s1 y hy α' β' (h v0 (by simp) y hy).2 (h v1 (by simp) y hy).2
    have r : ∀ e, f * Copy.pk b g e y - (κ + κ' * w) = f * (b + b ^ 2 * (g - b)⁻¹) * e ^ 2 + -(f * (2 * y * (1 + b * (g - b)⁻¹))) * e + (f * (y ^ 2 * (g - b)⁻¹) - (κ + κ' * w)) := fun e => by unfold Copy.pk; ring
    rw [r] at h1 h2 ⊢; exact cvx (by positivity) e0 e1 h1 h2
  have h1 := s2 z0 (by simp)
  have h2 := s2 z1 (by simp)
  have r : ∀ z, f * Copy.pk b g e z - (κ + κ' * w) = f * (g - b)⁻¹ * z ^ 2 + -(f * (2 * e * (1 + b * (g - b)⁻¹))) * z + (f * ((b + b ^ 2 * (g - b)⁻¹) * e ^ 2) - (κ + κ' * w)) := fun z => by unfold Copy.pk; ring
  rw [r] at h1 h2 ⊢; exact cvx (by positivity) hz0 hz1 h1 h2

end
end Every.Band.Grid
