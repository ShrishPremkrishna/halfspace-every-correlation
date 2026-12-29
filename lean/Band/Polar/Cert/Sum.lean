import Band.Polar.Cert.Good

/-! # The sum over the slopes, and `Polar` on a cell from the check -/
noncomputable section
namespace Band.Cert
open Real MeasureTheory Set

/-- The step function: `f i` on `(i/128,(i+1)/128]`. -/
def stp (f : ℕ → ℝ) (a : ℝ) : ℝ := f (⌈a*128⌉₊-1)

lemma stp_eq {f : ℕ → ℝ} {k : ℕ} {a : ℝ} (h : (k:ℝ)/128 < a) (h' : a ≤ ((k:ℝ)+1)/128) : stp f a = f k := by
  have : ⌈a*128⌉₊ = k+1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    rw [div_lt_iff₀ (by norm_num)] at h
    rw [le_div_iff₀ (by norm_num)] at h'
    simpa using ⟨h,h'⟩
  unfold stp; rw [this]; rfl

lemma idx {a : ℝ} (h : 0 < a) (h' : a ≤ 1) : ∃ i : ℕ, i < 128 ∧ (i:ℝ)/128 < a ∧ a ≤ ((i:ℝ)+1)/128 := by
  have p : 0 < ⌈a*128⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have q : ⌈a*128⌉₊ ≤ 128 := Nat.ceil_le.mpr (by push_cast; linarith)
  have e : ((⌈a*128⌉₊-1 : ℕ):ℝ) = ⌈a*128⌉₊-1 := by rw [Nat.cast_sub p]; simp
  refine ⟨⌈a*128⌉₊-1,by omega,?_,?_⟩
  · rw [div_lt_iff₀ (by norm_num),e]; linarith [Nat.ceil_lt_add_one (show 0 ≤ a*128 by positivity)]
  · rw [le_div_iff₀ (by norm_num),e]; linarith [Nat.le_ceil (a*128)]

variable {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
include hf
lemma stp_int : IntegrableOn (fun a => stp f a/(1+a^2)) (Ioc 0 1) := by
  have m : Measurable fun a => stp f a/(1+a^2) := by
    have : Measurable (stp f) := (measurable_from_nat (f := fun k => f (k-1))).comp (Nat.measurable_ceil.comp (measurable_id.mul_const 128))
    exact this.div (by fun_prop)
  refine Measure.integrableOn_of_bounded (M := ∑ i ∈ Finset.range 128, f i) (by simp) m.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun a ha => ?_))
  obtain ⟨i,hi,h1,h2⟩ := idx ha.1 ha.2
  rw [stp_eq h1 h2,norm_of_nonneg (div_nonneg (hf i) (by positivity))]
  exact (div_le_self (hf i) (by linarith [sq_nonneg a])).trans
    (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.mpr hi))

lemma stp_sum (k : ℕ) (hk : k ≤ 128) :
    ∫ a in Ioc (0:ℝ) (k/128), stp f a/(1+a^2) ≤ ∑ i ∈ Finset.range k, f i*128/(128*128+i*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have k1 : ((k:ℝ)+1)/128 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast hk
    have a1 : (k:ℝ)/128 ≤ ((k:ℝ)+1)/128 := by gcongr; linarith
    have I := stp_int hf
    have I2 : IntegrableOn (fun a => stp f a/(1+a^2)) (Ioc ((k:ℝ)/128) ((k+1)/128)) :=
      I.mono_set (Ioc_subset_Ioc (by positivity) k1)
    rw [Finset.sum_range_succ,Nat.cast_succ,← Ioc_union_Ioc_eq_Ioc (show (0:ℝ) ≤ k/128 by positivity) a1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (I.mono_set (Ioc_subset_Ioc le_rfl (a1.trans k1))) I2]
    refine add_le_add (ih (by omega)) ?_
    have h : ∫ a in Ioc ((k:ℝ)/128) ((k+1)/128), stp f a/(1+a^2) ≤ ∫ _ in Ioc ((k:ℝ)/128) ((k+1)/128), f k/(1+((k:ℝ)/128)^2) := by
      refine setIntegral_mono_on I2 (integrableOn_const (by simp)) measurableSet_Ioc fun a ha => ?_
      rw [stp_eq ha.1 ha.2]
      have := pow_le_pow_left₀ (by positivity) ha.1.le 2
      exact div_le_div_of_nonneg_left (hf k) (by positivity) (by linarith)
    refine h.trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Ioc_of_le a1,smul_eq_mul]
    field_simp; ring
omit hf

lemma sumU_eq (g : ℕ → ℕ) (k : ℕ) : sumU g k = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ,← ih]; rfl
lemma allU_spec {g : ℕ → Bool} : ∀ {k : ℕ}, allU g k = true → ∀ i < k, g i = true
  | 0, _, i, hi => absurd hi (by omega)
  | k+1, h, i, hi => by
    simp only [allU,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
    · exact allU_spec h.2 i h'
    · exact h.1

lemma q_ge {i : ℕ} {a : ℝ} (hi : i < 128) (a1 : a ≤ 1) (h : (i:ℝ)/128 < a) : 2*(i:ℝ)*128/(128*128+i*i) ≤ 2*a/(1+a^2) := by
  rw [div_lt_iff₀ (by norm_num)] at h
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have a0 : 0 < a := by linarith
  have i1 : (i:ℝ) ≤ 128 := by exact_mod_cast hi.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (i:ℝ)*a ≤ 128 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr this)]
lemma q_le {i : ℕ} {a : ℝ} (hi : i < 128) (a0 : 0 < a) (h : a ≤ ((i:ℝ)+1)/128) : 2*a/(1+a^2) ≤ 2*((i:ℝ)+1)*128/(128*128+(i+1)*(i+1)) := by
  rw [le_div_iff₀ (by norm_num)] at h
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have i1 : (i:ℝ)+1 ≤ 128 := by exact_mod_cast hi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((i:ℝ)+1)*a ≤ 128 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr this)]
lemma pi_sq : 4 ≤ 0.405285*π^2 := by nlinarith [pi_gt_d6]
lemma last {X M : ℝ} {R : ℕ} (n : 0 < M) (t : 4052850*X ≤ R*M) : 0.405285*(X/M) ≤ (R:ℝ)/10^7 := by
  rw [mul_div_assoc',div_le_div_iff₀ n (by norm_num)]
  linarith

/-- **The inverse bound on a cell**, from the check on natural numbers. -/
theorem polar_cell {l u c s d100 R : ℕ} {ρ : ℚ} (row : Row ρ ((d100:ℚ)/100)) (hρ : (u:ℚ)/1000 ≤ ρ) (h5 : 500 ≤ l) (h9 : u ≤ 900)
    (hc0 : 0 < c) (hc : c ≤ 3000) (h : chk l u c s d100 R = true) {r : ℝ} (hl : (l:ℝ)/1000 ≤ r) (hu : r ≤ (u:ℝ)/1000) :
    Polar r ((c:ℝ)/10^5) ((R:ℝ)/10^7) := by
  intro n v hv hBC
  simp only [chk,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨hs,ok⟩,tab⟩ := h
  have l5 : (500:ℝ) ≤ l := by exact_mod_cast h5
  have r5 : 1/2 ≤ r := by linarith
  have hr : r ≤ (ρ:ℝ) := hu.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hρ)
  set B := ∑ i, v i^4 with hB
  have B0 : 0 < B := by
    obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => v i^2) (by rw [hv]; exact one_ne_zero)
    refine Finset.sum_pos' (fun i _ => by positivity) ⟨i,Finset.mem_univ i,?_⟩
    have : v i ≠ 0 := fun h => hi (by simp [h])
    positivity
  have D0 : 0 ≤ ∑ i, v i^6 := Finset.sum_nonneg fun i _ => by positivity
  have hD : ∑ i, v i^6 ≤ √B*B := by
    rw [hB,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : v i^2 ≤ √B := le_sqrt_of_sq_le (by
      rw [← pow_mul]; exact Finset.single_le_sum (f := fun i => v i^4) (fun j _ => by positivity) (Finset.mem_univ i))
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v i^4 by positivity)
    rw [← hB]; linarith
  set F : ℕ → ℝ := fun i => (cellU l u c s d100 i : ℕ)/N with hF
  have F0 : ∀ i, 0 ≤ F i := fun i => div_nonneg (Nat.cast_nonneg _) N0.le
  have hS := stp_sum F0 128 le_rfl
  rw [show (((128:ℕ):ℝ)/128) = 1 by norm_num] at hS
  have P := polar_of row r5 hr hv (stp_int F0) hS (fun a a0 a1 => by
    obtain ⟨i,hi,i1,i2⟩ := idx a0 a1
    rw [stp_eq i1 i2]
    have := good_cell (s := s) (d100 := d100) (i := i) (q := 2*a/(1+a^2)) (D := ∑ i, v i^6) hl hu r5 h9
      (q_ge hi a1 i1) (q_le hi a0 i2)
      (by positivity) (by rw [div_le_one (by positivity)]; linarith [sq_nonneg (a-1)]) B0 hc0 hc
      (by rw [show (100000:ℝ) = 10^5 by norm_num]; exact hBC) hs D0 hD (allU_spec ok i hi)
    push_cast
    exact this)
  refine P.trans (add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) B0.le) _)
  rw [sumU_eq] at tab
  have t : (4052850:ℝ)*∑ i ∈ Finset.range 128, ((du (cellU l u c s d100 i*128) (128*128+i*i) : ℕ):ℝ) ≤ R*N := by exact_mod_cast tab
  have m : ∑ i ∈ Finset.range 128, F i*128/(128*128+(i:ℝ)*i) ≤ (∑ i ∈ Finset.range 128, ((du (cellU l u c s d100 i*128) (128*128+i*i) : ℕ):ℝ))/N := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [le_div_iff₀ N0]
    refine le_trans (le_of_eq ?_) (div_up _ _)
    have := N0.ne'
    simp only [hF]; push_cast; field_simp; norm_num
  have p : 4/π^2 ≤ 0.405285 := by
    rw [div_le_iff₀ (by positivity)]
    exact pi_sq
  have s0 : 0 ≤ ∑ i ∈ Finset.range 128, F i*128/(128*128+(i:ℝ)*i) := Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (F0 i) (by norm_num)) (by positivity)
  refine (mul_le_mul p m s0 (by norm_num)).trans ?_
  exact last N0 t
end Band.Cert
