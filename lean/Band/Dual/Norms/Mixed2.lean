import Band.Dual.Norms.Mixed

/-! # `Mixed`: the far range and the two together -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C e κ q c : ℝ} {v : Fin n → ℝ} {M : Mo}

/-- All odd mixed pairs. -/
def Px (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) := univ.filter fun P => Odd P.1.card ∧ P.2.Nonempty ∧ Disjoint P.1 P.2

theorem mix_farpt (m1 : 1 ≤ m) (κ0 : 0 ≤ κ) (hκ : (1 - 1 / m) * (κ - 1) = c) (hc : 1 ≤ c) (hv : ∑ i, v i ^ 2 = 1) {x : ℝ} (x0 : 0 < x) :
    ∑ P ∈ Px n, 2 ^ (P.1.card - 1) * (κ ^ P.2.card * ((∏ i ∈ P.1, v i) * (x ^ (P.1.card - 1) * GX m v P.1 P.2 x)) ^ 2) ≤ (√(1 / 2) * exp ((1 + c) * x ^ 2 / 2) / x) ^ 2 := by
  have k : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, 2 ^ S.card * (κ ^ T.card * ((∏ i ∈ S, x * v i) * GX m v S T x) ^ 2) ≤ exp ((1 + c) * x ^ 2 / 2) ^ 2 := by
    rw [sum_all, ← exp_unit hv]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have := far_coord m1 (by positivity : 0 ≤ v i ^ 2 * x ^ 2) hκ hc
    linarith [show 2 * (x * v i) ^ 2 * Tl m (v i ^ 2 * x ^ 2) ^ 2 = 2 * (v i ^ 2 * x ^ 2) * Tl m (v i ^ 2 * x ^ 2) ^ 2 by ring]
  have k2 : ∑ P ∈ Px n, 2 ^ P.1.card * (κ ^ P.2.card * ((∏ i ∈ P.1, x * v i) * GX m v P.1 P.2 x) ^ 2) ≤ exp ((1 + c) * x ^ 2 / 2) ^ 2 := by
    refine le_trans ?_ k
    have e : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n) with Disjoint S T, 2 ^ S.card * (κ ^ T.card * ((∏ i ∈ S, x * v i) * GX m v S T x) ^ 2) =
        ∑ P : Finset (Fin n) × Finset (Fin n) with Disjoint P.1 P.2, 2 ^ P.1.card * (κ ^ P.2.card * ((∏ i ∈ P.1, x * v i) * GX m v P.1 P.2 x) ^ 2) := by
      rw [sum_filter, Fintype.sum_prod_type]; exact sum_congr rfl fun S _ => by rw [sum_filter]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => by positivity
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hP).2.2.2⟩
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow, sq_sqrt (by norm_num), sum_mul]
  have e2 : ∑ P ∈ Px n, 2 ^ (P.1.card - 1) * (κ ^ P.2.card * ((∏ i ∈ P.1, v i) * (x ^ (P.1.card - 1) * GX m v P.1 P.2 x)) ^ 2) * x ^ 2 =
      1 / 2 * ∑ P ∈ Px n, 2 ^ P.1.card * (κ ^ P.2.card * ((∏ i ∈ P.1, x * v i) * GX m v P.1 P.2 x) ^ 2) := by
    rw [mul_sum]; refine sum_congr rfl fun P hP => ?_
    obtain ⟨l, hl⟩ := (mem_filter.1 hP).2.1
    rw [prod_mul_distrib, prod_const, hl, Nat.add_sub_cancel]; ring
  rw [e2]; linarith

theorem mix_far (hW : Continuous M.W) (hT : TailB M (1 + c)) (m1 : 1 ≤ m) (κ0 : 0 < κ) (hκ : (1 - 1 / m) * (κ - 1) = c) (hc : 1 ≤ c) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) :
    (∀ P ∈ Px n, IntegrableOn (xI M.W m v P) (Fr C (B4 v))) ∧
    ∑ P ∈ Px n, (√2 ^ (P.1.card - 1) * (√κ ^ P.2.card * ∫ x in Fr C (B4 v), xI M.W m v P x)) ^ 2 ≤ (√(B4 v) * (M.tl (1 + c) √C * √(1 / 2))) ^ 2 := by
  have K := Ko_pos
  have Y := Yo_pos
  have B0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have b0 := sqrt_pos.2 B0
  have c0 := sqrt_pos.2 C0
  have sub := Fr_sub B0 hB
  have Rm := Fr_meas C (B4 v)
  obtain ⟨i, t⟩ := hT
  have j := i.mono_set sub
  have h2 : 0 < √(1 / 2 : ℝ) := sqrt_pos.2 (by norm_num)
  set g : ℝ → ℝ := fun x => √(1 / 2) * √(B4 v) * (2 * Ko / (Yo * √C)) * (x * |M.W x| * exp ((1 + c) * x ^ 2 / 2)) with hg
  have gi : IntegrableOn g (Fr C (B4 v)) := j.const_mul _
  have g0 (x : ℝ) (hx : x ∈ Fr C (B4 v)) : 0 ≤ g x := by have : 0 < x := hx.1; positivity
  have sq2 (a b : ℕ) (y : ℝ) : (√2 ^ a * (√κ ^ b * y)) ^ 2 = 2 ^ a * (κ ^ b * y ^ 2) := by rw [sqk (by norm_num), sqk κ0.le]
  have pt (x : ℝ) (hx : x ∈ Fr C (B4 v)) : ∑ P ∈ Px n, (√2 ^ (P.1.card - 1) * (√κ ^ P.2.card * xI M.W m v P x)) ^ 2 ≤ g x ^ 2 := by
    have x0 : 0 < x := hx.1
    have k := mix_farpt m1 κ0.le hκ hc hv x0
    have e1 : ∑ P ∈ Px n, (√2 ^ (P.1.card - 1) * (√κ ^ P.2.card * xI M.W m v P x)) ^ 2 = (Ko * |M.W x|) ^ 2 * ∑ P ∈ Px n, 2 ^ (P.1.card - 1) * (κ ^ P.2.card * ((∏ i ∈ P.1, v i) * (x ^ (P.1.card - 1) * GX m v P.1 P.2 x)) ^ 2) := by
      rw [mul_sum]; exact sum_congr rfl fun P _ => by rw [sq2, xI, mul_pow Ko |M.W x|, sq_abs]; ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : 1 / x ≤ √(B4 v) * x / (Yo * √C) := by
      rw [div_le_div_iff₀ x0 (by positivity)]; nlinarith [hx.2]
    have h3 : 0 ≤ Ko * |M.W x| * √(1 / 2) * exp ((1 + c) * x ^ 2 / 2) := by positivity
    calc _ = Ko * |M.W x| * √(1 / 2) * exp ((1 + c) * x ^ 2 / 2) * (1 / x) := by ring
      _ ≤ Ko * |M.W x| * √(1 / 2) * exp ((1 + c) * x ^ 2 / 2) * (√(B4 v) * x / (Yo * √C)) := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ 2 * (Ko * |M.W x| * √(1 / 2) * exp ((1 + c) * x ^ 2 / 2) * (√(B4 v) * x / (Yo * √C))) := by
        have : 0 ≤ Ko * |M.W x| * √(1 / 2) * exp ((1 + c) * x ^ 2 / 2) * (√(B4 v) * x / (Yo * √C)) := by positivity
        linarith
      _ = _ := by rw [hg]; ring
  have fi (P) (hP : P ∈ Px n) : IntegrableOn (fun x => √2 ^ (P.1.card - 1) * (√κ ^ P.2.card * xI M.W m v P x)) (Fr C (B4 v)) := by
    refine Integrable.mono' gi (((xI_cont hW m v P).const_mul _).const_mul _).aestronglyMeasurable ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => ?_))
    rw [norm_eq_abs]
    exact abs_le_of_sq_le_sq ((single_le_sum (f := fun P => (√2 ^ (P.1.card - 1) * (√κ ^ P.2.card * xI M.W m v P x)) ^ 2) (fun _ _ => sq_nonneg _) hP).trans (pt x hx)) (g0 x hx)
  refine ⟨fun P hP => ?_, ?_⟩
  · refine IntegrableOn.congr_fun ((fi P hP).const_mul (1 / (√2 ^ (P.1.card - 1) * √κ ^ P.2.card))) (fun x _ => ?_) Rm
    have := (pow_pos (sqrt_pos.2 κ0) P.2.card).ne'
    have := (pow_pos (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) (P.1.card - 1)).ne'
    field_simp
  · have k := mink (μ := volume.restrict (Fr C (B4 v))) (Px n) (f := fun P x => √2 ^ (P.1.card - 1) * (√κ ^ P.2.card * xI M.W m v P x)) (g := g) fi gi ((ae_restrict_iff' Rm).2 (.of_forall g0)) ((ae_restrict_iff' Rm).2 (.of_forall pt))
    simp only [integral_const_mul] at k
    refine k.trans (pow_le_pow_left₀ (setIntegral_nonneg Rm g0) ?_ 2)
    have mo : ∫ x in Fr C (B4 v), x * |M.W x| * exp ((1 + c) * x ^ 2 / 2) ≤ ∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp ((1 + c) * x ^ 2 / 2) := by
      refine setIntegral_mono_set i ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)) (.of_forall sub)
      have : (15 / 4 : ℝ) < x := hx
      have : 0 < x := by linarith
      simp only [Pi.zero_apply]; positivity
    rw [hg, integral_const_mul]
    calc _ ≤ √(1 / 2) * √(B4 v) * (2 * Ko / (Yo * √C)) * ∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp ((1 + c) * x ^ 2 / 2) := mul_le_mul_of_nonneg_left mo (by positivity)
      _ = √(1 / 2) * √(B4 v) * (2 * Ko / (Yo * √C) * ∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp ((1 + c) * x ^ 2 / 2)) := by ring
      _ ≤ √(1 / 2) * √(B4 v) * M.tl (1 + c) √C := mul_le_mul_of_nonneg_left (t √C c0) (by positivity)
      _ = _ := by ring

/-- `Mixed`, from bounds in each degree. -/
theorem mix_assemble (hW : Continuous M.W) (hT : TailB M (1 + c)) (m1 : 1 ≤ m) (κ0 : 0 < κ) (hκ : (1 - 1 / m) * (κ - 1) = c) (hc : 1 ≤ c) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C)
    {t : ℕ → ℝ} (t0 : ∀ l, 0 ≤ t l) (h1 : ∀ l, ∀ P ∈ Pl n (2 * l + 1), IntegrableOn (xI M.W m v P) (Nr C (B4 v)))
    (h2 : ∀ l, 2 ^ (2 * l) * ∑ P ∈ Pl n (2 * l + 1), (√κ ^ P.2.card * ∫ x in Nr C (B4 v), xI M.W m v P x) ^ 2 ≤ B4 v * t l) :
    ∑ P ∈ Px n, 2 ^ (P.1.card - 1) * (κ ^ P.2.card * (∫ x in Set.Ioi (0 : ℝ), xI M.W m v P x) ^ 2) ≤ (√(∑ l ∈ range (n + 1), t l) + M.tl (1 + c) √C * √(1 / 2)) ^ 2 * B4 v := by
  have B0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have tl0 := tl_nonneg hT (sqrt_pos.2 C0)
  obtain ⟨f1, f2⟩ := mix_far hW hT m1 κ0 hκ hc hv hB
  have sq2 (a b : ℕ) (y : ℝ) : (√2 ^ a * (√κ ^ b * y)) ^ 2 = 2 ^ a * (κ ^ b * y ^ 2) := by rw [sqk (by norm_num), sqk κ0.le]
  have n2 : ∑ P ∈ Px n, (√2 ^ (P.1.card - 1) * (√κ ^ P.2.card * ∫ x in Nr C (B4 v), xI M.W m v P x)) ^ 2 ≤ (√(B4 v) * √(∑ l ∈ range (n + 1), t l)) ^ 2 := by
    rw [mul_pow, sq_sqrt B0.le, sq_sqrt (sum_nonneg fun l _ => t0 l), mul_sum]
    have dj : (range (n + 1) : Set ℕ).PairwiseDisjoint fun l => Pl n (2 * l + 1) := fun a _ b _ hab =>
      disjoint_left.2 fun P h h' => hab (by have := (mem_filter.1 h).2.1; have := (mem_filter.1 h').2.1; omega)
    have sb : Px n ⊆ (range (n + 1)).biUnion fun l => Pl n (2 * l + 1) := fun P hP => by
      obtain ⟨⟨l, hl⟩, h⟩ := (mem_filter.1 hP).2
      have : P.1.card ≤ n := by simpa using card_le_univ P.1
      exact mem_biUnion.2 ⟨l, mem_range.2 (by omega), mem_filter.2 ⟨mem_univ _, hl, h⟩⟩
    refine (sum_le_sum_of_subset_of_nonneg sb fun P _ _ => sq_nonneg _).trans ?_
    rw [sum_biUnion dj]
    refine sum_le_sum fun l _ => le_trans (le_of_eq ?_) (h2 l)
    rw [mul_sum]
    exact sum_congr rfl fun P hP => by rw [sqk (by norm_num), (mem_filter.1 hP).2.1, Nat.add_sub_cancel]
  have k := tri (Px n) (by positivity) (by positivity) n2 f2
  have e : (√(B4 v) * √(∑ l ∈ range (n + 1), t l) + √(B4 v) * (M.tl (1 + c) √C * √(1 / 2))) ^ 2 = (√(∑ l ∈ range (n + 1), t l) + M.tl (1 + c) √C * √(1 / 2)) ^ 2 * B4 v := by
    rw [← mul_add, mul_pow, sq_sqrt B0.le]; ring
  rw [e] at k
  refine le_trans (le_of_eq (sum_congr rfl fun P hP => ?_)) k
  obtain ⟨⟨l, hl⟩, h⟩ := (mem_filter.1 hP).2
  have i1 := h1 l P (mem_filter.2 ⟨mem_univ _, hl, h⟩)
  rw [split C (B4 v), setIntegral_union (disj _ _) (Fr_meas _ _) i1 (f1 P hP), ← mul_add, ← mul_add, sq2]

end
end Every.Band.Dual.Nrm
