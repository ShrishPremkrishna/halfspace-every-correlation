import Band.Dual.Norms.Level
import Band.Dual.Norms.Far

/-! # `Pure`: the near degrees and the far range together -/
namespace Every.Band.Dual.Nrm
open Real Finset MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C q : ℝ} {v : Fin n → ℝ}

/-- The integrand of the error at `S`. -/
def eI (W : ℝ → ℝ) (m : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) : ℝ :=
  Ko * ((∏ i ∈ S, v i) * (W x * (x ^ (S.card - 1) * (GX m v S ∅ x - 1))))

theorem eI_cont {W : ℝ → ℝ} (hW : Continuous W) (m : ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) : Continuous (eI W m v S) := by
  have := GX_cont m v S ∅
  unfold eI; fun_prop

/-- The far range. -/
def Fr (C B : ℝ) : Set ℝ := {x | 0 < x ∧ Yo * √C < x ^ 2 * √B}
theorem Fr_meas (C B : ℝ) : MeasurableSet (Fr C B) := by
  have a : MeasurableSet {x : ℝ | 0 < x} := measurableSet_lt measurable_const measurable_id
  have b : MeasurableSet {x : ℝ | Yo * √C < x ^ 2 * √B} := measurableSet_lt measurable_const (by fun_prop)
  exact a.inter b
theorem split (C B : ℝ) : Set.Ioi (0 : ℝ) = Nr C B ∪ Fr C B := by
  ext x; simp only [Nr, Fr, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · intro h; rcases le_or_gt (x ^ 2 * √B) (Yo * √C) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  · rintro (h | h) <;> exact h.1
theorem disj (C B : ℝ) : Disjoint (Nr C B) (Fr C B) := by
  rw [Set.disjoint_left]; intro x h h'; exact absurd h.2 (not_le.2 h'.2)

theorem Fr_sub {B : ℝ} (hB0 : 0 < B) (hB : B ≤ C) : Fr C B ⊆ Set.Ioi (15 / 4) := by
  intro x hx
  have b0 := sqrt_pos.2 hB0
  have bc := sqrt_le_sqrt hB
  have : Yo < x ^ 2 := by
    by_contra! h
    have := hx.2
    have h1 := mul_le_mul h bc b0.le Yo_pos.le
    linarith
  rw [Yo] at this
  exact lt_of_pow_lt_pow_left₀ 2 hx.1.le this

theorem far_int {M : Mo} (hW : Continuous M.W) (hT : TailB M q) (hm : 1 ≤ m) (hq : 1 ≤ q) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C)
    (𝒟 : Finset (Finset (Fin n))) (h𝒟 : ∀ S ∈ 𝒟, S.Nonempty) :
    (∀ S ∈ 𝒟, IntegrableOn (eI M.W m v S) (Fr C (B4 v))) ∧
    ∑ S ∈ 𝒟, (√q ^ (S.card - 1) * ∫ x in Fr C (B4 v), eI M.W m v S x) ^ 2 ≤ (√(B4 v) * M.tl q √C) ^ 2 := by
  have K := Ko_pos
  have Y := Yo_pos
  have B0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have b0 := sqrt_pos.2 B0
  have c0 := sqrt_pos.2 C0
  have q0 : 0 < √q := sqrt_pos.2 (by linarith)
  have sub := Fr_sub B0 hB
  have Rm := Fr_meas C (B4 v)
  obtain ⟨i, t⟩ := hT
  have j := i.mono_set sub
  set g : ℝ → ℝ := fun x => 2 * Ko / (Yo * √C) * √(B4 v) * (x * |M.W x| * exp (q * x ^ 2 / 2)) with hg
  have gi : IntegrableOn g (Fr C (B4 v)) := j.const_mul _
  have g0 (x : ℝ) (hx : x ∈ Fr C (B4 v)) : 0 ≤ g x := by have : 0 < x := hx.1; positivity
  have pt (x : ℝ) (hx : x ∈ Fr C (B4 v)) : ∑ S ∈ 𝒟, (√q ^ (S.card - 1) * eI M.W m v S x) ^ 2 ≤ g x ^ 2 := by
    have x0 : 0 < x := hx.1
    have k := far hm hq hv x0 𝒟 h𝒟
    have e : ∑ S ∈ 𝒟, (√q ^ (S.card - 1) * eI M.W m v S x) ^ 2 = (Ko * |M.W x|) ^ 2 * ∑ S ∈ 𝒟, (√q ^ (S.card - 1) * ((∏ i ∈ S, v i) * (x ^ (S.card - 1) * (GX m v S ∅ x - 1)))) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun S _ => by rw [eI, mul_pow Ko, sq_abs]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : 1 / x ≤ √(B4 v) * x / (Yo * √C) := by
      rw [div_le_div_iff₀ x0 (by positivity)]; nlinarith [hx.2]
    calc _ = 2 * Ko * |M.W x| * exp (q * x ^ 2 / 2) * (1 / x) := by ring
      _ ≤ 2 * Ko * |M.W x| * exp (q * x ^ 2 / 2) * (√(B4 v) * x / (Yo * √C)) := by gcongr
      _ = _ := by rw [hg]; ring
  have fi (S) (hS : S ∈ 𝒟) : IntegrableOn (fun x => √q ^ (S.card - 1) * eI M.W m v S x) (Fr C (B4 v)) := by
    refine Integrable.mono' gi ((eI_cont hW m v S).const_mul _).aestronglyMeasurable ((ae_restrict_iff' Rm).2 (.of_forall fun x hx => ?_))
    rw [norm_eq_abs]
    exact abs_le_of_sq_le_sq ((single_le_sum (f := fun S => (√q ^ (S.card - 1) * eI M.W m v S x) ^ 2) (fun _ _ => sq_nonneg _) hS).trans (pt x hx)) (g0 x hx)
  refine ⟨fun S hS => ?_, ?_⟩
  · refine IntegrableOn.congr_fun ((fi S hS).const_mul (1 / √q ^ (S.card - 1))) (fun x _ => ?_) Rm
    have := (pow_pos q0 (S.card - 1)).ne'
    field_simp
  · have k := mink (μ := volume.restrict (Fr C (B4 v))) 𝒟 (f := fun S x => √q ^ (S.card - 1) * eI M.W m v S x) (g := g) fi gi ((ae_restrict_iff' Rm).2 (.of_forall g0)) ((ae_restrict_iff' Rm).2 (.of_forall pt))
    simp only [integral_const_mul] at k
    refine k.trans (pow_le_pow_left₀ (setIntegral_nonneg Rm g0) ?_ 2)
    have t' := t √C c0
    have mo : ∫ x in Fr C (B4 v), x * |M.W x| * exp (q * x ^ 2 / 2) ≤ ∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp (q * x ^ 2 / 2) := by
      refine setIntegral_mono_set i ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)) (.of_forall sub)
      have : (15 / 4 : ℝ) < x := hx
      have : 0 < x := by linarith
      simp only [Pi.zero_apply]; positivity
    rw [hg, integral_const_mul]
    calc _ ≤ 2 * Ko / (Yo * √C) * √(B4 v) * ∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp (q * x ^ 2 / 2) := mul_le_mul_of_nonneg_left mo (by positivity)
      _ = √(B4 v) * (2 * Ko / (Yo * √C) * ∫ x in Set.Ioi (15 / 4 : ℝ), x * |M.W x| * exp (q * x ^ 2 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t' b0.le

/-- `Pure`, from bounds in each degree. -/
theorem assemble {M : Mo} (hW : Continuous M.W) (hT : TailB M q) (tl0 : 0 ≤ M.tl q √C) (hm : 1 ≤ m) (hq : 1 ≤ q) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C)
    (Λ : Finset ℕ) {t : ℕ → ℝ} (t0 : ∀ l, 0 ≤ t l)
    (h1 : ∀ l, ∀ S : Finset (Fin n), S.card = 2 * l + 1 → IntegrableOn (eI M.W m v S) (Nr C (B4 v)))
    (h2 : ∀ l, q ^ (2 * l) * lv (2 * l + 1) (fun S => nE M.W (Nr C (B4 v)) m v S ^ 2) ≤ B4 v * t l)
    (𝒟 : Finset (Finset (Fin n))) (h𝒟 : ∀ S ∈ 𝒟, ∃ l ∈ Λ, S.card = 2 * l + 1) :
    ∑ S ∈ 𝒟, q ^ (S.card - 1) * (∫ x in Set.Ioi (0 : ℝ), eI M.W m v S x) ^ 2 ≤ (√(∑ l ∈ Λ, t l) + M.tl q √C) ^ 2 * B4 v := by
  have B0 := B4_pos hv
  have q0 : 0 ≤ q := by linarith
  obtain ⟨f1, f2⟩ := far_int hW hT hm hq hv hB 𝒟 fun S hS => by obtain ⟨l, -, h⟩ := h𝒟 S hS; exact card_pos.1 (by omega)
  have sq' (k : ℕ) (a : ℝ) : (√q ^ k * a) ^ 2 = q ^ k * a ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, sq_sqrt q0]
  have n2 : ∑ S ∈ 𝒟, (√q ^ (S.card - 1) * nE M.W (Nr C (B4 v)) m v S) ^ 2 ≤ (√(B4 v) * √(∑ l ∈ Λ, t l)) ^ 2 := by
    rw [mul_pow, sq_sqrt B0.le, sq_sqrt (sum_nonneg fun l _ => t0 l), mul_sum]
    have dj : (Λ : Set ℕ).PairwiseDisjoint fun l => powersetCard (2 * l + 1) (univ : Finset (Fin n)) := fun a _ b _ hab =>
      disjoint_left.2 fun S h h' => hab (by have := (mem_powersetCard.1 h).2; have := (mem_powersetCard.1 h').2; omega)
    have sb : 𝒟 ⊆ Λ.biUnion fun l => powersetCard (2 * l + 1) (univ : Finset (Fin n)) := fun S hS => by
      obtain ⟨l, hl, h⟩ := h𝒟 S hS
      exact mem_biUnion.2 ⟨l, hl, mem_powersetCard.2 ⟨subset_univ _, h⟩⟩
    refine (sum_le_sum_of_subset_of_nonneg sb fun S _ _ => sq_nonneg _).trans ?_
    rw [sum_biUnion dj]
    refine sum_le_sum fun l _ => le_trans (le_of_eq ?_) (h2 l)
    rw [lv, mul_sum]
    exact sum_congr rfl fun S hS => by rw [sq', (mem_powersetCard.1 hS).2, Nat.add_sub_cancel]
  have k := tri 𝒟 (by positivity) (mul_nonneg (sqrt_nonneg _) tl0) n2 f2
  have e : (√(B4 v) * √(∑ l ∈ Λ, t l) + √(B4 v) * M.tl q √C) ^ 2 = (√(∑ l ∈ Λ, t l) + M.tl q √C) ^ 2 * B4 v := by
    rw [← mul_add, mul_pow, sq_sqrt B0.le]; ring
  rw [e] at k
  refine le_trans (le_of_eq (sum_congr rfl fun S hS => ?_)) k
  obtain ⟨l, -, h⟩ := h𝒟 S hS
  have i1 : IntegrableOn (eI M.W m v S) (Nr C (B4 v)) := h1 l S h
  rw [split C (B4 v), setIntegral_union (disj _ _) (Fr_meas _ _) i1 (f1 S hS), ← mul_add, sq']; rfl

end
end Every.Band.Dual.Nrm
