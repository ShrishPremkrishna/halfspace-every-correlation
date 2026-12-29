import Band.Dual.Norms.Link
import Band.Dual.Norms.NearO
import Band.Dual.Norms.Ratio

/-! # `Pure` -/
namespace Every.Band.Dual.Nrm
open Real Finset Noise MeasureTheory Every.Erasure
noncomputable section
variable {n : ℕ} {m C q r : ℝ} {v : Fin n → ℝ} {M : Mo}

theorem tl_nonneg (hT : TailB M q) {s : ℝ} (hs : 0 < s) : 0 ≤ M.tl q s := by
  have K := Ko_pos
  have Y := Yo_pos
  refine le_trans (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_)) (hT.2 s hs)
  have : (15 / 4 : ℝ) < x := hx
  have : 0 < x := by linarith
  positivity

/-- What a weight needs. -/
structure Use (M : Mo) (q C : ℝ) : Prop where
  c : Continuous M.W
  g : Good M
  t : TailB M q
  z : 0 ≤ M.Z
  r0 : Rec M 0
  q1 : 1 ≤ q

theorem ord_core (U : Use M q C) (r1 : Rec M (4 * √C / 3)) (hz : 4 * √C / 3 * M.Z < 1) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (hC : C ≤ 0.005)
    (hρ : q * (M.Z / (1 - 4 * √C / 3 * M.Z)) * As √C ≤ 0.72) :
    ∑ S : Finset (Fin n) with 3 ≤ S.card ∧ Odd S.card, q ^ (S.card - 1) * (∫ x in Set.Ioi (0 : ℝ), eI M.W 1 v S x) ^ 2 ≤ nO M C q ^ 2 * B4 v ∧
    ∑ i, (∫ x in Set.Ioi (0 : ℝ), eI M.W 1 v {i} x) ^ 2 ≤ nO1 M C q ^ 2 * B4 v := by
  have b0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have q0 : 0 ≤ q := by linarith [U.q1]
  have t0 := tl_nonneg U.t (sqrt_pos.2 C0)
  have near (l : ℕ) := near_ord (v := v) U.c U.g U.z hv hB hC hz q0 l
  have key := fun Λ 𝒟 h => assemble (v := v) (C := C) (m := 1) U.c U.t t0 le_rfl U.q1 hv hB Λ (fun l => tO_nonneg M C0.le q0 l) (fun l => (near l).1) (fun l => (near l).2) 𝒟 h
  constructor
  · refine (key (Ico 1 (n + 1)) _ fun S hS => ?_).trans ?_
    · obtain ⟨h3, l, hl⟩ := (mem_filter.1 hS).2
      have : S.card ≤ n := by simpa using card_le_univ S
      exact ⟨l, mem_Ico.2 ⟨by omega, by omega⟩, hl⟩
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) b0.le
      rw [nO]
      refine add_le_add (sqrt_le_sqrt ?_) le_rfl
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have g := geom (t := fun l => tO M C q (l + 1)) (ρ := 7 / 8) (c := 8) 12 (fun l => tO_nonneg M C0.le q0 _)
        (fun l hl => ratO U.r0 rfl r1 U.z hz C0.le q0 hρ (by omega)) (by norm_num) (by norm_num) n
      simpa only [add_comm 1] using g
  · have k := key {0} (univ.map ⟨fun i => ({i} : Finset (Fin n)), singleton_injective⟩) fun S hS => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hS
      exact ⟨0, mem_singleton_self 0, by simp⟩
    rw [sum_map, sum_singleton] at k
    simpa [nO1] using k

theorem sp_core (U : Use M q C) (hv : ∑ i, v i ^ 2 = 1) (hB : B4 v ≤ C) (h4 : 4 ≤ m) (h20 : m ≤ 20) (hf : m * √C * Yo ≤ 9.8) (hρ : q * M.Z ≤ 0.6) :
    ∑ S : Finset (Fin n) with Odd S.card, q ^ (S.card - 1) * (∫ x in Set.Ioi (0 : ℝ), eI M.W m v S x) ^ 2 ≤ nS M m C q ^ 2 * B4 v := by
  have b0 := B4_pos hv
  have C0 : 0 < C := by linarith
  have q0 : 0 ≤ q := by linarith [U.q1]
  have t0 := tl_nonneg U.t (sqrt_pos.2 C0)
  have near (l : ℕ) := near_sp (v := v) U.c U.g U.z hv hB h4 h20 hf q0 l
  refine (assemble (v := v) (C := C) (m := m) U.c U.t t0 (by linarith) U.q1 hv hB (range (n + 1)) (fun l => tS_nonneg M C0.le q0 l) (fun l => (near l).1) (fun l => (near l).2) _ fun S hS => ?_).trans ?_
  · obtain ⟨l, hl⟩ := (mem_filter.1 hS).2
    have : S.card ≤ n := by simpa using card_le_univ S
    exact ⟨l, mem_range.2 (by omega), hl⟩
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) b0.le
    rw [nS]
    refine add_le_add (sqrt_le_sqrt ?_) le_rfl
    have m3 : 3 ≤ m := by linarith
    have rt (l : ℕ) (hl : 13 ≤ l) : tS M m C q (l + 1) ≤ 7 / 8 * tS M m C q l := ratS U.r0 m3 U.z C0.le q0 hρ hl
    have g := geom (t := tS M m C q) (ρ := 7 / 8) (c := 8) 13 (tS_nonneg M C0.le q0) rt (by norm_num) (by norm_num) (n + 1)
    exact g

/-! ## Numbers -/

theorem sC (hC : C ≤ 0.005) : √C ≤ 0.0711 := by rw [sqrt_le_left (by norm_num)]; norm_num at hC ⊢; linarith
theorem As_le (hC : C ≤ 0.005) : 1 ≤ As √C ∧ As √C ≤ 1.0676 := by
  have s := sC hC
  have s0 := sqrt_nonneg C
  refine ⟨As_ge s0, ?_⟩
  have e : exp (2 * Yo * √C / 3) ≤ 1.95 := by
    have a : exp (2 * Yo * √C / 3) ≤ exp (2 / 3) := exp_le_exp.2 (by rw [Yo]; linarith)
    have b : exp (2 / 3) ^ 3 = exp 1 ^ 2 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
    have c : exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
    refine a.trans (le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_)
    rw [b]; exact c.trans (by norm_num)
  rw [As]; nlinarith [mul_le_mul s (sub_le_sub_right e 1) (by have : 1 ≤ exp (2 * Yo * √C / 3) := one_le_exp (by rw [Yo]; positivity)
                                                              linarith) (by norm_num)]

theorem rho {Z u : ℝ} (hC : C ≤ 0.005) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 0.41) (_ : 0 ≤ q) (h : q * Z ≤ u) (hu : u ≤ 0.64) :
    4 * √C / 3 * Z < 1 ∧ q * (Z / (1 - 4 * √C / 3 * Z)) * As √C ≤ 0.72 := by
  have s := sC hC
  have s0 := sqrt_nonneg C
  obtain ⟨a1, a2⟩ := As_le hC
  have k : 4 * √C / 3 * Z ≤ 0.039 := by nlinarith
  have d : 0 < 1 - 4 * √C / 3 * Z := by linarith
  refine ⟨by linarith, ?_⟩
  have e : q * (Z / (1 - 4 * √C / 3 * Z)) ≤ 0.667 := by
    rw [mul_div_assoc', div_le_iff₀ d]; nlinarith
  calc _ ≤ 0.667 * 1.0676 := mul_le_mul e a2 (by linarith) (by norm_num)
    _ ≤ _ := by norm_num

theorem mm_box (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : 4 ≤ mm r ∧ mm r ≤ 20 := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  rw [mm, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]; constructor <;> linarith

theorem useA (h1 : 1 / 2 < r) (h2 : r ≤ 0.635) (hq : 1 ≤ q) (hq' : q ≤ 1 / r) : Use (pA r) q C ∧ q * r ^ 2 ≤ r := by
  have h2' : r ≤ 9 / 10 := by linarith
  have P := parA h1 h2'
  have k : q * r ^ 2 ≤ r := by
    have := mul_le_mul_of_nonneg_right hq' (sq_nonneg r)
    rwa [show 1 / r * r ^ 2 = r by field_simp] at this
  exact ⟨⟨W_cont _ _ _ _ _, goodP P (XA h1 h2), tailP P (XA h1 h2) (by linarith), sq_nonneg r, recA h1 h2 le_rfl (by rw [zero_mul]; exact one_pos), hq⟩, k⟩

theorem useT (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : Use (pT r) 2 C := by
  have P := parT h1 h2
  exact ⟨W_cont _ _ _ _ _, goodP P (XT h1 h2), tailP P (XT h1 h2) (by norm_num), sq_nonneg _, recT h1 h2 le_rfl (by rw [zero_mul]; exact one_pos), by norm_num⟩

theorem useD (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : Use (oneM (dd r)) (1 / (2 * pp r)) C ∧ 1 / (2 * pp r) * dd r ^ 2 = 1 / 2 := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  have d0 : 0 < dd r := sqrt_pos.2 (by linarith)
  have k : 1 / (2 * pp r) * dd r ^ 2 = 1 / 2 := by rw [dd_sq h2]; field_simp
  exact ⟨⟨oneW_cont _, goodO d0, tailO d0 (by rw [k]; norm_num), sq_nonneg _, recO (by rw [zero_mul]; exact one_pos), by rw [le_div_iff₀ (by linarith)]; linarith⟩, k⟩

theorem dd_box (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) : 0 < dd r ∧ dd r < 1 := by
  obtain ⟨a, b⟩ := pp_facts h1 h2
  exact ⟨sqrt_pos.2 (by linarith), by rw [dd, sqrt_lt' one_pos]; linarith⟩

/-- Only odd sets count. -/
theorem odd_only {P : Finset (Fin n) → Prop} [DecidablePred P] {f g : Finset (Fin n) → ℝ} (h0 : ∀ S, ¬Odd S.card → f S = 0) (h1 : ∀ S, Odd S.card → f S = g S) :
    ∑ S with P S, f S = ∑ S with P S ∧ Odd S.card, g S := by
  rw [← filter_filter]
  refine Eq.trans ?_ (sum_filter _ _).symm
  exact sum_congr rfl fun S _ => by split_ifs with h; exacts [h1 S h, h0 S h]

theorem ea_odd (h1 : 1 / 2 < r) (h2 : r ≤ 0.635) (hv : ∑ i, v i ^ 2 = 1) {S : Finset (Fin n)} (hS : Odd S.card) :
    ea r v S ^ 2 = Dl r ^ 2 * (∫ x in Set.Ioi (0 : ℝ), eI (pA r).W 1 v S x) ^ 2 := by
  obtain ⟨l, hl⟩ := hS
  have h2' : r ≤ 9 / 10 := by linarith
  obtain ⟨a, b⟩ := pp_facts h1 h2'
  obtain ⟨d0, d1⟩ := dd_box h1 h2'
  have k := pair_err (p := pp r) (z := r) (L := 2 * dd r) (h := (1 + r) / 2) (parA h1 h2').D0.ne' (by linarith) (by linarith) (by linarith) (by linarith) le_rfl hv hl
  rw [ea, eo_odd d0 d1 hv hl, eo_odd (by linarith) (by linarith) hv hl]
  have e : (-1 : ℝ) ^ l * (∫ x in Set.Ioi (0 : ℝ), eI (oneM (dd r)).W 1 v S x) - 2 * dd r * ((-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), eI (oneM r).W 1 v S x) =
      (-1) ^ l * (-Dl r * ∫ x in Set.Ioi (0 : ℝ), eI (pA r).W 1 v S x) := by rw [pA, ← k, dd]; ring
  rw [e, mul_pow, ← pow_mul, mul_comm l, pow_mul]; norm_num; ring

theorem pureA : PureA := by
  intro n v r C q hD h2 hv h1 hq
  have h1' := hD.lo
  have h2' := hD.hi
  obtain ⟨U, k⟩ := useA (C := C) h1' h2 h1 hq
  obtain ⟨z1, ρ⟩ := rho (q := q) hD.cap (sq_nonneg r) (by nlinarith) (by linarith) k (by linarith)
  obtain ⟨d0, d1⟩ := dd_box h1' h2'
  obtain ⟨a, b⟩ := ord_core U (recA h1' h2 (by positivity) z1) z1 hv.1 hv.2 hD.cap ρ
  constructor
  · rw [odd_only (g := fun S => Dl r ^ 2 * (q ^ (S.card - 1) * (∫ x in Set.Ioi (0 : ℝ), eI (pA r).W 1 v S x) ^ 2))
      (fun S h => by rw [ea, eo_even d0 d1 h, eo_even (by linarith) (by linarith) h]; ring) (fun S h => by rw [ea_odd h1' h2 hv.1 h]; ring), ← mul_sum]
    calc _ ≤ Dl r ^ 2 * (nO (pA r) C q ^ 2 * B4 v) := mul_le_mul_of_nonneg_left a (sq_nonneg _)
      _ = _ := by ring
  · rw [sum_congr rfl fun i _ => ea_odd h1' h2 hv.1 (S := {i}) (by simp), ← mul_sum]
    calc _ ≤ Dl r ^ 2 * (nO1 (pA r) C q ^ 2 * B4 v) := mul_le_mul_of_nonneg_left b (sq_nonneg _)
      _ = _ := by ring

theorem pureD : PureD := by
  intro n v r C hD _ hv
  obtain ⟨U, k⟩ := useD (C := C) hD.lo hD.hi
  obtain ⟨a, b⟩ := pp_facts hD.lo hD.hi
  obtain ⟨d0, d1⟩ := dd_box hD.lo hD.hi
  obtain ⟨z1, ρ⟩ := rho (q := 1 / (2 * pp r)) (Z := dd r ^ 2) hD.cap (sq_nonneg _) (by rw [dd_sq hD.hi]; linarith) (by positivity) k.le (by norm_num)
  obtain ⟨a, b⟩ := ord_core U (recO z1) z1 hv.1 hv.2 hD.cap ρ
  have sg (S : Finset (Fin n)) (h : Odd S.card) : eo (dd r) v S ^ 2 = (∫ x in Set.Ioi (0 : ℝ), eI (oneM (dd r)).W 1 v S x) ^ 2 := by
    obtain ⟨l, hl⟩ := h
    rw [eo_odd d0 d1 hv.1 hl, mul_pow, ← pow_mul, mul_comm l, pow_mul]; norm_num
  constructor
  · rw [odd_only (g := fun S => (1 / (2 * pp r)) ^ (S.card - 1) * (∫ x in Set.Ioi (0 : ℝ), eI (oneM (dd r)).W 1 v S x) ^ 2)
      (fun S h => by rw [eo_even d0 d1 h]; ring) (fun S h => by rw [sg S h])]
    exact a
  · rw [sum_congr rfl fun i _ => sg {i} (by simp)]; exact b

theorem pureT : PureT := by
  intro n v r C hD hv
  obtain ⟨a, b⟩ := pp_facts hD.lo hD.hi
  obtain ⟨d0, d1⟩ := dd_box hD.lo hD.hi
  obtain ⟨m4, m20⟩ := mm_box hD.lo hD.hi
  have k := sp_core (C := C) (m := mm r) (useT hD.lo hD.hi) hv.1 hv.2 m4 m20 hD.far (show (2 : ℝ) * (1 / 2) ^ 2 ≤ 0.6 by norm_num)
  have sg (S : Finset (Fin n)) (h : Odd S.card) : eb r v S ^ 2 = Dl r ^ 2 * (∫ x in Set.Ioi (0 : ℝ), eI (pT r).W (mm r) v S x) ^ 2 := by
    obtain ⟨l, hl⟩ := h
    have k := pair_err (p := pp r) (z := 1 / 2) (L := 2 * be r) (h := 1 / 4) (parT hD.lo hD.hi).D0.ne' (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith : 1 ≤ mm r) hv.1 hl
    rw [eb, es_odd (by linarith) (by linarith) d0 d1 hv.1 hl, es_odd (by linarith) (by linarith) (by norm_num) (by norm_num) hv.1 hl]
    have e : (-1 : ℝ) ^ l * (∫ x in Set.Ioi (0 : ℝ), eI (oneM (dd r)).W (1 / pp r) v S x) - 2 * be r * ((-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), eI (oneM (1 / 2)).W (1 / pp r) v S x) =
        (-1) ^ l * (-Dl r * ∫ x in Set.Ioi (0 : ℝ), eI (pT r).W (mm r) v S x) := by rw [pT, ← k, dd, mm]; ring
    rw [e, mul_pow, ← pow_mul, mul_comm l, pow_mul]; norm_num; ring
  have o := odd_only (P := fun _ : Finset (Fin n) => True) (f := fun S => 2 ^ (S.card - 1) * eb r v S ^ 2) (g := fun S => Dl r ^ 2 * (2 ^ (S.card - 1) * (∫ x in Set.Ioi (0 : ℝ), eI (pT r).W (mm r) v S x) ^ 2))
      (fun S h => by rw [eb, es_even (by linarith) d0 d1 h, es_even (by linarith) (by norm_num) (by norm_num) h]; ring) (fun S h => by rw [sg S h]; ring)
  simp only [filter_true, true_and] at o
  rw [o, ← mul_sum]
  calc _ ≤ Dl r ^ 2 * (nS (pT r) (mm r) C 2 ^ 2 * B4 v) := mul_le_mul_of_nonneg_left k (sq_nonneg _)
    _ = _ := by ring

theorem pure : Pure := ⟨pureA, pureD, pureT⟩

end
end Every.Band.Dual.Nrm
