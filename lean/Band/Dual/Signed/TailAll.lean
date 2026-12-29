import Band.Dual.Signed.Mark
import Band.Dual.Norms.Pure

/-! # The tail `x > R_0` of the signed terms

`|𝒜 G| ≤ N/(κ x)` by Cauchy on both cubes, then `∫_{U_0} |W| N (2.51 x³/(C Y_0²) + a (y + y²/4) + e y²) ≤ st/(κ K)`. -/
namespace Every.Band.Dual.Sig
open Real Finset Noise MeasureTheory Every.Erasure
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {C m x a e A z p L h D r : ℝ}

/-! ## Cauchy -/

theorem gam_sq_odd (l : ℕ) : gam (2 * l + 1) ^ 2 = k0 ^ 2 * ((2 * l - 1)‼ : ℕ) ^ 2 := by
  have h := aj_era l
  have k := gsq l
  have : (((2 * l + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← h, Erasure.aj, div_mul_cancel₀ _ this] at k
  exact k

/-- `κ x 𝒜 G ≤ (∑ H²)^(1/2) (∑ (∏ x v_i G_S)²)^(1/2)`. -/
theorem AA_cauchy (hv : ∑ i, v i ^ 2 = 1) (hx : 0 < x) {G : Finset (Fin n) → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (hG : ∑ S : Finset (Fin n), ((∏ i ∈ S, x * v i) * G S) ^ 2 ≤ N ^ 2) : |AA (sq2 v) x G| ≤ N / (k0 * x) := by
  have k := k0_pos
  let f (S : Finset (Fin n)) : ℝ := if Odd S.card then k0 * ((S.card - 2)‼ : ℕ) * ∏ i ∈ S, v i else 0
  have hf : ∑ S, f S ^ 2 ≤ 1 := by
    refine (sum_le_sum fun S _ => ?_).trans (H_norm hv.le)
    by_cases ho : Odd S.card
    · obtain ⟨l, hl⟩ := ho
      simp only [f]
      rw [hl, ite_eq_left ⟨l, rfl⟩, Hc, hl, mul_pow (gam _), gam_sq_odd, show 2 * l + 1 - 2 = 2 * l - 1 by omega]
      exact le_of_eq (by ring)
    · simp only [f]; rw [ite_eq_right ho, zero_pow two_ne_zero]; exact sq_nonneg _
  have e : AA (sq2 v) x G * (k0 * x) = ∑ S, f S * ((∏ i ∈ S, x * v i) * G S) := by
    rw [AA, sum_mul]; refine sum_congr rfl fun S _ => ?_
    by_cases ho : Odd S.card
    · obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by have := ho.pos; omega⟩
      simp only [f]
      rw [ite_eq_left ho, ite_eq_left ho, prod_mul_distrib, prod_const, prod_pow, hj, Nat.add_sub_cancel]; ring
    · simp only [f]; rw [ite_eq_right ho, ite_eq_right ho, zero_mul, zero_mul]
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < k0 * x), ← abs_mul, e]
  refine abs_le_of_sq_le_sq ?_ hN
  refine (sum_mul_sq_le_sq_mul_sq univ f _).trans ?_
  calc _ ≤ 1 * N ^ 2 := mul_le_mul hf hG (sum_nonneg fun S _ => sq_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem AA_GX (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) (hx : 0 < x) :
    |AA (sq2 v) x fun S => GX m v S ∅ x| ≤ exp (x ^ 2 / 2) / (k0 * x) := by
  refine AA_cauchy hv hx (exp_pos _).le ?_
  have := Nrm.far1 hm le_rfl hv x
  simpa only [one_pow, one_mul] using this
theorem AA_GX_one (hv : ∑ i, v i ^ 2 = 1) (hx : 0 < x) : |AA (sq2 v) x fun _ => 1| ≤ exp (x ^ 2 / 2) / (k0 * x) := by
  refine AA_cauchy hv hx (exp_pos _).le ?_
  have := Nrm.far2 (q := 1) zero_le_one hv x
  simpa only [one_pow, one_mul, mul_one] using this

/-- The majorant of the tail, over `B N`. -/
def tj (C a e x : ℝ) : ℝ := 2.51 / (C * Yo ^ 2) * x ^ 3 + a * (x ^ 2 + (x ^ 2) ^ 2 / 4) + e * (x ^ 2) ^ 2

/-- Pointwise for `x > R_0`, on both cubes (`m = 1` or `m ≥ 4`). -/
theorem tail_pt (hm : 1 ≤ m) (hv : ∑ i, v i ^ 2 = 1) (hC : 0 < C) (hx : 0 < x) (hR : Yo * √C ≤ x ^ 2 * √(B4 v)) :
    |AA (sq2 v) x (fun S => GX m v S ∅ x - 1) - mt m v x| ≤ B4 v * exp (x ^ 2 / 2) * tj C (|m - 3| / 6) 0 x := by
  have N0 := exp_pos (x ^ 2 / 2)
  have B0 := B4_nonneg v
  have Y := Nrm.Yo_pos
  have k := k0_pos
  have c1 : 1 ≤ B4 v * (x ^ 4 / (C * Yo ^ 2)) := by
    have := pow_le_pow_left₀ (by positivity) hR 2
    rw [mul_pow, mul_pow, sq_sqrt B0, sq_sqrt hC.le] at this
    rw [← mul_div_assoc, one_le_div (by positivity)]; linarith
  have e1 : AA (sq2 v) x (fun S => GX m v S ∅ x - 1) = AA (sq2 v) x (fun S => GX m v S ∅ x) + -AA (sq2 v) x fun _ => 1 := by
    have : (fun S => GX m v S ∅ x - 1) = fun S => GX m v S ∅ x + (-1) * (fun _ => (1 : ℝ)) S := by funext S; ring
    rw [this, AA_add, AA_mul]; ring
  have h1 : |AA (sq2 v) x fun S => GX m v S ∅ x - 1| ≤ B4 v * exp (x ^ 2 / 2) * (2.51 / (C * Yo ^ 2) * x ^ 3) := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have g := add_le_add (AA_GX hm hv hx) (AA_GX_one hv hx)
    refine g.trans ?_
    have g1 : exp (x ^ 2 / 2) / (k0 * x) + exp (x ^ 2 / 2) / (k0 * x) ≤ 2.51 * (exp (x ^ 2 / 2) / x) := by
      have : exp (x ^ 2 / 2) / (k0 * x) + exp (x ^ 2 / 2) / (k0 * x) = 2 / k0 * (exp (x ^ 2 / 2) / x) := by field_simp; ring
      rw [this]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ k]; linarith [k0_gt]
    refine g1.trans ?_
    have g2 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 2.51 * (exp (x ^ 2 / 2) / x) by positivity)
    rw [mul_one] at g2
    refine g2.trans (le_of_eq ?_); field_simp
  have h2 : |mt m v x| ≤ B4 v * exp (x ^ 2 / 2) * (|m - 3| / 6 * (x ^ 2 + (x ^ 2) ^ 2 / 4)) := by
    have f0 := F0_le x
    have F00 : 0 ≤ F0 x := (F0_sum x).nonneg fun l => wt_nonneg x l
    rw [mt, abs_mul, abs_mul, abs_of_nonneg B0]
    have : |(x ^ 2) ^ 2 * F0 x / 24 - x ^ 2 * exp (x ^ 2 / 2) / 6| ≤ exp (x ^ 2 / 2) / 6 * (x ^ 2 + (x ^ 2) ^ 2 / 4) := by
      have k1 := mul_le_mul_of_nonneg_left f0 (sq_nonneg (x ^ 2))
      have k2 : 0 ≤ (x ^ 2) ^ 2 * F0 x := by positivity
      have k3 : 0 ≤ x ^ 2 * exp (x ^ 2 / 2) := by positivity
      rw [abs_le]; constructor <;> linarith
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [tj]; ring

/-! ## The Gaussian integrals from `U_0` -/

theorem gau (hA : 0 < A) (j : ℕ) : IntegrableOn (fun x => x ^ j * exp (-(A * x ^ 2 / 2))) (Set.Ioi (15 / 4)) :=
  (Every.Need.pow_int hA j).mono_set (Set.Ioi_subset_Ioi (by norm_num))

theorem hj_nonneg (hA : 0 < A) : ∀ j, 0 ≤ hj A j
  | 0 => by rw [hj]; norm_num
  | 1 => by rw [hj]; norm_num
  | j + 2 => by have := hj_nonneg hA j; rw [hj]; positivity

theorem gau_le (hA : 0 < A) : ∀ j, ∫ x in Set.Ioi (15 / 4 : ℝ), x ^ j * exp (-(A * x ^ 2 / 2)) ≤ exp (-A * Yo / 2) / A * hj A j
  | 0 => by
    obtain ⟨i, w⟩ := Nrm.tail_one hA
    rw [hj, ← w, mul_comm, ← integral_const_mul]
    refine setIntegral_mono_on (gau hA 0) (i.const_mul _) measurableSet_Ioi fun x hx => ?_
    have hx' : (15 / 4 : ℝ) < x := hx
    have := mul_le_mul_of_nonneg_right hx'.le (exp_pos (-(A * x ^ 2 / 2))).le
    rw [pow_zero, one_mul]; linarith
  | 1 => by
    obtain ⟨i, w⟩ := Nrm.tail_one hA
    rw [hj, ← w, mul_one]; simp only [pow_one]; exact le_rfl
  | j + 2 => by
    have ih := gau_le hA j
    have s : ∫ x in Set.Ioi (15 / 4 : ℝ), x ^ (j + 2) * exp (-(A * x ^ 2 / 2)) =
        (15 / 4) ^ (j + 1) * (exp (-A * Yo / 2) / A) + (j + 1) / A * ∫ x in Set.Ioi (15 / 4 : ℝ), x ^ j * exp (-(A * x ^ 2 / 2)) := by
      have t := OP.TI_step j (c := A / 2) (by positivity) (15 / 4)
      have ex (k : ℕ) : OP.TI k (A / 2) (15 / 4) = ∫ x in Set.Ioi (15 / 4 : ℝ), x ^ k * exp (-(A * x ^ 2 / 2)) := by
        rw [OP.TI]; simp only [div_mul_eq_mul_div]
      rw [ex, ex] at t
      rw [t, Yo, show -(A / 2 * (15 / 4 : ℝ) ^ 2) = -A * (15 / 4) ^ 2 / 2 by ring]
      field_simp
    rw [s, hj]
    have := mul_le_mul_of_nonneg_left ih (show 0 ≤ ((j : ℝ) + 1) / A by positivity)
    refine (add_le_add le_rfl this).trans (le_of_eq (by ring))

/-- `x^i tj` against a Gaussian. -/
theorem tj_int (hA : 0 < A) (ha : 0 ≤ a) (he : 0 ≤ e) (hC : 0 < C) (i : ℕ) :
    IntegrableOn (fun x => x ^ i * tj C a e x * exp (-(A * x ^ 2 / 2))) (Set.Ioi (15 / 4)) ∧
    ∫ x in Set.Ioi (15 / 4 : ℝ), x ^ i * tj C a e x * exp (-(A * x ^ 2 / 2)) ≤ exp (-A * Yo / 2) / A * gj C a e A i := by
  have Y := Nrm.Yo_pos
  have ex (x : ℝ) : x ^ i * tj C a e x * exp (-(A * x ^ 2 / 2)) = 2.51 / (C * Yo ^ 2) * (x ^ (3 + i) * exp (-(A * x ^ 2 / 2))) +
      a * (x ^ (2 + i) * exp (-(A * x ^ 2 / 2))) + (a / 4 + e) * (x ^ (4 + i) * exp (-(A * x ^ 2 / 2))) := by rw [tj]; ring
  simp only [ex]
  have i3 := (gau hA (3 + i)).const_mul (2.51 / (C * Yo ^ 2))
  have i2 := (gau hA (2 + i)).const_mul a
  have i4 := (gau hA (4 + i)).const_mul (a / 4 + e)
  refine ⟨(i3.add i2).add i4, ?_⟩
  refine (((integral_add (i3.add i2) i4).trans (congrArg₂ (· + ·) (integral_add i3 i2) rfl))).le.trans ?_
  simp only [integral_const_mul]
  have g3 := mul_le_mul_of_nonneg_left (gau_le hA (3 + i)) (show 0 ≤ 2.51 / (C * Yo ^ 2) by positivity)
  have g2 := mul_le_mul_of_nonneg_left (gau_le hA (2 + i)) ha
  have g4 := mul_le_mul_of_nonneg_left (gau_le hA (4 + i)) (show 0 ≤ a / 4 + e by positivity)
  refine (add_le_add (add_le_add g3 g2) g4).trans (le_of_eq ?_)
  rw [gj]; ring

theorem tj_nonneg (ha : 0 ≤ a) (he : 0 ≤ e) (hC : 0 < C) (hx : 0 ≤ x) : 0 ≤ tj C a e x := by
  have := Nrm.Yo_pos; unfold tj; positivity
theorem tj_cont (C a e : ℝ) : Continuous (tj C a e) := by unfold tj; fun_prop

/-- What `Signed` use of the tail of a weight. -/
def TailS (M : Mo) : Prop := (∀ x, 15 / 4 ≤ x → 0 ≤ M.W x) ∧ ∀ C a e, 0 < C → 0 ≤ a → 0 ≤ e →
  IntegrableOn (fun x => M.W x * exp (x ^ 2 / 2) * tj C a e x) (Set.Ioi (15 / 4)) ∧
  k0 * Ko * (∫ x in Set.Ioi (15 / 4 : ℝ), M.W x * exp (x ^ 2 / 2) * tj C a e x) ≤ M.st C a e

theorem ex_join (hz : 0 < z) (x : ℝ) : exp (-x ^ 2 / (2 * z ^ 2)) * exp (x ^ 2 / 2) = exp (-((1 / z ^ 2 - 1) * x ^ 2 / 2)) := by
  rw [← exp_add]; congr 1; field_simp; ring

theorem tailS_one (hz : 0 < z) (hz1 : z < 1) : TailS (oneM z) := by
  have hA : 0 < 1 / z ^ 2 - 1 := by rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  refine ⟨fun x _ => oneW hz x, fun C a e hC ha he => ?_⟩
  obtain ⟨i, w⟩ := tj_int hA ha he hC 0
  have ex (x : ℝ) : (oneM z).W x * exp (x ^ 2 / 2) * tj C a e x = 1 / z * (x ^ 0 * tj C a e x * exp (-((1 / z ^ 2 - 1) * x ^ 2 / 2))) := by
    rw [← ex_join hz]; simp only [oneM]; ring
  simp only [ex]
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul]
  have k := k0_pos; have K := Ko_pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1 / z)) (by positivity)).trans (le_of_eq ?_)
  simp only [oneM]; rw [show -(1 / z ^ 2 - 1) * Yo / 2 = -Yo * (1 / z ^ 2 - 1) / 2 by ring]; ring

theorem tailS_pair (P : Par z p L h D) (hX : XP z p L h ≤ 0.51) (hz1 : z < 1) : TailS (pairM z p L h D) := by
  have z0 := P.z0; have L0 := P.L0; have D0 := P.D0; have p0 := P.p0; have h0 := P.h0
  have hA : 0 < 1 / z ^ 2 - 1 := by rw [sub_pos, one_lt_div (by positivity)]; nlinarith
  have W0 (x : ℝ) (hx : 15 / 4 ≤ x) : 0 ≤ (pairM z p L h D).W x := W_pos P (hX.trans (by nlinarith))
  refine ⟨W0, fun C a e hC ha he => ?_⟩
  obtain ⟨i0, w0⟩ := tj_int hA ha he hC 0
  obtain ⟨i2, w2⟩ := tj_int hA ha he hC 2
  have b0 (x : ℝ) (hx : x ∈ Set.Ioi (15 / 4 : ℝ)) : (pairM z p L h D).W x * exp (x ^ 2 / 2) * tj C a e x ≤ L / z / D * (x ^ 0 * tj C a e x * exp (-((1 / z ^ 2 - 1) * x ^ 2 / 2))) := by
    have x0 : (15 / 4 : ℝ) < x := hx
    have t := tj_nonneg ha he hC (by linarith : 0 ≤ x)
    rw [← ex_join z0]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nrm.W_up P).1 (exp_pos _).le) t).trans (le_of_eq (by ring))
  have b2 (x : ℝ) (hx : x ∈ Set.Ioi (15 / 4 : ℝ)) : (pairM z p L h D).W x * exp (x ^ 2 / 2) * tj C a e x ≤ L / z * (h / (2 * p * z ^ 2)) * (x ^ 2 * tj C a e x * exp (-((1 / z ^ 2 - 1) * x ^ 2 / 2))) := by
    have x0 : (15 / 4 : ℝ) < x := hx
    have t := tj_nonneg ha he hC (by linarith : 0 ≤ x)
    rw [← ex_join z0]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nrm.W_up P).2 (exp_pos _).le) t).trans (le_of_eq (by ring))
  have i : IntegrableOn (fun x => (pairM z p L h D).W x * exp (x ^ 2 / 2) * tj C a e x) (Set.Ioi (15 / 4)) := by
    refine Integrable.mono' (i0.const_mul (L / z / D)) ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_))
    · have := W_cont z p L h D
      have := tj_cont C a e
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · have x0 : (15 / 4 : ℝ) < x := hx
      rw [norm_of_nonneg (mul_nonneg (mul_nonneg (W0 x x0.le) (exp_pos _).le) (tj_nonneg ha he hC (by linarith)))]; exact b0 x hx
  refine ⟨i, ?_⟩
  have c0 := setIntegral_mono_on i (i0.const_mul (L / z / D)) measurableSet_Ioi b0
  have c2 := setIntegral_mono_on i (i2.const_mul (L / z * (h / (2 * p * z ^ 2)))) measurableSet_Ioi b2
  rw [integral_const_mul] at c0 c2
  have k := k0_pos; have K := Ko_pos
  have d0 := c0.trans (mul_le_mul_of_nonneg_left w0 (by positivity))
  have d2 := c2.trans (mul_le_mul_of_nonneg_left w2 (by positivity))
  change _ ≤ stP z p L h D C a e
  rw [stP]
  have F : 0 ≤ k0 * Ko * L / z * exp (-Yo * (1 / z ^ 2 - 1) / 2) / (1 / z ^ 2 - 1) := by positivity
  simp only
  rw [mul_min_of_nonneg _ _ F, show -Yo * (1 / z ^ 2 - 1) / 2 = -(1 / z ^ 2 - 1) * Yo / 2 by ring]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left d2 (by positivity)).trans (le_of_eq (by ring))
  · refine (mul_le_mul_of_nonneg_left d0 (by positivity)).trans (le_of_eq (by ring))

theorem tailS_all (h1 : 1 / 2 < r) (h2 : r ≤ 9 / 10) (M : Mo) (hM : Wts r M) : TailS M := by
  rcases hM with ⟨h, rfl⟩ | rfl | rfl
  · exact tailS_pair (parA h1 h2) (XA h1 h) (by linarith)
  · exact tailS_pair (parT h1 h2) (XT h1 h2) (by norm_num)
  · exact tailS_one (Nrm.dd_box h1 h2).1 (Nrm.dd_box h1 h2).2

end
end Every.Band.Dual.Sig
