import Band.Dual.Signed.Parts
import Band.Dual.Norms.Link

/-! # The contraction with `H` as an integral of `𝒜 (G_S - 1)`, and the integral of the main term -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure MeasureTheory OP Nrm
open scoped Nat
noncomputable section
variable {n : ℕ} {m p z : ℝ} {v : Fin n → ℝ}

/-- One weight, any `m`. -/
theorem bridge {e : Finset (Fin n) → ℝ} (hi : ∀ S : Finset (Fin n), Odd S.card → IntegrableOn (eI (oneM z).W m v S) (Set.Ioi 0))
    (ho : ∀ (S : Finset (Fin n)) (l : ℕ), S.card = 2 * l + 1 → e S = (-1) ^ l * ∫ x in Set.Ioi (0 : ℝ), eI (oneM z).W m v S x) :
    IntegrableOn (fun x => (oneM z).W x * Ag m v x) (Set.Ioi 0) ∧
    ∑ S, Hr v S * e S = k0 * Ko * ∫ x in Set.Ioi (0 : ℝ), (oneM z).W x * Ag m v x := by
  let f : Finset (Fin n) → ℝ → ℝ := fun S x => (oneM z).W x * if Odd S.card then ((S.card - 2)‼ : ℕ) * x ^ (S.card - 1) * (∏ i ∈ S, sq2 v i) * (GX m v S ∅ x - 1) else 0
  have k0' : Ko ≠ 0 := Ko_pos.ne'
  have ef (S : Finset (Fin n)) (o : Odd S.card) (x : ℝ) : f S x = ((S.card - 2)‼ : ℕ) * (∏ i ∈ S, v i) / Ko * eI (oneM z).W m v S x := by
    simp only [f, ite_eq_left o, eI, sq2, prod_pow]; field_simp
  have fi (S : Finset (Fin n)) : IntegrableOn (f S) (Set.Ioi 0) := by
    by_cases o : Odd S.card
    · rw [show f S = _ from funext (ef S o)]; exact (hi S o).const_mul _
    · rw [show f S = fun _ => 0 from funext fun x => by simp only [f, ite_eq_right o, mul_zero]]; exact integrableOn_zero
  have e1 (x : ℝ) : (oneM z).W x * Ag m v x = ∑ S, f S x := by rw [Ag, AA, mul_sum]
  simp only [e1]
  refine ⟨integrable_finsetSum _ fun S _ => fi S, ?_⟩
  rw [integral_finsetSum _ fun S _ => fi S, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases o : Odd S.card
  · simp only [ef S o]
    obtain ⟨l, hl⟩ := o
    rw [integral_const_mul, ho S l hl, Hr_odd (mem_powersetCard.2 ⟨subset_univ _, hl⟩), hl, show 2 * l + 1 - 2 = 2 * l - 1 by omega]
    have s : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination (k0 * (∏ i ∈ S, v i) * ∫ x in Set.Ioi (0 : ℝ), eI (oneM z).W m v S x) * s
  · simp only [f, ite_eq_right o, mul_zero, integral_zero, Hr_even o, zero_mul]

theorem bridge_o (hz : 0 < z) (hz1 : z < 1) (hv : ∑ i, v i ^ 2 = 1) :
    IntegrableOn (fun x => (oneM z).W x * Ag 1 v x) (Set.Ioi 0) ∧ ∑ S, Hr v S * eo z v S = k0 * Ko * ∫ x in Set.Ioi (0 : ℝ), (oneM z).W x * Ag 1 v x :=
  bridge (fun _ ⟨_, hl⟩ => (cof_err hz hz1 le_rfl hv hl).1) fun _ _ hl => eo_odd hz hz1 hv hl
theorem bridge_s (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z) (hz1 : z < 1) (hv : ∑ i, v i ^ 2 = 1) :
    IntegrableOn (fun x => (oneM z).W x * Ag (1 / p) v x) (Set.Ioi 0) ∧ ∑ S, Hr v S * es p z v S = k0 * Ko * ∫ x in Set.Ioi (0 : ℝ), (oneM z).W x * Ag (1 / p) v x :=
  bridge (fun _ ⟨_, hl⟩ => (cof_err hz hz1 (by rw [le_div_iff₀ hp]; linarith) hv hl).1) fun _ _ hl => es_odd hp hp1 hz hz1 hv hl

/-! ## The main term -/

theorem HI_series {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {F : ℝ → ℝ} {s : ℝ} (h : ∀ l, HI (f l) (a l)) (h0 : ∀ l x, 0 < x → 0 ≤ f l x)
    (hF : ∀ x, 0 < x → HasSum (fun l => f l x) (F x)) (hs : HasSum a s) (s0 : s ≠ 0) : HI F s := by
  have n1 (l : ℕ) : ∫ x in Set.Ioi (0 : ℝ), ‖f l x‖ = a l := by
    rw [← (h l).2]; exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [norm_eq_abs, abs_of_nonneg (h0 l x hx)]
  have su : Summable fun l => ∫ x in Set.Ioi (0 : ℝ), ‖f l x‖ := by simp only [n1]; exact hs.summable
  have k := hasSum_integral_of_summable_integral_norm (fun l => (h l).1) su
  simp only [(h _).2] at k
  have eF : ∀ x ∈ Set.Ioi (0 : ℝ), ∑' l, f l x = F x := fun x hx => (hF x hx).tsum_eq
  have e : ∫ x in Set.Ioi (0 : ℝ), F x = s := by rw [← setIntegral_congr_fun measurableSet_Ioi eF]; exact k.unique hs
  refine ⟨?_, e⟩
  by_contra h
  exact s0 (e ▸ integral_undef h)

theorem gz_ec (z : ℝ) (l : ℕ) : k0 * (ep l / (2 * l + 1) * gz z 0 (l + 2)) = z ^ 4 * ((2 * l + 3) * ec l * (z ^ 2) ^ l) := by
  have a := odd_fac l
  have h1 : (((2 * l + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  have k : k0 ^ 2 = Ko := k0_sq
  rw [gz, show l + 2 = l + 1 + 1 by ring, df_step, df_step, zero_mul, sub_zero, sqrt_one, div_one, div_one, ec_aj, aj, ← k]
  have b : ep l = (2 * l + 1) * ((2 * l - 1)‼ : ℕ) / ((2 * l + 1)! : ℕ) := by rw [eq_div_iff h1]; linarith
  rw [b]; push_cast; field_simp; ring

theorem main_int (hz : 0 < z) (hz1 : z < 1) (m : ℝ) (v : Fin n → ℝ) :
    IntegrableOn (fun x => (oneM z).W x * Rf m v x) (Set.Ioi 0) ∧
    k0 * Ko * (∫ x in Set.Ioi (0 : ℝ), (oneM z).W x * Rf m v x) = -(m - 3) * (nz z + 6 * cz z) / 24 * B4 v := by
  have z2 : z ^ 2 < 1 := by nlinarith
  have hK := Ko_pos
  have hk : 0 < k0 := by rw [k0]; positivity
  obtain ⟨s0, s1, -, -⟩ := ec_sums (sq_nonneg z) z2
  have t : HasSum (fun l : ℕ => ep l / (2 * l + 1) * (gz z 0 (l + 2) / Ko)) (z ^ 4 * (Ko * uz z * (z ^ 2 / (1 - z ^ 2)) + 3 * (Ko * uz z)) / (k0 * Ko)) := by
    refine (((s1.add (s0.mul_left 3)).mul_left (z ^ 4)).div_const (k0 * Ko)).congr_fun fun l => ?_
    rw [eq_div_iff (by positivity)]
    have := gz_ec z l
    field_simp at this ⊢
    linear_combination this
  have a : HI (fun x => (oneM z).W x * (x ^ 4 * F0 x)) (z ^ 4 * (Ko * uz z * (z ^ 2 / (1 - z ^ 2)) + 3 * (Ko * uz z)) / (k0 * Ko)) := by
    refine HI_series (f := fun l x => ep l / (2 * l + 1) * (x ^ (2 * (l + 2)) * exp (0 * x ^ 2 / 2) * (oneM z).W x)) (fun l => (one_mom hz (by linarith) (l + 2)).mul _) (fun l x _ => ?_) (fun x _ => ?_) t ?_
    · have := ep_nonneg l; have := oneW hz x
      rw [pow_mul]; positivity
    · have k := (F0_sum x).mul_left ((oneM z).W x * x ^ 4)
      rw [mul_assoc] at k
      refine k.congr_fun fun l => ?_
      rw [zero_mul, zero_div, exp_zero, mul_add, pow_add, pow_mul]; ring
    · have : 0 < 1 - z ^ 2 := by linarith
      have : 0 < uz z := one_div_pos.2 (sqrt_pos.2 this)
      positivity
  have b := one_mom hz (q := 1) (by linarith) 1
  have c := ((a.mul (1 / 24)).add (b.mul (-(1 / 6)))).mul ((m - 3) * B4 v)
  have e : (fun x => (oneM z).W x * Rf m v x) = fun x => (m - 3) * B4 v * (1 / 24 * ((oneM z).W x * (x ^ 4 * F0 x)) + -(1 / 6) * (x ^ (2 * 1) * exp (1 * x ^ 2 / 2) * (oneM z).W x)) := by
    funext x; rw [Rf, one_mul]; ring
  rw [e]
  refine ⟨c.1, ?_⟩
  rw [c.2]
  have hq : 0 < 1 - z ^ 2 := by linarith
  have hs := sq_sqrt hq.le
  have hs0 := sqrt_pos.2 hq
  have g : (oneM z).sg 1 1 = k0 * uz z * (z ^ 2 / (1 - z ^ 2)) := by
    change k0 / √(1 - 1 * z ^ 2) * (z ^ 2 / (1 - 1 * z ^ 2)) ^ 1 * (((2 * 1 - 1)‼ : ℕ) : ℝ) = _
    rw [one_mul, pow_one, show (2 * 1 - 1)‼ = 1 from rfl, uz]; push_cast; ring
  have u3 : uz z ^ 3 = uz z / (1 - z ^ 2) := by
    rw [uz]; generalize √(1 - z ^ 2) = q at *; rw [← hs]; field_simp
  rw [g, nz, cz, u3]
  have k : k0 ^ 2 = Ko := k0_sq
  have : k0 * Ko * ((m - 3) * B4 v * (1 / 24 * (z ^ 4 * (Ko * uz z * (z ^ 2 / (1 - z ^ 2)) + 3 * (Ko * uz z)) / (k0 * Ko)) + -(1 / 6) * (k0 * uz z * (z ^ 2 / (1 - z ^ 2)) / Ko))) =
      (m - 3) * B4 v * (1 / 24 * (z ^ 4 * (Ko * uz z * (z ^ 2 / (1 - z ^ 2)) + 3 * (Ko * uz z))) + -(1 / 6) * (k0 ^ 2 * uz z * (z ^ 2 / (1 - z ^ 2)))) := by
    field_simp
  rw [this, k]; field_simp; ring

end
end Every.Band.Dual.Sig
