import Band.Dual.Signed.Contract
import Band.Dual.Signed.Replace
import Cube.Fourier1d
import Band.Dual.Norms.Factors

/-! # The ordinary cube at one frequency

Everything for abstract weights `b i ≥ 0` with sum one, `y = x²`, `N = e^(y/2)`; `B = ∑ b²`, `D = ∑ b³`. The hypothesis on the factors is `Fac9` only. -/
namespace Every.Band.Dual.Sig
open Real Finset Noise Every.Erasure
open scoped Nat
noncomputable section
variable {n : ℕ} {b : Fin n → ℝ} {x y s : ℝ}

/-! ## Numbers -/
theorem exp_five {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100 := by
  refine (exp_bound' h0 h1 (n := 5) (by norm_num)).trans (le_of_eq ?_)
  simp [sum_range_succ, Nat.factorial]; ring
/-- `(1 + e^v)/2 ≤ 1 + .615 v`. -/
theorem half_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.4) : (1 + exp t) / 2 ≤ 1 + 0.615 * t := by
  have h := exp_five h0 (by linarith)
  have h2 : t ^ 2 ≤ 0.4 ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : t ^ 3 ≤ 0.4 ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : t ^ 4 ≤ 0.4 ^ 4 := pow_le_pow_left₀ h0 h1 4
  have k : 0 ≤ t * (0.23 - (t / 2 + t ^ 2 / 6 + t ^ 3 / 24 + t ^ 4 / 100)) := mul_nonneg h0 (by norm_num at h2 h3 h4 ⊢; linarith)
  linear_combination h / 2 + k / 2
/-- The secant through one. -/
theorem third_exp {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : exp (u / 3) ≤ 1 + 0.396 * u := by
  have h := exp_five (t := u / 3) (by positivity) (by linarith)
  have h2 : u ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have h3 : u ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have h4 : u ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have k : 0 ≤ u * (0.396 - 1 / 3 - (u / 18 + u ^ 2 / 162 + u ^ 3 / 1944 + u ^ 4 / 24300)) := mul_nonneg h0 (by linarith)
  linear_combination h + k
theorem exp_neg_two {u : ℝ} (h0 : 0 ≤ u) : exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h := exp_low3 h0
  have p : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
  rw [exp_neg]
  refine (inv_anti₀ p h).trans ?_
  rw [inv_le_iff_one_le_mul₀ p]
  nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]

/-! ## One factor -/
/-- `Fac9` in the form used here. -/
theorem Fl_exp {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : Fl 1 w ≤ exp (-(w ^ 2 / 12)) := by
  have q : √w ^ 2 = w := sq_sqrt h0
  have h : |√w| ≤ π / 2 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    have : √w ≤ 1 := sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
    linarith [pi_gt_three]
  have c := mul_le_mul_of_nonneg_left (cos_le_quartic' h) (exp_pos (w / 2)).le
  rw [← exp_add] at c
  have e : w / 2 + (-√w ^ 2 / 2 - √w ^ 4 / 12) = -(w ^ 2 / 12) := by
    have : √w ^ 4 = w ^ 2 := by rw [show √w ^ 4 = (√w ^ 2) ^ 2 by ring, q]
    rw [this, neg_div, q]; ring
  rw [e] at c
  have g : Fl 1 w = exp (w / 2) * cos √w := by rw [Fl, one_mul]; ring
  rw [g]; exact c

/-! ## The product -/
/-- `G_S` for abstract weights. -/
def Gb (b : Fin n → ℝ) (y : ℝ) (S : Finset (Fin n)) : ℝ := ∏ i, if i ∈ S then Tl 1 (b i * y) else Fl 1 (b i * y)

theorem GX_Gb (v : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) : GX 1 v S ∅ x = Gb (sq2 v) (x ^ 2) S := by
  unfold GX Gb sq2; simp

theorem Gb_split (F T : Fin n → ℝ) (S : Finset (Fin n)) : (∏ i, if i ∈ S then T i else F i) = (∏ i ∈ S, T i) * ∏ i ∈ Sᶜ, F i := by
  rw [← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.1 hi)]
theorem erase_split (F : Fin n → ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    (∏ k ∈ S.erase i, F k) * ∏ k ∈ Sᶜ, F k = ∏ k ∈ univ.erase i, F k := by
  rw [← prod_union]
  · congr 1; ext k; simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true]
    constructor
    · rintro (h | h)
      · exact h.1
      · rintro rfl; exact h hi
    · intro h; by_cases hk : k ∈ S
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr hk
  · exact disjoint_left.2 fun k h1 h2 => (mem_compl.1 h2) (mem_of_mem_erase h1)
/-- The union bound for a product. -/
theorem prod_union_low {F q : Fin n → ℝ} (h0 : ∀ i, 0 ≤ F i) (h1 : ∀ i, F i ≤ 1) (hq : ∀ i, 1 - F i ≤ q i) (S : Finset (Fin n)) :
    1 - ∑ i ∈ S, q i ≤ ∏ i ∈ S, F i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have p1 : ∏ i ∈ S, F i ≤ 1 := prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
    nlinarith [hq a, mul_nonneg (sub_nonneg.2 (h1 a)) (sub_nonneg.2 p1)]

variable (hF : Fac9) (hb : ∀ i, 0 ≤ b i) (hy : 0 ≤ y) (hw : ∀ i, b i * y ≤ 1)
include hF hb hy hw

theorem prodF_low : 1 - ((∑ i, b i ^ 2) * y ^ 2 / 12 + 0.035 * (∑ i, b i ^ 3) * y ^ 3) ≤ ∏ i, Fl 1 (b i * y) := by
  have f (i : Fin n) := hF _ (mul_nonneg (hb i) hy) (hw i)
  refine le_trans (le_of_eq ?_) (prod_union_low (fun i => (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2.1) univ)
  rw [sum_add_distrib, mul_sum, sum_mul, sum_mul, sum_div]
  congr 2 <;> exact sum_congr rfl fun i _ => by ring
theorem prodF_erase (i : Fin n) : 1 - 0.17 * (∑ i, b i ^ 2) * y ^ 2 ≤ ∏ k ∈ univ.erase i, Fl 1 (b k * y) := by
  have f (i : Fin n) := hF _ (mul_nonneg (hb i) hy) (hw i)
  refine le_trans ?_ (prod_union_low (fun i => (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2.2.1) (univ.erase i))
  have : ∑ k ∈ univ.erase i, 0.17 * (b k * y) ^ 2 ≤ ∑ k, 0.17 * (b k * y) ^ 2 := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => by positivity
  have e : ∑ k, 0.17 * (b k * y) ^ 2 = 0.17 * (∑ i, b i ^ 2) * y ^ 2 := by rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
  linarith

/-- The lower bound of `G_S - 1`. -/
theorem Gb_low (S : Finset (Fin n)) :
    -((∑ i, b i ^ 2) * y ^ 2 / 12 + 0.035 * (∑ i, b i ^ 3) * y ^ 3) * 1 + y / 3 * (1 - 0.17 * (∑ i, b i ^ 2) * y ^ 2) * ∑ i ∈ S, b i ≤ Gb b y S - 1 := by
  have f (i : Fin n) := hF _ (mul_nonneg (hb i) hy) (hw i)
  have R0 : 0 ≤ ∏ i ∈ Sᶜ, Fl 1 (b i * y) := prod_nonneg fun i _ => (f i).1
  have r := mul_le_mul_of_nonneg_right (replace_low (fun i => (f i).1) (fun i => (f i).2.1.trans (f i).2.2.2.2.1) S) R0
  rw [add_mul, prod_mul_prod_compl, sum_mul] at r
  rw [Gb, Gb_split (fun i => Fl 1 (b i * y)) fun i => Tl 1 (b i * y)]
  have p := prodF_low hF hb hy hw
  have t : y / 3 * (1 - 0.17 * (∑ i, b i ^ 2) * y ^ 2) * ∑ i ∈ S, b i ≤
      ∑ i ∈ S, (Tl 1 (b i * y) - Fl 1 (b i * y)) * (∏ k ∈ S.erase i, Fl 1 (b k * y)) * ∏ i ∈ Sᶜ, Fl 1 (b i * y) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc (_ - _), erase_split _ hi]
    have a := prodF_erase hF hb hy hw i
    have p0 : 0 ≤ ∏ k ∈ univ.erase i, Fl 1 (b k * y) := prod_nonneg fun k _ => (f k).1
    have a1 := mul_le_mul_of_nonneg_left a (div_nonneg (mul_nonneg (hb i) hy) zero_le_three)
    have a2 := mul_le_mul_of_nonneg_right (f i).2.2.2.2.2.2.1 p0
    linear_combination a1 + a2
  linarith

/-- The upper bound of `G_S - 1`. -/
theorem Gb_up (S : Finset (Fin n)) : Gb b y S - 1 ≤ (exp (-((∑ i, b i ^ 2) * y ^ 2 / 12)) - 1) * 1 +
    1 / 2 * (∑ i ∈ S, exp (b i * y / 2) * (b i * y) / 3 * ∏ _ ∈ S.erase i, 1 +
      ∑ i ∈ S, exp (b i * y / 2) * (b i * y) / 3 * ∏ k ∈ S.erase i, exp (b k * y / 3)) := by
  have w0 (i : Fin n) : 0 ≤ b i * y := mul_nonneg (hb i) hy
  have f (i : Fin n) := hF _ (w0 i) (hw i)
  have R0 : 0 ≤ ∏ i ∈ Sᶜ, Fl 1 (b i * y) := prod_nonneg fun i _ => (f i).1
  have R1 : ∏ i ∈ Sᶜ, Fl 1 (b i * y) ≤ 1 := prod_le_one₀ (fun i _ => (f i).1) fun i _ => (f i).2.1
  have T0 (i : Fin n) : 0 ≤ Tl 1 (b i * y) := zero_le_one.trans (f i).2.2.2.2.1
  have FT (i : Fin n) : Fl 1 (b i * y) ≤ Tl 1 (b i * y) := (f i).2.1.trans (f i).2.2.2.2.1
  have r := mul_le_mul_of_nonneg_right (replace_up (fun i => (f i).1) FT S) R0
  rw [sub_mul, prod_mul_prod_compl] at r
  rw [Gb, Gb_split (fun i => Fl 1 (b i * y)) fun i => Tl 1 (b i * y)]
  have p : ∏ i, Fl 1 (b i * y) ≤ exp (-((∑ i, b i ^ 2) * y ^ 2 / 12)) := by
    refine (prod_le_prod₀ (fun i _ => (f i).1) fun i _ => Fl_exp (w0 i) (hw i)).trans (le_of_eq ?_)
    rw [← exp_sum, sum_neg_distrib, sum_mul, sum_div]; congr 2; exact sum_congr rfl fun i _ => by ring
  have c0 (i : Fin n) : 0 ≤ exp (b i * y / 2) * (b i * y) / 3 := div_nonneg (mul_nonneg (exp_pos _).le (w0 i)) zero_le_three
  have m1 : ∑ i ∈ S, (Tl 1 (b i * y) - Fl 1 (b i * y)) * ∏ k ∈ S.erase i, Fl 1 (b k * y) ≤
      ∑ i ∈ S, exp (b i * y / 2) * (b i * y) / 3 * ∏ k ∈ S.erase i, 1 := sum_le_sum fun i _ =>
    mul_le_mul (f i).2.2.2.2.2.2.2 (prod_le_prod₀ (fun k _ => (f k).1) fun k _ => (f k).2.1) (prod_nonneg fun k _ => (f k).1) (c0 i)
  have m2 : ∑ i ∈ S, (Tl 1 (b i * y) - Fl 1 (b i * y)) * ∏ k ∈ S.erase i, Tl 1 (b k * y) ≤
      ∑ i ∈ S, exp (b i * y / 2) * (b i * y) / 3 * ∏ k ∈ S.erase i, exp (b k * y / 3) := sum_le_sum fun i _ =>
    mul_le_mul (f i).2.2.2.2.2.2.2 (prod_le_prod₀ (fun k _ => T0 k) fun k _ => (f k).2.2.2.2.2.1) (prod_nonneg fun k _ => T0 k) (c0 i)
  have n0 : 0 ≤ ∑ i ∈ S, (Tl 1 (b i * y) - Fl 1 (b i * y)) * ∏ k ∈ S.erase i, Fl 1 (b k * y) +
      ∑ i ∈ S, (Tl 1 (b i * y) - Fl 1 (b i * y)) * ∏ k ∈ S.erase i, Tl 1 (b k * y) :=
    add_nonneg (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (FT i)) (prod_nonneg fun k _ => (f k).1))
      (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (FT i)) (prod_nonneg fun k _ => T0 k))
  have r2 := mul_le_mul_of_nonneg_left R1 (div_nonneg n0 zero_le_two)
  linarith

end
end Every.Band.Dual.Sig
