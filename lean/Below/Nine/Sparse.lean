import Below.Nine.Large
import Below.Nine.Upper

/-! # `E |T| ≥ κ - .126 B/p` -/
namespace Every.Nine
open Real Finset MeasureTheory Noise Every.Erasure Every.Erasure.Wide Every.One
open Every.Erasure.OP hiding hh
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {p : ℝ}

/-! ## `u ≤ 3`: concavity between the points `k/10`, a tangent on the other side -/

/-- `w_k`, rational. -/
def wq : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) / (k + 2) * wq k

theorem wq_eq : ∀ k, (wq k : ℝ) = wk k
  | 0 => by rw [wq, wk_zero]; norm_num
  | 1 => by rw [wq, wk_one]; norm_num
  | k + 2 => by rw [wq, wk_step, ← wq_eq k]; push_cast; ring

/-- The partial sum at `k/10`, with `.9048374` for `e^(-1/10)`. -/
def pq (k : ℕ) : ℚ := (9048374 / 10000000) ^ k * (k / 10 * ∑ j ∈ range 13, (k / 10) ^ j / (j.factorial : ℚ) * (wq j + wq (j + 1)))

theorem exp_tenth : (9048374 / 10000000 : ℝ) ≤ exp (-(1 / 10)) := by
  have h := Real.exp_bound' (x := 1 / 10) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
  refine h.trans ?_
  norm_num [sum_range_succ, Nat.factorial]

theorem wk_nonneg (k : ℕ) : 0 ≤ wk k := by
  have : ∀ k, 0 ≤ wq k := by
    intro k; induction k using Nat.twoStepInduction with
    | zero => norm_num [wq]
    | one => norm_num [wq]
    | more k h _ => rw [wq]; positivity
  rw [← wq_eq]; exact_mod_cast this k

theorem pq_le (k : ℕ) : (pq k : ℝ) ≤ mE (k / 10) := by
  refine le_trans ?_ (mE_ge 13 (by positivity))
  rw [pq, pS]; push_cast
  simp only [wq_eq]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (by positivity) (add_nonneg (wk_nonneg _) (wk_nonneg _))))
  have : exp (-((k : ℝ) / 10)) = exp (-(1 / 10)) ^ k := by rw [← exp_natCast_mul]; congr 1; ring
  rw [this]; exact pow_le_pow_left₀ (by norm_num) exp_tenth k

/-- A linear function above the target, touching near `w²`. -/
def tl (w u : ℚ) : ℚ := 79789 / 100000 * (u + w ^ 2) / (2 * w) - 126 / 1000 * (3 * w ^ 2 - u) / (2 * w ^ 3)

theorem tl_ge {w : ℚ} (hw : 0 < w) {u : ℝ} (hu : 0 < u) : k0 * √u - 0.126 / √u ≤ 79789 / 100000 * (u + w ^ 2) / (2 * w) - 126 / 1000 * (3 * w ^ 2 - u) / (2 * w ^ 3) := by
  have hw : (0 : ℝ) < w := by exact_mod_cast hw
  have r := sqrt_pos.2 hu
  have r2 : √u ^ 2 = u := sq_sqrt hu.le
  generalize (w : ℝ) = w at *
  rw [← r2, sqrt_sq r.le]
  set x := √u
  have h1 : k0 * x ≤ 79789 / 100000 * (x ^ 2 + w ^ 2) / (2 * w) := by
    rw [le_div_iff₀ (by positivity)]
    have k : k0 ≤ 79789 / 100000 := by linarith [k0_num.2]
    have := mul_le_mul_of_nonneg_right k (show 0 ≤ x * (2 * w) by positivity)
    nlinarith [sq_nonneg (x - w)]
  have h2 : 126 / 1000 * (3 * w ^ 2 - x ^ 2) / (2 * w ^ 3) ≤ 0.126 / x := by
    rw [div_le_div_iff₀ (by positivity) r]
    nlinarith [mul_nonneg (sq_nonneg (x - w)) (show 0 ≤ x + 2 * w by positivity)]
  linarith

/-- The points of contact, in `1/50`. -/
def cs : List ℕ := [22, 27, 32, 35, 39, 42, 44, 46, 49, 51, 53, 55, 57, 60, 62, 64, 66, 67, 69, 71, 73, 75, 76, 78, 80, 81, 83, 84, 86]

theorem cs_ok : ∀ k < 29, 0 < cs.getD k 0 ∧ tl (cs.getD k 0 / 50) ((k + 1) / 10) ≤ pq (k + 1) ∧ tl (cs.getD k 0 / 50) ((k + 2) / 10) ≤ pq (k + 2) := by decide +kernel

theorem mE_mid {u : ℝ} (h0 : 0.1 ≤ u) (h1 : u < 3) : k0 * √u - 0.126 / √u ≤ mE u := by
  have u0 : 0 < u := by linarith
  obtain ⟨j, j1, j2, j3⟩ : ∃ j : ℕ, (j : ℝ) ≤ 10 * u ∧ 10 * u < j + 1 ∧ 1 ≤ j :=
    ⟨⌊10 * u⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one _, Nat.le_floor (by push_cast; linarith)⟩
  have j4 : j < 30 := by have : (j : ℝ) < 30 := by linarith
                         exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c0, c1, c2⟩ := cs_ok k (by omega)
  set w : ℚ := cs.getD k 0 / 50 with hw
  have w0 : 0 < w := by rw [hw]; have : (0 : ℚ) < (cs.getD k 0 : ℕ) := by exact_mod_cast c0
                        positivity
  refine (tl_ge w0 u0).trans ?_
  have d1 : ((tl w ((k + 1) / 10) : ℚ) : ℝ) ≤ mE ((k + 1) / 10) := by
    have := pq_le (k + 1); push_cast at this; exact le_trans (by exact_mod_cast c1) this
  have d2 : ((tl w ((k + 2) / 10) : ℚ) : ℝ) ≤ mE ((k + 2) / 10) := by
    have := pq_le (k + 2); push_cast at this; exact le_trans (by exact_mod_cast c2) this
  push_cast at j1 j2
  have cc := mE_concave (u := (k + 1) / 10) (v := (k + 2) / 10) (l := k + 2 - 10 * u) (m := 10 * u - (k + 1)) (by positivity) (by positivity) (by linarith) (by linarith) (by ring)
  rw [show (k + 2 - 10 * u) * (((k : ℝ) + 1) / 10) + (10 * u - (k + 1)) * ((k + 2) / 10) = u by ring] at cc
  refine le_trans ?_ cc
  have a1 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ (k : ℝ) + 2 - 10 * u by linarith)
  have a2 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ 10 * u - ((k : ℝ) + 1) by linarith)
  refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast w0.ne'
  rw [tl, tl]; push_cast; field_simp; ring

/-- `E(u) ≥ κ √u - .126/√u` for every `u > 0`. -/
theorem mE_low {u : ℝ} (u0 : 0 < u) : k0 * √u - 0.126 / √u ≤ mE u := by
  rcases le_or_gt 3 u with h | h
  · exact mE_large h
  rcases le_or_gt 0.1 u with h1 | h1
  · exact mE_mid h1 h
  · refine le_trans ?_ (mE_nonneg u0.le)
    have r := sqrt_pos.2 u0
    have : k0 * √u ≤ 0.126 / √u := by
      rw [le_div_iff₀ r, mul_assoc, ← sq, sq_sqrt u0.le]
      have := mul_le_mul k0_lt.le h1.le u0.le (by norm_num)
      norm_num at this ⊢; linarith
    linarith

/-! ## The mixture -/

/-- One component, at `u = p/b²`... with `b` its scale: `u b² = 1`. -/
theorem comp {u b : ℝ} (hu : 0 < u) (hb : u * b ^ 2 = 1) : IntegrableOn (fun t : ℝ => (1 - exp (-(u * (1 - cos (t * b))))) / t ^ 2) (Set.Ioi 0) ∧
    k0 - 0.126 / u ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - exp (-(u * (1 - cos (t * b))))) / t ^ 2 := by
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb
  constructor
  · have h := (one_sub_cos_integrable b).const_mul u
    refine Integrable.mono' h (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun z _ => ?_))
    have hc : 0 ≤ u * (1 - cos (z * b)) := mul_nonneg hu.le (by linarith [cos_le_one (z * b)])
    have h1 : exp (-(u * (1 - cos (z * b)))) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg z)), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [add_one_le_exp (-(u * (1 - cos (z * b))))]) (sq_nonneg z)
  have b1 : 0 < |b| := abs_pos.2 b0
  have h := integral_comp_mul_left_Ioi (fun z : ℝ => (1 - exp (-(u * (1 - cos z)))) / z ^ 2) 0 b1
  rw [mul_zero, smul_eq_mul] at h
  have e : ∀ t : ℝ, (1 - exp (-(u * (1 - cos (t * b))))) / t ^ 2 = |b| ^ 2 * ((1 - exp (-(u * (1 - cos (|b| * t))))) / (|b| * t) ^ 2) := fun t => by
    have : cos (|b| * t) = cos (t * b) := by
      rcases abs_choice b with h | h <;> rw [h]
      · rw [mul_comm]
      · rw [← cos_neg]; congr 1; ring
    rw [this, mul_pow]; field_simp
  simp only [e]
  rw [integral_const_mul, h]
  have e2 : 2 / π * (|b| ^ 2 * (|b|⁻¹ * ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-(u * (1 - cos x)))) / x ^ 2)) = |b| * mE u := by rw [mE]; field_simp
  rw [e2]
  have r := sqrt_pos.2 hu
  have bs : |b| = 1 / √u := by
    refine (sq_eq_sq₀ b1.le (by positivity)).1 ?_
    rw [sq_abs, div_pow, one_pow, sq_sqrt hu.le, eq_div_iff hu.ne']; linarith
  have m := mul_le_mul_of_nonneg_left (mE_low hu) b1.le
  refine le_trans (le_of_eq ?_) m
  have r2 : √u ^ 2 = u := sq_sqrt hu.le
  rw [bs, ← r2, sqrt_sq r.le]; field_simp

theorem phi_mix (hp : 0 < p) (hv : ∑ i, v i ^ 2 = 1) (hp1 : p ≤ 1 / 20) (t : ℝ) :
    phi p v t ≤ ∑ i, v i ^ 2 * exp (-(p / v i ^ 2 * (1 - cos (t * (v i / √p))))) := by
  have h1 : phi p v t ≤ exp (∑ i, v i ^ 2 * -(p / v i ^ 2 * (1 - cos (t * (v i / √p))))) := by
    rw [phi, exp_sum]
    refine prod_le_prod₀ (fun i _ => (ph_pos hp hp1 _).le) fun i _ => ?_
    rw [ph, mul_div_assoc]
    by_cases h0 : v i = 0
    · simp [h0]
    · have : v i ^ 2 * -(p / v i ^ 2 * (1 - cos (t * (v i / √p)))) = -(p * (1 - cos (t * (v i / √p)))) := by field_simp
      rw [this]; linarith [add_one_le_exp (-(p * (1 - cos (t * (v i / √p)))))]
  refine h1.trans ?_
  have := convexOn_exp.map_sum_le (t := univ) (w := fun i => v i ^ 2) (p := fun i => -(p / v i ^ 2 * (1 - cos (t * (v i / √p))))) (fun i _ => sq_nonneg _) hv (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

/-- The mean of the absolute value of the visible part. -/
theorem sparse_low : SparseLow := fun n v hv => by
  set p : ℝ := 1 / 20 with hp
  have p0 : 0 < p := by rw [hp]; norm_num
  obtain ⟨i0, h0⟩ := abs_shift (p := p) v 0
  simp only [add_zero, mul_zero, cos_zero, one_mul] at i0 h0
  set g : Fin n → ℝ → ℝ := fun i t => v i ^ 2 * ((1 - exp (-(p / v i ^ 2 * (1 - cos (t * (v i / √p)))))) / t ^ 2) with hg
  have c : ∀ i, IntegrableOn (g i) (Set.Ioi 0) ∧ v i ^ 2 * k0 - 0.126 / p * v i ^ 4 ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), g i t := fun i => by
    by_cases h : v i = 0
    · simp [hg, h]
    · have v2 : 0 < v i ^ 2 := by positivity
      obtain ⟨a1, a2⟩ := comp (u := p / v i ^ 2) (b := v i / √p) (by positivity) (by rw [div_pow, sq_sqrt p0.le]; field_simp)
      refine ⟨a1.const_mul _, ?_⟩
      simp only [hg]; rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left a2 v2.le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
      field_simp
  rw [h0]
  have le : ∑ i, 2 / π * ∫ t in Set.Ioi (0 : ℝ), g i t ≤ 2 / π * ∫ t in Set.Ioi (0 : ℝ), (1 - phi p v t) / t ^ 2 := by
    rw [← mul_sum, ← integral_finsetSum _ fun i _ => (c i).1]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_finsetSum _ fun i _ => (c i).1) i0 measurableSet_Ioi fun t _ => ?_) (by positivity)
    have := phi_mix p0 hv (by rw [hp]) t
    have e : ∑ i, g i t = (1 - ∑ i, v i ^ 2 * exp (-(p / v i ^ 2 * (1 - cos (t * (v i / √p)))))) / t ^ 2 := by
      nth_rw 1 [← hv]; rw [← sum_sub_distrib, sum_div]; exact sum_congr rfl fun i _ => by simp only [hg]; ring
    rw [e]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  refine le_trans ?_ ((sum_le_sum fun i _ => (c i).2).trans le)
  rw [sum_sub_distrib, ← sum_mul, hv, ← mul_sum, y0, sq_sqrt (B4_nonneg v), B4, ← hp]
  exact le_of_eq (by ring)

/-- The upper bound at `q = .9`, without hypotheses. -/
theorem upperNine : UpperNine := upper_nine sparse_low
end
end Every.Nine
