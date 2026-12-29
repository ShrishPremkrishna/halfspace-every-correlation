import Band.Mask.LogTest
import Wide.StarMean
import Wide.Delta

/-! # The surplus `δ` of the mask from below, and the tents. `p = (1-r)/2` from `1/20` to `1/4` -/
namespace Every.Band
open Real Finset Noise Every.Erasure OP Wide MeasureTheory
noncomputable section
variable {n : ℕ} {p : ℝ} {v : Fin n → ℝ}

/-- The indicator of the mask at `i`, centered. -/
def cn (p : ℝ) (i : Fin n) (I : Finset (Fin n)) : ℝ := (if i ∈ I then 1 else 0) - p

theorem gauss_split (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : exp (-t ^ 2 / 2) = ∏ i, exp (-(p * (t * v i / √p) ^ 2 / 2) + (t ^ 2 * v i ^ 2 / 2 - t ^ 2 * v i ^ 2 / 2)) ∨ p ≤ 0 := by
  rcases le_or_gt p 0 with h | h
  · exact .inr h
  left; rw [← exp_sum]; congr 1
  have e : ∀ i, -(p * (t * v i / √p) ^ 2 / 2) + (t ^ 2 * v i ^ 2 / 2 - t ^ 2 * v i ^ 2 / 2) = -t ^ 2 / 2 * v i ^ 2 := fun i => by
    rw [div_pow, sq_sqrt h.le]; field_simp; ring
  simp only [e]; rw [← mul_sum, hv, mul_one]

theorem phi_gauss (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) : exp (-t ^ 2 / 2) ≤ phi p v t := by
  rcases gauss_split (p := p) hv t with h | h
  · rw [h]; refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ?_
    rw [sub_self, add_zero]; exact gauss_low hp hp1 _
  · linarith

/-- (9.3), before the integral. -/
theorem phi_quart (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) (t : ℝ) :
    exp (-t ^ 2 / 2) * (1 + ((1 - 3 * p) / (24 * p) * B4 v * t ^ 4 - 7 / 10000 / p ^ 2 * (∑ i, v i ^ 6) * t ^ 6)) ≤ phi p v t := by
  have h0 : 0 < p := by linarith
  have h1 : exp (-t ^ 2 / 2 + ((1 - 3 * p) / (24 * p) * B4 v * t ^ 4 - 7 / 10000 / p ^ 2 * (∑ i, v i ^ 6) * t ^ 6)) ≤ phi p v t := by
    have e : -t ^ 2 / 2 + ((1 - 3 * p) / (24 * p) * B4 v * t ^ 4 - 7 / 10000 / p ^ 2 * (∑ i, v i ^ 6) * t ^ 6) =
        ∑ i, (-(p * (t * v i / √p) ^ 2 / 2) + p * ((1 - 3 * p) / 24 * (t * v i / √p) ^ 4 - 7 / 10000 * (t * v i / √p) ^ 6)) := by
      have k : ∀ i, -(p * (t * v i / √p) ^ 2 / 2) + p * ((1 - 3 * p) / 24 * (t * v i / √p) ^ 4 - 7 / 10000 * (t * v i / √p) ^ 6) =
          -t ^ 2 / 2 * v i ^ 2 + ((1 - 3 * p) / (24 * p) * t ^ 4 * v i ^ 4 - 7 / 10000 / p ^ 2 * t ^ 6 * v i ^ 6) := fun i => by
        rw [show (t * v i / √p) ^ 4 = ((t * v i / √p) ^ 2) ^ 2 by ring, show (t * v i / √p) ^ 6 = ((t * v i / √p) ^ 2) ^ 3 by ring, div_pow, sq_sqrt h0.le]
        field_simp
      simp only [k]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hv, B4]; ring
    rw [e, exp_sum]; exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => log_test hp hp1 _
  refine le_trans ?_ h1
  rw [exp_add]; exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((1 - 3 * p) / (24 * p) * B4 v * t ^ 4 - 7 / 10000 / p ^ 2 * (∑ i, v i ^ 6) * t ^ 6)]) (exp_pos _).le

theorem gauss_ii (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * exp (-t ^ 2 / 2)) (Set.Ioi 0) := by
  have h := TI_integrable k (c := 1 / 2) (L := 0) (by norm_num)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only []; congr 2; ring

theorem del_nonneg (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) : 0 ≤ del p v := by
  rw [(del_int p v).2]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => div_nonneg (by linarith [phi_gauss hp hp1 hv t]) (sq_nonneg t))

/-- (9.3). -/
theorem del_ge (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) :
    k0 * ((1 - 3 * p) / (24 * p) * B4 v - 21 / 10000 / p ^ 2 * ∑ i, v i ^ 6) ≤ del p v := by
  obtain ⟨-, g2, g4⟩ := gauss_moments
  set b := (1 - 3 * p) / (24 * p) * B4 v with hb
  set d := 7 / 10000 / p ^ 2 * ∑ i, v i ^ 6 with hd
  have i1 := ((gauss_ii 2).const_mul b).sub ((gauss_ii 4).const_mul d)
  have h := setIntegral_mono_on i1 (del_int p v).1 measurableSet_Ioi fun t ht => by
    have t0 : 0 < t := ht
    rw [le_div_iff₀ (by positivity)]
    have := phi_quart hp hp1 hv t
    rw [← hb, ← hd] at this
    simp only [Pi.sub_apply]; nlinarith only [this]
  have e : (∫ t in Set.Ioi (0 : ℝ), ((fun t => b * (t ^ 2 * exp (-t ^ 2 / 2))) - fun t => d * (t ^ 4 * exp (-t ^ 2 / 2))) t) =
      b * (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * exp (-t ^ 2 / 2)) - d * ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * exp (-t ^ 2 / 2) := by
    rw [integral_sub' ((gauss_ii 2).const_mul b) ((gauss_ii 4).const_mul d), integral_const_mul, integral_const_mul]
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / π by positivity)
  rw [← (del_int p v).2] at h2
  refine le_trans (le_of_eq ?_) h2
  simp only [hb, hd]
  linear_combination (-((1 - 3 * p) / (24 * p) * B4 v)) * g2 + (7 / 10000 / p ^ 2 * ∑ i, v i ^ 6) * g4

/-! ## The tents -/

theorem free_cn {i j : Fin n} (h : j ≠ i) : Free i fun I (_ : Cube n) => cn p j I := ⟨fun I _ => by simp [cn, h], fun _ _ => rfl⟩

theorem EQ_cn (p : ℝ) (i : Fin n) : (EQ p fun I (_ : Cube n) => cn p i I) = 0 := by
  have h : EI p (fun I => if i ∈ I then (1 : ℝ) else 0) = p := by simpa using EI_ind p {i}
  simp only [cn]; rw [EQ_sub, EQ_const, EQ]; simp only [Ex_const]; rw [h, sub_self]

/-- The characteristic function against one coordinate of the mask. -/
theorem EQ_cos_cn (p : ℝ) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ph p (t * v i) * (EQ p fun I x => cn p i I * cos (t * zq p v I x)) = -(p * (1 - p) * (1 - cos (t * v i / √p))) * phi p v t := by
  have h := EQ_coords (p := p) (fun j => t * v j) (fun β w => w * cos β) (fun β s w => by simp only [cos_add, cos_sub]; ring)
    (W := fun I _ => cn p i I) (univ.erase i) fun j hj => free_cn (mem_erase.1 hj).1.symm
  have e1 : ∀ (I : Finset (Fin n)) (x : Cube n), t * zq p v I x = ∑ j, t * v j * Yv p I x j := fun I x => by
    rw [zq_eq, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e2 : (univ : Finset (Fin n)) \ univ.erase i = {i} := by ext j; simp
  rw [e2] at h
  simp only [e1]; rw [h]
  have e3 : ∀ (I : Finset (Fin n)) (x : Cube n), cn p i I * cos (∑ j ∈ {i}, t * v j * Yv p I x j) = ((1 - p) * cos (t * v i / √p) + p) * cn p i I + p * (1 - p) * (cos (t * v i / √p) - 1) := fun I x => by
    rw [sum_singleton]
    by_cases hi : i ∈ I
    · cases hx : x i <;> simp only [Yv, cn, hi, hx, sg, ite_true, Bool.false_eq_true, ite_false]
      · rw [show t * v i * (-1 / √p) = -(t * v i / √p) by ring, cos_neg]; ring
      · rw [show t * v i * (1 / √p) = t * v i / √p by ring]; ring
    · simp only [Yv, cn, hi, ite_false, mul_zero, cos_zero]; ring
  rw [EQ_congr e3, EQ_add, EQ_mul_left, EQ_cn, EQ_const, phi, ← mul_prod_erase univ _ (mem_univ i)]; ring

/-- One tent. -/
theorem tent_le (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) (i : Fin n) :
    (EQ p fun I x => |zq p v I x| * cn p i I) ≤ p * (1 - p) * (k0 * T0 p / (2 * p) * v i ^ 2 + 2 / (1 - 2 * p) * del p v) := by
  have h0 : 0 < p := by linarith
  have hq : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have h := EQ_integral (p := p) fun I (x : Cube n) => (one_sub_cos_integrable (zq p v I x)).mul_const (cn p i I)
  set S : ℝ → ℝ := fun t => EQ p fun I x => (1 - cos (t * zq p v I x)) / t ^ 2 * cn p i I with hS
  have eS : ∀ t, S t = -(EQ p fun I x => cn p i I * cos (t * zq p v I x)) / t ^ 2 := fun t => by
    have : ∀ (I : Finset (Fin n)) (x : Cube n), (1 - cos (t * zq p v I x)) / t ^ 2 * cn p i I = 1 / t ^ 2 * cn p i I - 1 / t ^ 2 * (cn p i I * cos (t * zq p v I x)) := fun I x => by ring
    rw [hS]; simp only []; rw [EQ_congr this, EQ_sub, EQ_mul_left, EQ_mul_left, EQ_cn]; ring
  obtain ⟨iδ, eδ⟩ := del_int p v
  have i1 := (((gauss_ii 0).const_mul (T0 p / (2 * p) * v i ^ 2)).add (iδ.const_mul (2 / (1 - 2 * p)))).const_mul (p * (1 - p))
  have hm := setIntegral_mono_on h.1 i1 measurableSet_Ioi fun t ht => by
    have t0 : 0 < t := ht
    change S t ≤ p * (1 - p) * (T0 p / (2 * p) * v i ^ 2 * (t ^ 0 * exp (-t ^ 2 / 2)) + 2 / (1 - 2 * p) * ((phi p v t - exp (-t ^ 2 / 2)) / t ^ 2))
    have hc := EQ_cos_cn p v i t
    obtain ⟨q1, q2⟩ := tent_quot hp hp1 (t * v i / √p)
    have hf : 0 < ph p (t * v i) := (exp_pos _).trans_le (gauss_low hp hp1 _)
    rw [show 1 - p * (1 - cos (t * v i / √p)) = ph p (t * v i) from rfl] at q1 q2
    rw [show (t * v i / √p) ^ 2 = t ^ 2 * v i ^ 2 / p by rw [div_pow, sq_sqrt h0.le, mul_pow]] at q1
    set w := 1 - cos (t * v i / √p)
    set X := EQ p fun I x => cn p i I * cos (t * zq p v I x)
    set N := exp (-t ^ 2 / 2) with hN
    have hN0 : 0 < N := exp_pos _
    have hφ := phi_gauss hp hp1 hv t
    have k1 := mul_le_mul_of_nonneg_left q1 hN0.le
    have k2 := mul_le_mul_of_nonneg_left q2 (sub_nonneg.2 hφ)
    have k3 : -X ≤ p * (1 - p) * (N * (T0 p * (t ^ 2 * v i ^ 2 / p) / 2) + (phi p v t - N) * (2 / (1 - 2 * p))) := by
      refine le_of_mul_le_mul_left ?_ hf
      calc ph p (t * v i) * -X = p * (1 - p) * (N * w + (phi p v t - N) * w) := by linear_combination -hc
        _ ≤ p * (1 - p) * (N * (T0 p * (t ^ 2 * v i ^ 2 / p) / 2 * ph p (t * v i)) + (phi p v t - N) * (2 / (1 - 2 * p) * ph p (t * v i))) :=
            mul_le_mul_of_nonneg_left (add_le_add k1 k2) hq.le
        _ = _ := by ring
    rw [eS, div_le_iff₀ (by positivity)]
    refine k3.trans (le_of_eq ?_)
    field_simp
  have e1 : (EQ p fun I x => |zq p v I x| * cn p i I) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), S t := by
    rw [hS, ← h.2, ← EQ_mul_left]; refine EQ_congr fun I x => ?_
    rw [integral_mul_const, ← mul_assoc, ← abs_eq_int]
  rw [e1]
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 / π by positivity)).trans (le_of_eq ?_)
  have e2 := integral_add' ((gauss_ii 0).const_mul (T0 p / (2 * p) * v i ^ 2)) (iδ.const_mul (2 / (1 - 2 * p)))
  rw [integral_const_mul]
  erw [e2]
  rw [integral_const_mul, integral_const_mul, eδ, ← gauss_moments.1]; ring
end
end Every.Band
