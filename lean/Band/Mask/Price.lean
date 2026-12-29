import Band.Mask.Gram
import Band.Mask.Char
import Common.Assembly

/-! # The price of the mask: the first moments of the visible sign, Cauchy with the mixed terms -/
namespace Every.Band
open Real Finset Noise Every.Erasure OP Wide
noncomputable section
variable {n : ℕ} {p : ℝ} {v a : Fin n → ℝ}

/-- `Q_i` and `y = E h T`. -/
def Q1 (p : ℝ) (a : Fin n → ℝ) (i : Fin n) : ℝ := EQ p fun I x => vis a I x * Yv p I x i
def yy (p : ℝ) (a v : Fin n → ℝ) : ℝ := EQ p fun I x => vis a I x * zq p v I x
/-- The off-diagonal sum of the mixed terms. -/
def offN (p : ℝ) (a : Fin n → ℝ) : ℝ := ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, Nm p a q.1.1 q.1.2 ^ 2
/-- `L`. -/
def LL (p : ℝ) (a v : Fin n → ℝ) : ℝ := ∑ i, (Q1 p a i - yy p a v * v i) ^ 2 + 2 * ((1 - 2 * p) / (4 * p * (1 - p) ^ 2)) * offN p a

theorem off_sum (F : Fin n → Fin n → ℝ) : (∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, F q.1.1 q.1.2) + ∑ i, F i i = ∑ i, ∑ j, F i j := by
  have h1 : (∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, F q.1.1 q.1.2) = ∑ q : Fin n × Fin n, if q.1 ≠ q.2 then F q.1 q.2 else 0 := by
    rw [← sum_filter]; exact (sum_subtype (univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2) (by simp) fun q => F q.1 q.2).symm
  rw [h1, Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => F i j) (mem_univ i)]
  simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
  rw [add_comm]; congr 1
  exact sum_congr rfl fun j hj => ite_eq_left (mem_erase.1 hj).1.symm

theorem vis_le (a : Fin n → ℝ) (I : Finset (Fin n)) (x : Cube n) : |vis a I x| ≤ 1 := by
  unfold vis; rcases Real.sign_apply_eq (lin (restr a I) x) with h | h | h <;> rw [h] <;> simp

theorem yy_eq (p : ℝ) (a v : Fin n → ℝ) : yy p a v = ∑ i, v i * Q1 p a i := by
  simp only [yy, Q1, ← EQ_mul_left]; rw [← EQ_sum]
  exact EQ_congr fun I x => by rw [zq_eq, mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem Nm_diag (p : ℝ) (a : Fin n → ℝ) (i : Fin n) : Nm p a i i = (1 - p) * Q1 p a i := by
  rw [Nm, Q1, ← EQ_mul_left]; refine EQ_congr fun I x => ?_
  by_cases h : i ∈ I <;> simp [Yv, h]; ring

theorem yy_le (hp : 0 ≤ p) (hp1 : p ≤ 1) : yy p a v ≤ k0 - del p v := by
  rw [del, sub_sub_cancel]
  refine EQ_mono hp hp1 fun I x => ?_
  calc _ ≤ |vis a I x * zq p v I x| := le_abs_self _
    _ = |vis a I x| * |zq p v I x| := abs_mul _ _
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right (vis_le a I x) (abs_nonneg (zq p v I x)); linarith

/-- The moment against `∑ v_i² (1_i - p)`, both ways. -/
theorem moment (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1) :
    (1 - p) * ∑ i, v i ^ 3 * Q1 p a i + (∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, v q.1.1 * v q.1.2 ^ 2 * Nm p a q.1.1 q.1.2) ≤
      (1 - p) * (k0 * T0 p / 2 * B4 v + 2 * p / (1 - 2 * p) * (k0 - yy p a v)) := by
  have h0 : 0 < p := by linarith
  have hr : 0 < 1 - 2 * p := by linarith
  have e1 : (1 - p) * ∑ i, v i ^ 3 * Q1 p a i + (∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, v q.1.1 * v q.1.2 ^ 2 * Nm p a q.1.1 q.1.2) =
      EQ p fun I x => vis a I x * zq p v I x * ∑ j, v j ^ 2 * cn p j I := by
    have h1 := off_sum fun i j => v i * v j ^ 2 * Nm p a i j
    have h2 : ∑ i, v i * v i ^ 2 * Nm p a i i = (1 - p) * ∑ i, v i ^ 3 * Q1 p a i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [Nm_diag]; ring
    rw [h2] at h1
    rw [add_comm, h1]
    simp only [Nm, ← EQ_mul_left, ← EQ_sum]
    refine EQ_congr fun I x => ?_
    rw [zq_eq, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by rw [cn]; ring
  have e2 : (EQ p fun I x => vis a I x * zq p v I x * ∑ j, v j ^ 2 * cn p j I) ≤
      EQ p fun I x => ∑ j, v j ^ 2 * (|zq p v I x| * cn p j I) + (p * |zq p v I x| - p * (vis a I x * zq p v I x)) := by
    refine EQ_mono h0.le (by linarith) fun I x => ?_
    have h1 : -p ≤ ∑ j, v j ^ 2 * cn p j I := by
      have : ∑ j, v j ^ 2 * -p ≤ ∑ j, v j ^ 2 * cn p j I := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by unfold cn; split_ifs <;> linarith) (sq_nonneg _)
      rwa [← sum_mul, hv, one_mul] at this
    have h2 : vis a I x * zq p v I x ≤ |zq p v I x| := (le_abs_self _).trans (by
      rw [abs_mul]; have := mul_le_mul_of_nonneg_right (vis_le a I x) (abs_nonneg (zq p v I x)); linarith)
    have h3 : ∑ j, v j ^ 2 * (|zq p v I x| * cn p j I) = |zq p v I x| * ∑ j, v j ^ 2 * cn p j I := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h3]; nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ (∑ j, v j ^ 2 * cn p j I) + p by linarith)]
  rw [EQ_add, EQ_sum, EQ_sub, EQ_mul_left, EQ_mul_left] at e2
  simp only [EQ_mul_left] at e2
  have e3 : ∑ j, v j ^ 2 * (EQ p fun I x => |zq p v I x| * cn p j I) ≤ ∑ j, v j ^ 2 * (p * (1 - p) * (k0 * T0 p / (2 * p) * v j ^ 2 + 2 / (1 - 2 * p) * del p v)) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tent_le hp hp1 hv j) (sq_nonneg _)
  have e4 : ∑ j, v j ^ 2 * (p * (1 - p) * (k0 * T0 p / (2 * p) * v j ^ 2 + 2 / (1 - 2 * p) * del p v)) =
      (1 - p) * (k0 * T0 p / 2 * B4 v + 2 * p / (1 - 2 * p) * del p v) := by
    have : ∀ j, v j ^ 2 * (p * (1 - p) * (k0 * T0 p / (2 * p) * v j ^ 2 + 2 / (1 - 2 * p) * del p v)) =
        (1 - p) * (k0 * T0 p / 2) * v j ^ 4 + (1 - p) * (2 * p / (1 - 2 * p) * del p v) * v j ^ 2 := fun j => by field_simp
    simp only [this]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv, B4]; ring
  have e5 : (EQ p fun I x => |zq p v I x|) = k0 - del p v := by rw [del]; ring
  have e6 := yy_le (a := a) (v := v) h0.le (by linarith : p ≤ 1)
  have e7 : p * (k0 - del p v - yy p a v) ≤ (1 - p) * (2 * p / (1 - 2 * p) * (k0 - del p v - yy p a v)) := by
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [mul_div_assoc', le_div_iff₀ hr]; nlinarith
  rw [e1]
  refine e2.trans ?_
  rw [e5, show (EQ p fun I x => vis a I x * zq p v I x) = yy p a v from rfl]
  rw [e4] at e3; linarith

theorem two_cs {s1 s2 U W Z N : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hN : 0 ≤ N) (h1 : s1 ^ 2 ≤ U * Z) (h2 : s2 ^ 2 ≤ W * N) :
    (s1 + s2) ^ 2 ≤ (U + W) * (Z + N) := by
  have h3 : (s1 * s2) ^ 2 ≤ ((U * N + W * Z) / 2) ^ 2 := by
    calc _ = s1 ^ 2 * s2 ^ 2 := by ring
      _ ≤ U * Z * (W * N) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (U * N - W * Z)]
  have h4 := abs_le_of_sq_le_sq h3 (by positivity)
  nlinarith [(le_abs_self _).trans h4]

/-- The price: `Z² ≤ (D - B² + (t/r)(B - D)) L`. -/
theorem price (hp : 1 / 20 ≤ p) (hp1 : p ≤ 1 / 4) (hv : ∑ i, v i ^ 2 = 1)
    (hZ : 0 ≤ k0 * (1 - T0 p / 2) * B4 v - (B4 v + 2 * p / (1 - 2 * p)) * (k0 - yy p a v)) :
    (k0 * (1 - T0 p / 2) * B4 v - (B4 v + 2 * p / (1 - 2 * p)) * (k0 - yy p a v)) ^ 2 ≤
      (((∑ i, v i ^ 6) - B4 v ^ 2) + 2 * p / (1 - 2 * p) * (B4 v - ∑ i, v i ^ 6)) * LL p a v := by
  have h0 : 0 < p := by linarith
  have hr : 0 < 1 - 2 * p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hm := moment (a := a) hp hp1 hv
  set y := yy p a v with hy
  set B := B4 v with hB
  set D := ∑ i, v i ^ 6 with hD
  set s1 := ∑ i, (v i ^ 3 - B * v i) * (Q1 p a i - y * v i)
  set s2 := ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, v q.1.1 * v q.1.2 ^ 2 * Nm p a q.1.1 q.1.2 with hs2
  have hB' : ∑ i, v i ^ 4 = B := rfl
  have e1 : ∑ i, v i ^ 3 * Q1 p a i = y * B + s1 := by
    have k : ∀ i, (v i ^ 3 - B * v i) * (Q1 p a i - y * v i) = v i ^ 3 * Q1 p a i - y * v i ^ 4 - B * (v i * Q1 p a i) + B * y * v i ^ 2 := fun i => by ring
    have : s1 = (∑ i, v i ^ 3 * Q1 p a i) - y * B - B * y + B * y * 1 := by
      simp only [s1, k]; rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hv, hB', ← yy_eq p a v]
    linarith
  have c1 : s1 ^ 2 ≤ (D - B ^ 2) * ∑ i, (Q1 p a i - y * v i) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => v i ^ 3 - B * v i) fun i => Q1 p a i - y * v i
    have k : ∀ i, (v i ^ 3 - B * v i) ^ 2 = v i ^ 6 - 2 * B * v i ^ 4 + B ^ 2 * v i ^ 2 := fun i => by ring
    have : ∑ i, (v i ^ 3 - B * v i) ^ 2 = D - B ^ 2 := by
      simp only [k]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hv, hB']; ring
    rwa [this] at h
  have w1 : ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, (v q.1.1 * v q.1.2 ^ 2) ^ 2 = B - D := by
    have h := off_sum fun i j => (v i * v j ^ 2) ^ 2
    have k1 : ∑ i, (v i * v i ^ 2) ^ 2 = D := sum_congr rfl fun i _ => by ring
    have k2 : ∑ i, ∑ j, (v i * v j ^ 2) ^ 2 = B := by
      have : ∀ i j, (v i * v j ^ 2) ^ 2 = v i ^ 2 * v j ^ 4 := fun i j => by ring
      simp only [this, ← mul_sum]; rw [← sum_mul, hv, one_mul, hB']
    rw [k1, k2] at h; linarith
  have w0 : 0 ≤ B - D := by rw [← w1]; exact sum_nonneg fun _ _ => sq_nonneg _
  have N0 : 0 ≤ offN p a := sum_nonneg fun _ _ => sq_nonneg _
  have c2 : (s2 / (1 - p)) ^ 2 ≤ 2 * p / (1 - 2 * p) * (B - D) * (2 * ((1 - 2 * p) / (4 * p * (1 - p) ^ 2)) * offN p a) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun q : {q : Fin n × Fin n // q.1 ≠ q.2} => v q.1.1 * v q.1.2 ^ 2) fun q => Nm p a q.1.1 q.1.2
    rw [w1] at h
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    rw [offN]; field_simp; norm_num
  have U0' : 0 ≤ D - B ^ 2 := by
    have k : ∀ i, (v i ^ 3 - B * v i) ^ 2 = v i ^ 6 - 2 * B * v i ^ 4 + B ^ 2 * v i ^ 2 := fun i => by ring
    have : ∑ i, (v i ^ 3 - B * v i) ^ 2 = D - B ^ 2 := by
      simp only [k]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hv, hB']; ring
    rw [← this]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hc := two_cs U0' (mul_nonneg (by positivity) w0) (sum_nonneg fun i _ => sq_nonneg (Q1 p a i - y * v i)) (by positivity) c1 c2
  refine le_trans ?_ hc
  have h3 : k0 * (1 - T0 p / 2) * B - (B + 2 * p / (1 - 2 * p)) * (k0 - y) ≤ -(s1 + s2 / (1 - p)) := by
    rw [e1] at hm
    have h4 : s2 = (1 - p) * (s2 / (1 - p)) := by field_simp
    rw [h4, ← mul_add] at hm
    have := le_of_mul_le_mul_left hm hq
    linarith
  calc _ ≤ (-(s1 + s2 / (1 - p))) ^ 2 := pow_le_pow_left₀ hZ h3 2
    _ = _ := by ring
end
end Every.Band
