import Below.Price.Chk
import Below.Small.ScalB
import Below.Small.Dis

/-! # One level: `scal - a_j` is the scalar polynomial, the errors of the moments, the disagreement and the term of `x - κ` -/
namespace Every.Band.Price
open Real Finset Noise Every.Erasure Every.Band.Copy Every.Band.Small
open Every.Band.Dual (Hr lv)
open scoped Nat
def dq : ℕ → ℚ
  | 0 => 1
  | m + 1 => (2 * m + 1) * dq m
def Wq (m h : ℕ) : ℚ := dq m / (2 ^ (m - h) * ((m - h)! : ℕ))
/-- The Gaussian moments of the monomials of the expansion. -/
def gq (h k : ℕ) : ℚ := bif Nat.ble k (h + 1) then sg k / dq (h + 1 - k) else sg (h + 1) * dq (k - h - 1)
def sp (m : ℕ) (r : Pol) : Pol :=
  acc (2 * Wq m 0) 1 (tb 0 0) (sm (fun h => sm (fun k => acc (2 * sg (h + 1) * Wq m (h + 1) * gq (h + 1) k) 1 (tb 0 k)) 6) m
    (sm (fun l => acc (-2 * dq m * dq l) 1 (tb (2 * l + 1) (m - l))) (m + 1) (acc (dq m * dq m) 1 (tb (2 * m + 1) 0) (acc (-(dq m * dq m) / ((2 * m + 1)! : ℕ)) 1 (tb 0 0) r))))
def scp (m : ℕ) : Pol := sc.getD (m - 3) []
theorem sp_ok : ∀ m < 6, 3 ≤ m → isZ (sp m (acc (-1) 1 (scp m) [])) = true := by decide +kernel

noncomputable section
variable {n : ℕ} {v : Fin n → ℝ}

theorem dq_eq : ∀ m, ((dq m : ℚ) : ℝ) = dbl m
  | 0 => by simp [dq, dbl]
  | m + 1 => by rw [dq, dbl, ← dq_eq m]; push_cast; ring
theorem Wq_eq (m h : ℕ) : ((Wq m h : ℚ) : ℝ) = Wm m h := by rw [Wq, Wm, ← dq_eq]; push_cast; rfl

/-- The scalar polynomial, in the contractions. -/
theorem scp_eq (hv : ∑ i, v i ^ 2 = 1) {m : ℕ} (h3 : 3 ≤ m) (h5 : m ≤ 5) : ev (ps v) (scp m) =
    2 * Wm m 0 + ∑ h ∈ range m, ∑ k ∈ range 6, 2 * (-1) ^ (h + 1) * Wm m (h + 1) * (gq (h + 1) k : ℝ) * Cg v 0 k -
      ∑ l ∈ range (m + 1), 2 * dbl m * dbl l * Cg v (2 * l + 1) (m - l) + dbl m * dbl m * Cg v (2 * m + 1) 0 - dbl m * dbl m / ((2 * m + 1)! : ℝ) := by
  have h1 : ps v 1 = 1 := by simpa [ps] using hv
  have T := fun k h (hl : k + 2 * h ≤ 11) => tb_ok hv _ k h rfl hl
  have c := ev_isZ (p := ps v) _ (sp_ok m (by omega) h3)
  rw [sp, ev_acc h1, ev_sm (g := fun h => ∑ k ∈ range 6, 2 * (-1) ^ (h + 1) * Wm m (h + 1) * (gq (h + 1) k : ℝ) * Cg v 0 k) m _ fun h _ r => by
      rw [ev_sm (g := fun k => 2 * (-1) ^ (h + 1) * Wm m (h + 1) * (gq (h + 1) k : ℝ) * Cg v 0 k) 6 _ fun k hk r => by rw [ev_acc h1, ← T 0 k (by omega), h1, one_mul]; push_cast; rw [sg_eq, Wq_eq]],
    ev_sm (g := fun l => -(2 * dbl m * dbl l * Cg v (2 * l + 1) (m - l))) (m + 1) _ fun l hl r => by
      rw [ev_acc h1, ← T (2 * l + 1) (m - l) (by omega), h1, one_mul]; push_cast; rw [dq_eq, dq_eq]; ring,
    ev_acc h1, ev_acc h1, ev_acc h1, ev_nil, ← T 0 0 (by omega), ← T (2 * m + 1) 0 (by omega), Cg_00, h1, sum_neg_distrib] at c
  push_cast at c
  rw [dq_eq, Wq_eq, neg_div] at c
  linarith

theorem cc_eq (v : Fin n → ℝ) (k : ℕ) : Small.cc v k = Cg v 0 k := by rw [Cg_coeff, Small.cc]; simp

theorem Rm_fac (m l : ℕ) : Rm m l * ((2 * l + 1)! : ℝ) = 2 / π * (dbl m * dbl l) := by
  have h := dbl_fac l
  have h0 : (2 : ℝ) ^ l * (l ! : ℝ) ≠ 0 := by positivity
  rw [Rm_eq, Nat.factorial_succ]; push_cast; rw [← h]; field_simp

/-- The disagreement part of the level `2 m + 1`. -/
def DisM (f : Cube n → ℝ) (v : Fin n → ℝ) (m : ℕ) : ℝ := -2 * k0 * ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * AM f v h

theorem level {f : Cube n → ℝ} {x : ℝ} {η : ℕ → ℝ} (hv : ∑ i, v i ^ 2 = 1) (hf : ∀ i, Noise.coeff f {i} = x * v i) (hx : k0 ≤ x) {m : ℕ} (h3 : 3 ≤ m) (h5 : m ≤ 5)
    (M : ∀ h ∈ Icc 1 m, |(Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - ∑ k ∈ range 6, Small.cc v k * (gq h k : ℝ)| ≤ η h) :
    scal f v (2 * m + 1) - aj (2 * m + 1) ≤ 2 / π * (ev (ps v) (scp m) + 2 * ∑ h ∈ Icc 1 m, Wm m h * η h) + DisM f v m + 2 * k0 * (x - k0) * (Wm m 0 + dbl m * |Cg v 1 m|) := by
  have k00 : 0 < k0 := by unfold k0; positivity
  have pK : 0 < 2 / π := by positivity
  have hj : Odd (2 * m + 1) := ⟨m, rfl⟩
  have mean : (Ex fun y => f y * lin v y) = x := by
    rw [Ex_mul_lin, dot]
    have : ∀ i, v i * (Ex fun y => f y * Every.sg (y i)) = x * v i ^ 2 := fun i => by rw [← coeff_single, hf]; ring
    simp only [this]; rw [← mul_sum, hv, mul_one]
  -- the test against `f`
  have e1 : (Ex fun y => f y * Ph (2 * m + 1) (lin v y)) = k0 * (Wm m 0 * x) + k0 * ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * ((Ex fun y => |lin v y| ^ (2 * h + 1)) - AM f v h) := by
    have e0 : (fun y => f y * Ph (2 * m + 1) (lin v y)) = fun y => k0 * ∑ h ∈ range (m + 1), ((-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ)) * (f y * lin v y ^ (2 * h + 1)) := by
      funext y; rw [Ph_pow, mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun h _ => by ring
    rw [e0, Ex_mul_left, Ex_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), mul_add]
    congr 1
    · rw [Ex_mul_left]; simp [mean]
    · congr 1; refine sum_congr (by ext; simp) fun h _ => by rw [Ex_mul_left, mean_pow]
  have t1 : k0 * ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * (Ex fun y => |lin v y| ^ (2 * h + 1)) ≤
      2 / π * (∑ h ∈ Icc 1 m, ∑ k ∈ range 6, (-1) ^ h * Wm m h * (gq h k : ℝ) * Cg v 0 k + ∑ h ∈ Icc 1 m, Wm m h * η h) := by
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun h hh => ?_
    have w := Wm_pos m h
    have f0 : (0 : ℝ) < ((2 * h + 1)! : ℝ) := by positivity
    have b := abs_le.1 (M h hh)
    obtain ⟨X, hX⟩ : ∃ X, X = (Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) := ⟨_, rfl⟩
    have hX' : (Ex fun x => |lin v x| ^ (2 * h + 1)) = k0 * X * ((2 * h + 1)! : ℝ) := by rw [hX]; field_simp
    rw [← hX] at b
    have e : ∑ k ∈ range 6, (-1) ^ h * Wm m h * (gq h k : ℝ) * Cg v 0 k = Wm m h * ((-1) ^ h * ∑ k ∈ range 6, Small.cc v k * (gq h k : ℝ)) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by rw [cc_eq]; ring
    have e2 : k0 * ((-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * (k0 * X * ((2 * h + 1)! : ℝ))) = 2 / π * (Wm m h * ((-1) ^ h * X)) := by
      rw [← k0_sq]; field_simp
    rw [hX', e2, e, ← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ w.le) pK.le
    rcases neg_one_pow_eq_or ℝ h with c | c <;> rw [c] <;> linarith
  -- the test against `H`
  have e2 : ∑ S, Hr v S * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) S = 2 / π * ∑ l ∈ range (m + 1), dbl m * dbl l * Cg v (2 * l + 1) (m - l) := by
    rw [test_H hv, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← Rm_fac]; unfold br Cg; ring
  have e3 : (∑ S : Finset (Fin n) with S.card = 2 * m + 1, Hr v S ^ 2) = 2 / π * (dbl m * dbl m * Cg v (2 * m + 1) 0) := by
    have r : Rm m m = aj (2 * m + 1) := by rw [Rm, div_self (dbl_pos _).ne', mul_one]
    rw [lev_H, ← r, ← mul_assoc, ← Rm_fac]
    have : ∀ S, PowerSeries.coeff 0 (Cs v S) = 1 := fun S => (cS012 v S).1
    unfold br Cg; simp only [this]; ring
  have e4 : aj (2 * m + 1) = 2 / π * (dbl m * dbl m / ((2 * m + 1)! : ℝ)) := by
    have r : Rm m m = aj (2 * m + 1) := by rw [Rm, div_self (dbl_pos _).ne', mul_one]
    have := Rm_fac m m; rw [r] at this
    rw [← mul_div_assoc, ← this]; field_simp
  -- the first degree
  have e5 : -2 * ∑ i, (Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) {i} = -(2 * k0 * (x - k0) * dbl m * Cg v 1 m) := by
    have h1 : ∀ i, Hr v {i} = k0 * v i := fun i => by simp [Hr]
    have e : ∀ i, -2 * ((Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) {i}) =
        -(2 * k0 * (x - k0) * dbl m) * (v i ^ 2 * PowerSeries.coeff m (Cs v {i})) := fun i => by
      rw [coeff_Ph hv hj, card_singleton, ite_eq_left (by omega), show 2 * m + 1 - 2 = 2 * m - 1 by omega, show (2 * m + 1 - 1) / 2 = m by omega, dbl_nat, hf, h1]
      norm_num; ring
    have e6 : Cg v 1 m = ∑ i, v i ^ 2 * PowerSeries.coeff m (Cs v {i}) := by rw [Cg, lv, powersetCard_one, sum_map]; simp
    rw [mul_sum, sum_congr rfl fun i _ => e i, ← mul_sum, e6]; ring
  have t5 : -(2 * k0 * (x - k0) * dbl m * Cg v 1 m) ≤ 2 * k0 * (x - k0) * (dbl m * |Cg v 1 m|) := by
    have a := mul_le_mul_of_nonneg_left (neg_le_abs (Cg v 1 m)) (show 0 ≤ 2 * k0 * (x - k0) * dbl m by have := dbl_pos m; have := sub_nonneg.2 hx; positivity)
    linarith
  -- together
  have q := scp_eq hv h3 h5
  have r1 : ∑ h ∈ range m, ∑ k ∈ range 6, 2 * (-1) ^ (h + 1) * Wm m (h + 1) * (gq (h + 1) k : ℝ) * Cg v 0 k = 2 * ∑ h ∈ Icc 1 m, ∑ k ∈ range 6, (-1) ^ h * Wm m h * (gq h k : ℝ) * Cg v 0 k := by
    rw [show Icc 1 m = Ico 1 (m + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum, add_comm 1 h]; exact sum_congr rfl fun k _ => by ring
  have r2 : ∑ l ∈ range (m + 1), 2 * dbl m * dbl l * Cg v (2 * l + 1) (m - l) = 2 * ∑ l ∈ range (m + 1), dbl m * dbl l * Cg v (2 * l + 1) (m - l) := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have r3 : ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * ((Ex fun y => |lin v y| ^ (2 * h + 1)) - AM f v h) =
      ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * (Ex fun y => |lin v y| ^ (2 * h + 1)) - ∑ h ∈ Icc 1 m, (-1) ^ h * Wm m h / ((2 * h + 1)! : ℝ) * AM f v h := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun h _ => by ring
  have r4 : k0 * (Wm m 0 * x) = 2 / π * Wm m 0 + k0 * (x - k0) * Wm m 0 := by rw [← k0_sq]; ring
  rw [r3, r4, mul_sub] at e1
  have e5' : -(2 * ∑ i, (Noise.coeff f {i} - Hr v {i}) * Noise.coeff (fun x => Ph (2 * m + 1) (lin v x)) {i}) = -(2 * k0 * (x - k0) * dbl m * Cg v 1 m) := by rw [← e5]; ring
  rw [r1, r2] at q
  unfold scal DisM
  rw [sub_eq_add_neg _ (2 * ∑ i, _), e5', e1, e2, e3, e4, q]
  linarith

end
end Every.Band.Price
