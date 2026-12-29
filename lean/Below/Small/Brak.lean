import Below.Small.CoefS
import Band.Dual.Signed.Collide
import Band.Dual.Norms.Draw

/-! # The bracket `[h]_k`: independent draws of the law `v_i²`, zero on collisions -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Dual Every.Band.Dual.Sig
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

/-- `[h]_k`. -/
def br (v : Fin n → ℝ) (k : ℕ) (h : Finset (Fin n) → ℝ) : ℝ := (k ! : ℝ) * lv k fun S => (∏ i ∈ S, v i ^ 2) * h S

theorem br_mono {k : ℕ} {h g : Finset (Fin n) → ℝ} (H : ∀ S : Finset (Fin n), S.card = k → h S ≤ g S) : br v k h ≤ br v k g :=
  mul_le_mul_of_nonneg_left (lv_mono fun S hS => mul_le_mul_of_nonneg_left (H S hS) (prod_nonneg fun _ _ => sq_nonneg _)) (by positivity)
theorem br_congr {k : ℕ} {h g : Finset (Fin n) → ℝ} (H : ∀ S : Finset (Fin n), S.card = k → h S = g S) : br v k h = br v k g :=
  le_antisymm (br_mono fun S hS => (H S hS).le) (br_mono fun S hS => (H S hS).ge)
theorem br_add (k : ℕ) (h g : Finset (Fin n) → ℝ) : br v k (fun S => h S + g S) = br v k h + br v k g := by
  simp only [br, lv, mul_add, sum_add_distrib]
theorem br_sub (k : ℕ) (h g : Finset (Fin n) → ℝ) : br v k (fun S => h S - g S) = br v k h - br v k g := by
  simp only [br, lv, mul_sub, sum_sub_distrib]
theorem br_mul (k : ℕ) (c : ℝ) (h : Finset (Fin n) → ℝ) : br v k (fun S => c * h S) = c * br v k h := by
  simp only [br, lv, mul_sum]; exact sum_congr rfl fun S _ => by ring
theorem br_sum {ι : Type*} (I : Finset ι) (k : ℕ) (h : ι → Finset (Fin n) → ℝ) : br v k (fun S => ∑ i ∈ I, h i S) = ∑ i ∈ I, br v k (h i) := by
  simp only [br, lv, mul_sum]; rw [sum_comm]
theorem br_nonneg {k : ℕ} {h : Finset (Fin n) → ℝ} (H : ∀ S : Finset (Fin n), S.card = k → 0 ≤ h S) : 0 ≤ br v k h := by
  have := br_mono (v := v) (k := k) (h := fun _ => 0) (g := h) H
  simpa [br, lv] using this

/-- The weighted squares of `H` in the degree `2 l + 1`. -/
theorem Hr_br (v : Fin n → ℝ) (l : ℕ) (h : Finset (Fin n) → ℝ) :
    ∑ S ∈ powersetCard (2 * l + 1) univ, Hr v S ^ 2 * h S = Erasure.aj (2 * l + 1) * br v (2 * l + 1) h := by
  rw [aj_era, br, ← mul_assoc, gsq, lv, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [Hr_odd hS, prod_pow]
  have : ((-1 : ℝ) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (k0 * ((2 * l - 1)‼ : ℕ) * ∏ i ∈ S, v i) ^ 2 * h S * this

theorem br_one (hv : ∑ i, v i ^ 2 = 1) (k : ℕ) : br v k (fun _ => 1) ≤ 1 := by
  have := draw0 (c := fun i => v i ^ 2) (fun i => sq_nonneg _) k
  rw [hv, one_pow] at this
  simpa [br] using this

theorem br_one_nonneg (k : ℕ) : 0 ≤ br v k (fun _ => 1) := br_nonneg fun _ _ => zero_le_one

theorem br_one_ge (hv : ∑ i, v i ^ 2 = 1) (k : ℕ) : 1 - k * (k - 1) / 2 * B4 v ≤ br v k (fun _ => 1) := by
  have := QQ_ge (b := fun i => v i ^ 2) (fun i => sq_nonneg _) hv k
  rw [show ∑ i, (v i ^ 2) ^ 2 = B4 v from sum_congr rfl fun i _ => by ring] at this
  simpa [br, lv, QQ] using this

theorem six_le (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) : ∑ i, (v i ^ 2) ^ 2 * v i ^ 2 ≤ s ^ 3 := by
  calc _ ≤ ∑ i, s * v i ^ 4 := sum_le_sum fun i _ => by
        rw [show (v i ^ 2) ^ 2 * v i ^ 2 = v i ^ 2 * v i ^ 4 by ring]; exact mul_le_mul_of_nonneg_right (hvs i) (by positivity)
    _ = s * B4 v := by rw [B4, mul_sum]
    _ = s ^ 3 := by rw [hB]; ring

/-- `[a²]_k ≤ B r_k²`. -/
theorem br_a2 (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) (k : ℕ) :
    br v k (fun S => aS v S ^ 2) ≤ s ^ 2 * (k * s + k * (k - 1) * s ^ 2) := by
  have h := draw2 (c := fun i => v i ^ 2) (b := fun i => v i ^ 2) (fun i => sq_nonneg _) (fun i => sq_nonneg _) k
  have h1 : ∑ i, v i ^ 2 * v i ^ 2 = s ^ 2 := by rw [← hB, B4]; exact sum_congr rfl fun i _ => by ring
  rw [hv, one_pow, one_pow, h1] at h
  have h2 := mul_le_mul_of_nonneg_left (six_le hB hvs) (show (0 : ℝ) ≤ k by positivity)
  exact h.trans (by linarith)

/-- `[a]_k` from below. -/
theorem br_a (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) (k : ℕ) :
    (k + 1) * s ^ 2 * (1 - k * s - k * (k - 1) / 2 * s ^ 2) ≤ br v (k + 1) (aS v) := by
  have h := MM_ge (b := fun i => v i ^ 2) (fun i => sq_nonneg _) hv k
  have h1 : ∑ i, (v i ^ 2) ^ 2 = s ^ 2 := by rw [← hB, B4]; exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (v i ^ 2) ^ 3 ≤ s ^ 3 := (sum_congr rfl fun i _ => by ring).trans_le (six_le hB hvs)
  have h3 := mark_one (fun i => v i ^ 2) k
  rw [h1] at h
  have h4 : br v (k + 1) (aS v) = (k + 1) * MM (fun i => v i ^ 2) k := by rw [← h3]; rfl
  have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ k by positivity)
  have h6 := mul_le_mul_of_nonneg_left (h.trans' (sub_le_sub_left h5 _)) (show (0 : ℝ) ≤ k + 1 by positivity)
  rw [h4]; refine le_trans (le_of_eq ?_) h6; ring

/-- The common bound of all the coefficients: `|c_{S h}| ≤ s^h Y_S`, `h ≥ 1`. -/
def YS (v : Fin n → ℝ) (s : ℝ) (S : Finset (Fin n)) : ℝ := exp 0.11 * PS v s S - 1

theorem YS_nonneg (hs : 0 < s) (S : Finset (Fin n)) : 0 ≤ YS v s S := by
  have h1 := one_le_PS (v := v) hs S
  have h2 : 1 ≤ exp 0.11 := one_le_exp (by norm_num)
  unfold YS; nlinarith

/-- A product over the draws. -/
theorem br_prod {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) (k : ℕ) : br v k (fun S => ∏ i ∈ S, g i) ≤ (∑ i, v i ^ 2 * g i) ^ k := by
  have h := draw0 (c := fun i => v i ^ 2 * g i) (fun i => mul_nonneg (sq_nonneg _) (hg i)) k
  simpa only [br, prod_mul_distrib] using h

theorem e11 : exp 0.11 ≤ 1.1163 ∧ exp 0.22 ≤ 1.2461 := by
  have h1 := Real.exp_bound' (x := 0.11) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  have h2 := Real.exp_bound' (x := 0.22) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

/-- `[Y]_k ≤ 0.4`, `[Y²]_k ≤ 1.85`, for `k s ≤ 0.4`. -/
theorem br_Y (hs : 0 < s) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {k : ℕ} (hk : k * s ≤ 0.4) :
    br v k (YS v s) ≤ 0.4 ∧ br v k (fun S => YS v s S ^ 2) ≤ 1.85 := by
  have h1 : ∑ i, v i ^ 2 * v i ^ 2 = s ^ 2 := by rw [← hB, B4]; exact sum_congr rfl fun i _ => by ring
  have k0 : (0 : ℝ) ≤ k := by positivity
  have p1 : br v k (PS v s) ≤ 1.1736 := by
    refine (br_prod (fun i => by positivity) k).trans ?_
    have e : ∑ i, v i ^ 2 * (1 + 0.4 * (v i ^ 2 / s)) = 1 + 0.4 * s := by
      have : ∀ i, v i ^ 2 * (1 + 0.4 * (v i ^ 2 / s)) = v i ^ 2 + 0.4 / s * (v i ^ 2 * v i ^ 2) := fun i => by ring
      simp only [this]; rw [sum_add_distrib, ← mul_sum, hv, h1]; field_simp
    rw [e]
    calc (1 + 0.4 * s) ^ k ≤ exp (0.4 * s) ^ k := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (0.4 * s)]) k
      _ = exp (0.4 * (k * s)) := by rw [← exp_natCast_mul]; congr 1; ring
      _ ≤ exp 0.16 := exp_le_exp.2 (by linarith)
      _ ≤ _ := by
        have h2 := Real.exp_bound' (x := 0.16) (by norm_num) (by norm_num) (n := 4) (by norm_num)
        norm_num [sum_range_succ, Nat.factorial] at h2 ⊢; linarith
  have p2 : br v k (fun S => PS v s S ^ 2) ≤ 1.4684 := by
    have e0 : ∀ S : Finset (Fin n), PS v s S ^ 2 = ∏ i ∈ S, (1 + 0.4 * (v i ^ 2 / s)) ^ 2 := fun S => (prod_pow _ _ _).symm
    simp only [e0]
    refine (br_prod (fun i => by positivity) k).trans ?_
    have x1 : ∀ i, v i ^ 2 / s ≤ 1 := fun i => (div_le_one hs).2 (by
      have : (v i ^ 2) ^ 2 ≤ s ^ 2 := by
        rw [← hB, B4, ← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
      exact le_of_sq_le_sq this hs.le)
    have e : ∑ i, v i ^ 2 * (1 + 0.4 * (v i ^ 2 / s)) ^ 2 ≤ 1 + 0.96 * s := by
      have : ∀ i ∈ (univ : Finset (Fin n)), v i ^ 2 * (1 + 0.4 * (v i ^ 2 / s)) ^ 2 ≤ v i ^ 2 + 0.96 / s * (v i ^ 2 * v i ^ 2) := fun i _ => by
        have x0 : 0 ≤ v i ^ 2 / s := by positivity
        have h2 : (1 + 0.4 * (v i ^ 2 / s)) ^ 2 ≤ 1 + 0.96 * (v i ^ 2 / s) := by nlinarith [x1 i]
        refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg (v i))).trans (le_of_eq ?_); ring
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_add_distrib, ← mul_sum, hv, h1]; field_simp
    calc _ ≤ (1 + 0.96 * s) ^ k := pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) e k
      _ ≤ exp (0.96 * s) ^ k := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (0.96 * s)]) k
      _ = exp (0.96 * (k * s)) := by rw [← exp_natCast_mul]; congr 1; ring
      _ ≤ exp 0.384 := exp_le_exp.2 (by linarith)
      _ ≤ _ := by
        have h2 := Real.exp_bound' (x := 0.384) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        norm_num [sum_range_succ, Nat.factorial] at h2 ⊢; linarith
  constructor
  · have e : br v k (YS v s) = exp 0.11 * br v k (PS v s) - br v k fun _ => 1 := by rw [← br_mul, ← br_sub]; rfl
    have q := br_one_ge hv k
    rw [hB] at q
    have q2 : k * (k - 1) / 2 * s ^ 2 ≤ 0.08 := by nlinarith [mul_nonneg k0 hs.le, mul_nonneg k0 (sq_nonneg s)]
    have q3 := mul_le_mul e11.1 p1 (br_nonneg fun S _ => zero_le_one.trans (one_le_PS hs S)) (by norm_num)
    rw [e]; norm_num at q3 q2 ⊢; linarith
  · have h2 : br v k (fun S => YS v s S ^ 2) ≤ br v k fun S => exp 0.22 * PS v s S ^ 2 := br_mono fun S _ => by
      have h3 := YS_nonneg (v := v) hs S
      have h4 : YS v s S ≤ exp 0.11 * PS v s S := by unfold YS; linarith
      refine (pow_le_pow_left₀ h3 h4 2).trans (le_of_eq ?_)
      rw [mul_pow, ← exp_natCast_mul]; norm_num
    rw [br_mul] at h2
    have q3 := mul_le_mul e11.2 p2 (br_nonneg fun S _ => sq_nonneg _) (by norm_num)
    norm_num at q3 ⊢; linarith

end
end Every.Band.Small
