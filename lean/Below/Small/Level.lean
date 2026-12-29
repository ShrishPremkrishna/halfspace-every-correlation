import Below.Small.Price
import Below.Small.ZB

/-! # The completion cost of one degree `k = 2 l + 1`: at most `s³ u₁ + s⁴ u₂` -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Band.Copy
open Every.Erasure.Wide (km)
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

def u1 (l : ℕ) : ℝ := cA l * ((2 * l + 1) ^ 3 / 9 * (50 / 47) ^ (2 * l + 3)) + cZ l * ((2 * l + 1) ^ 3 / 96)
def u2 (l : ℕ) : ℝ := cA l * (((2 * l + 1) * (2 * l + 3)) ^ 2 / 16 + (2 * l + 1) ^ 3 * (2 * l) / 9 * (50 / 47) ^ (2 * l + 3)) +
  cZ l * ((2 * l + 1) ^ 3 * (2 * l) / 96 + 0.027 * ((2 * l + 1) * (2 * l + 3)) ^ 2)

theorem JJ_Jn (N : ℕ) : One.JJ N = Jn N := by
  ext j; rw [mem_Jn, One.JJ, mem_filter, mem_range]; tauto

theorem sq_le_s (hs : 0 < s) (hB : B4 v = s ^ 2) (i : Fin n) : v i ^ 2 ≤ s := by
  have : (v i ^ 2) ^ 2 ≤ s ^ 2 := by
    rw [← hB, B4, ← pow_mul]; exact single_le_sum (f := fun i => v i ^ 4) (fun _ _ => by positivity) (mem_univ i)
  exact le_of_sq_le_sq this hs.le

theorem Ek_br (v : Fin n → ℝ) (k : ℕ) (F : Finset (Fin n) → ℝ) : Ek v k F = br v k F := rfl

/-- `z_S²`. -/
theorem zP_sq (hs : 0 < s) (hB : B4 v = s ^ 2) {N : ℕ} (hN : 2 * N * s ≤ 0.4) {θ : ℕ → ℝ} (h0 : ∀ j ∈ Jn N, 0 ≤ θ j) (h1 : ∀ j ∈ Jn N, θ j ≤ 1)
    {l : ℕ} (hl : 1 ≤ l) {S : Finset (Fin n)} (hS : S.card = 2 * l + 1) :
    zP v N θ S ^ 2 ≤ 1.5 * ((2 * l + 1) / 12) ^ 2 * aS v S ^ 2 + 3 * ((2 * l + 1) * (2 * l + 3) / 14.4 * s ^ 2) ^ 2 * YS v s S ^ 2 := by
  have h := zz_le hs hB (sq_le_s hs hB) hN (θ := θ) (by rwa [JJ_Jn]) (by rwa [JJ_Jn]) hl hS
  have e : zz v N θ S = zP v N θ S := by rw [zz, JJ_Jn, zS_zP v N θ (by omega)]
  rw [e] at h
  have a0 := aS_nonneg v S
  have Y0 := YS_nonneg (v := v) hs S
  have h2 : (if 2 ≤ l then (2 * l + 1) / 12 * aS v S else 0) ≤ (2 * l + 1) / 12 * aS v S := by split_ifs <;> first | exact le_rfl | positivity
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (h.trans (add_le_add_left h2 _)) 2
  rw [sq_abs] at h3
  refine h3.trans ?_
  have e2 : 1.5 * ((2 * (l : ℝ) + 1) / 12) ^ 2 * aS v S ^ 2 = 1.5 * ((2 * (l : ℝ) + 1) / 12 * aS v S) ^ 2 := by ring
  have e3 : 3 * ((2 * (l : ℝ) + 1) * (2 * l + 3) / 14.4 * s ^ 2) ^ 2 * YS v s S ^ 2 = 3 * ((2 * (l : ℝ) + 1) * (2 * l + 3) / 14.4 * s ^ 2 * YS v s S) ^ 2 := by ring
  rw [e2, e3]
  generalize (2 * (l : ℝ) + 1) * (2 * l + 3) / 14.4 * s ^ 2 * YS v s S = Z
  generalize (2 * (l : ℝ) + 1) / 12 * aS v S = A
  nlinarith [sq_nonneg (A - 2 * Z)]

theorem level (hE : ESquare) (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hv : ∑ i, v i ^ 2 = 1) {N : ℕ} (hN : 2 * N * s ≤ 0.4)
    {θ : ℕ → ℝ} (h0 : ∀ j ∈ Jn N, 0 ≤ θ j) (h1 : ∀ j ∈ Jn N, θ j ≤ 1) {l : ℕ} (hl : 1 ≤ l) (hlN : l < N) :
    Ek v (2 * l + 1) (fun S => pk (bst 1 N S.card) (gk 0.91 1.16 200 S.card) (Ev km (Tw s) (Rw s) v S - 1) (zP v N θ S)) ≤ s ^ 3 * u1 l + s ^ 4 * u2 l := by
  have hk : ((2 * l + 1 : ℕ) : ℝ) * s ≤ 0.4 := by
    have : ((2 * l + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : 2 * l + 1 ≤ 2 * N)
    nlinarith
  have hk' : (2 * l + 1 : ℝ) * s ≤ 0.4 := by push_cast at hk; exact hk
  have A0 := cA_pos l
  have Z0 := cZ_pos l
  set P : ℝ := (50 / 47) ^ (2 * l + 3) with hP
  have P0 : 0 < P := by positivity
  set C0 := cA l * (0.25 * ((2 * l + 1) * (2 * l + 3)) * s ^ 2) ^ 2 with hC0
  set C1 := cA l * (((2 * l + 1) / 3) ^ 2 * P) + cZ l * (1.5 * ((2 * l + 1) / 12) ^ 2) with hC1
  set C2 := cZ l * (3 * ((2 * l + 1) * (2 * l + 3) / 14.4 * s ^ 2) ^ 2) with hC2
  have c0 : 0 ≤ C0 := by positivity
  have c1 : 0 ≤ C1 := by positivity
  have c2 : 0 ≤ C2 := by positivity
  rw [Ek_br]
  have m : br v (2 * l + 1) (fun S => pk (bst 1 N S.card) (gk 0.91 1.16 200 S.card) (Ev km (Tw s) (Rw s) v S - 1) (zP v N θ S)) ≤
      br v (2 * l + 1) fun S => C0 * 1 + C1 * aS v S ^ 2 + C2 * YS v s S ^ 2 := br_mono fun S hS => by
    rw [hS]
    have a := mul_le_mul_of_nonneg_left (hE n v s hs s1 hB hv l S hl hS hk') A0
    have b := mul_le_mul_of_nonneg_left (zP_sq hs hB hN h0 h1 hl hS) Z0
    refine (price hl N _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
    rw [hC0, hC1, hC2]; ring
  refine m.trans ?_
  rw [br_add, br_add, br_mul, br_mul, br_mul]
  have q0 := mul_le_mul_of_nonneg_left (br_one hv (2 * l + 1)) c0
  have q1 := mul_le_mul_of_nonneg_left (br_a2 hB (sq_le_s hs hB) hv (2 * l + 1)) c1
  have q2 := mul_le_mul_of_nonneg_left (br_Y hs hB hv hk).2 c2
  refine (add_le_add (add_le_add q0 q1) q2).trans ?_
  have r : s ^ 3 * u1 l + s ^ 4 * u2 l - (C0 * 1 + C1 * (s ^ 2 * (((2 * l + 1 : ℕ) : ℝ) * s + ((2 * l + 1 : ℕ) : ℝ) * (((2 * l + 1 : ℕ) : ℝ) - 1) * s ^ 2)) + C2 * 1.85) =
      cZ l * s ^ 4 * ((2 * l + 1) * (2 * l + 3)) ^ 2 * (0.027 - 5.55 / 207.36) := by
    rw [hC0, hC1, hC2, u1, u2, ← hP]; push_cast; ring
  have r2 : 0 ≤ cZ l * s ^ 4 * ((2 * l + 1) * (2 * l + 3)) ^ 2 * (0.027 - 5.55 / 207.36) := by
    have : (0 : ℝ) ≤ 0.027 - 5.55 / 207.36 := by norm_num
    positivity
  linarith

end
end Every.Band.Small
