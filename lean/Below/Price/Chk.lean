import Below.Price.Tab

/-! # The table is right: `Cg v k h = ev (ps v) (tb k h)` for `k + 2 h ≤ 11` -/
namespace Every.Band.Price
open Finset Every.Band.Copy Every.Band.Small
def tb (k h : ℕ) : Pol := (tabs.getD k []).getD h []
def tq (r i : ℕ) : ℚ := (qs.getD r []).getD i 0
def sg (r : ℕ) : ℚ := bif Nat.beq (r % 2) 0 then 1 else -1
/-- The two recursions. -/
def chkK (k h : ℕ) : Bool := isZ (sm (fun r => sm (fun i => acc (sg r * tq (r + 1) i) (r + 1 + i) (tb (k - 1 - r) (h - i))) (h + 1)) k (acc (-k) 1 (tb k h) []))
def chkH (h : ℕ) : Bool := isZ (sm (fun i => acc (ms.getD i 0) (i + 1) (tb 0 (h - i))) (h + 1) (acc (-(h + 1)) 1 (tb 0 (h + 1)) []))
/-- The coefficients of `F_0`, `T_0`, orders below 6. -/
def fl : List ℚ := [1, 0, -1 / 12, -1 / 45, -11 / 3360, -19 / 56700]
def tl : List ℚ := [1, 1 / 3, 1 / 20, 1 / 252, 1 / 12960, -13 / 554400]
def dl' : List ℚ := [0, -1 / 6, -1 / 15, -11 / 840, -19 / 11340]

theorem qs_ok : (∀ r < 11, qs.getD (r + 1) [] = conv (qs.getD r []) (qs.getD 1 [])) ∧ qs.getD 0 [] = [1, 0, 0, 0, 0, 0] ∧ conv (qs.getD 1 []) fl = tl := by decide +kernel
theorem ms_ok : ∀ i < 5, (conv ms fl).getD i 0 = dl'.getD i 0 := by decide +kernel
theorem chkH_ok : ∀ h < 5, chkH h = true := by decide +kernel
theorem chkK_ok : ∀ k < 11, ∀ h < 6, k + 1 + 2 * h ≤ 11 → chkK (k + 1) h = true := by decide +kernel

noncomputable section
theorem rep_F : Rep fl F0s := fun i hi => by
  rw [cF]; interval_cases i <;> norm_num [fl, sum_range_succ, Nat.factorial]
theorem rep_T : Rep tl T0s := fun i hi => by
  rw [cT]; interval_cases i <;> norm_num [tl, sum_range_succ, Nat.factorial]

/-- A quotient of series is determined order by order. -/
theorem rep_div {N : ℕ} (hN : N ≤ 6) {l m : List ℚ} {f g : PowerSeries ℝ} (h : Rep m g) (h0 : m.getD 0 0 = 1)
    (e : ∀ i < N, PowerSeries.coeff i (f * g) = (((conv l m).getD i 0 : ℚ) : ℝ)) : ∀ i < N, PowerSeries.coeff i f = ((l.getD i 0 : ℚ) : ℝ) := by
  -- compare with the polynomial of `l`
  set p : PowerSeries ℝ := PowerSeries.mk fun i => ((l.getD i 0 : ℚ) : ℝ) with hp
  have hr : Rep l p := fun i _ => by rw [hp, PowerSeries.coeff_mk]
  have e2 := hr.mul h
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := (e i hi).trans (e2 i (by omega)).symm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ] at h1
    have h2 : ∑ x ∈ range i, PowerSeries.coeff x f * PowerSeries.coeff (i - x) g = ∑ x ∈ range i, PowerSeries.coeff x p * PowerSeries.coeff (i - x) g :=
      sum_congr rfl fun x hx => by have := mem_range.1 hx; rw [ih x this (by omega), hr x (by omega)]
    rw [h2, Nat.sub_self, h 0 (by norm_num), h0, Rat.cast_one, mul_one, mul_one] at h1
    rw [← hr i (by omega)]; linarith

theorem rep_Q : Rep (qs.getD 1 []) Qs := rep_div le_rfl rep_F (by rfl) fun i hi => by rw [QF, qs_ok.2.2]; exact rep_T i hi
theorem rep_pow : ∀ r ≤ 11, Rep (qs.getD r []) (Qs ^ r)
  | 0, _ => fun i hi => by
    rw [pow_zero, qs_ok.2.1, PowerSeries.coeff_one]; interval_cases i <;> norm_num
  | r + 1, hr => by rw [qs_ok.1 r (by omega), pow_succ]; exact (rep_pow r (by omega)).mul rep_Q
theorem tau_eq {r i : ℕ} (hr : r ≤ 11) (hi : i < 6) : tau r i = tq r i := rep_pow r hr i hi
theorem mu_eq : ∀ i < 5, mu i = ((ms.getD i 0 : ℚ) : ℝ) := rep_div (by norm_num) rep_F (by rfl) fun i hi => by
  rw [MF, ms_ok i hi, PowerSeries.coeff_derivative, rep_F (i + 1) (by omega)]
  interval_cases i <;> norm_num [fl, dl']

theorem sg_eq (r : ℕ) : (sg r : ℝ) = (-1) ^ r := by
  rw [sg]; rcases Nat.even_or_odd r with h | h
  · rw [Nat.even_iff.1 h, h.neg_one_pow]; simp
  · rw [Nat.odd_iff.1 h, h.neg_one_pow]; simp

variable {n : ℕ} {v : Fin n → ℝ}
theorem tb_ok (hv : ∑ i, v i ^ 2 = 1) : ∀ w k h, k + h = w → k + 2 * h ≤ 11 → Cg v k h = ev (ps v) (tb k h) := by
  have h1 : ps v 1 = 1 := by simpa [ps] using hv
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro k h hw hl
    rcases k with _ | k
    · rcases h with _ | h
      · rw [Cg_00, show tb 0 0 = [([], 1)] by rfl]; simp [ev, mon]
      have c := ev_isZ (p := ps v) _ (chkH_ok h (by omega))
      rw [ev_sm (g := fun i => mu i * (ps v (i + 1) * Cg v 0 (h - i))) (h + 1) _ fun i hi r => by
        rw [ev_acc h1, mu_eq i (by omega), ih (h - i) (by omega) 0 (h - i) (by omega) (by omega)], ← rec_h, ev_acc h1, ev_nil, h1] at c
      push_cast at c
      refine mul_left_cancel₀ (show (h : ℝ) + 1 ≠ 0 by positivity) ?_
      linarith
    · have c := ev_isZ (p := ps v) _ (chkK_ok k (by omega) h (by omega) hl)
      rw [ev_sm (g := fun r => ∑ i ∈ range (h + 1), (-1) ^ r * tau (r + 1) i * (ps v (r + 1 + i) * Cg v (k + 1 - 1 - r) (h - i))) (k + 1) _ fun r hr q => by
        rw [ev_sm (h + 1) _ fun i hi q => by
          rw [ev_acc h1, Rat.cast_mul, sg_eq, ← tau_eq (by omega) (by omega), ← ih (k + 1 - 1 - r + (h - i)) (by omega) (k + 1 - 1 - r) (h - i) rfl (by omega)]], ← rec_k, ev_acc h1, ev_nil, h1] at c
      push_cast at c
      refine mul_left_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity) ?_
      linarith
end
end Every.Band.Price
