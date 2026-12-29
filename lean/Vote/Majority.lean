import Vote.Kalai
import Vote.Coefficients
import Below.Copy.SecantSign

/-! # The stability of simple majorities tends to `(2/π) arcsin r`

The level weights are explicit, Wallis' product gives their limits, and the levels are dominated by `r ^ (2 k + 1)`. -/
noncomputable section
namespace EveryCorrelation.Vote
open Every Every.Noise Every.Erasure Real Finset Filter Topology

/-- The central binomial coefficient over its power of four. -/
def cb (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4 ^ j

lemma cb_step (j : ℕ) : 2 * ((j : ℝ) + 1) * cb (j + 1) = (2 * j + 1) * cb j := by
  have h : ((j : ℝ) + 1) * Nat.centralBinom (j + 1) = 2 * (2 * j + 1) * Nat.centralBinom j := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [cb, cb, pow_succ]
  field_simp
  linarith

/-- The weights in the limit. -/
lemma limit_weight (k : ℕ) : aj (2 * k + 1) = 2 / π / (2 * k + 1) * cb k := by
  induction k with
  | zero => simp [aj_one, cb]
  | succ k ih =>
    have h : cb (k + 1) = (2 * k + 1) * cb k / (2 * ((k : ℝ) + 1)) := by
      rw [eq_div_iff (by positivity)]; linarith [cb_step k]
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, aj_step, ih, h]
    push_cast
    field_simp
    ring

def ones (m : ℕ) : Fin (2 * m + 1) → ℝ := fun _ => 1
def share (m k : ℕ) : ℝ := (m.choose k : ℝ) ^ 2 / ((2 * m).choose (2 * k) : ℝ)

lemma rule_eq (m : ℕ) (x : Cube (2 * m + 1)) : rule (ones m) x = Real.sign (∑ i, e (x i)) := by
  simp only [rule, score, ones, one_mul]; rfl

lemma noTies (m : ℕ) : NoTies (ones m) := by
  intro x h
  have hs : score (ones m) x = ∑ i, e (x i) := by simp only [score, ones, one_mul]; rfl
  rw [hs, sum_falses] at h
  have : ((2 * m + 1 : ℕ) : ℝ) = ((2 * falses x : ℕ) : ℝ) := by push_cast at h ⊢; linarith
  have := Nat.cast_injective this
  omega

/-- The squared weight of the degree `2 k + 1`. -/
def weight (m k : ℕ) : ℝ := ∑ A ∈ lev (2 * m + 1) (2 * k + 1), coeff (rule (ones m)) A ^ 2

lemma coefficient {m k : ℕ} (hk : k ≤ m) {A : Finset (Fin (2 * m + 1))} (hA : A.card = 2 * k + 1) :
    coeff (rule (ones m)) A = (core m k).coeff m / 4 ^ m := by
  have h : ∑ x : Cube (2 * m + 1), rule (ones m) x * walsh A x = 2 * (core m k).coeff m := by
    rw [← sum_sign hk hA]
    exact sum_congr rfl fun x _ => by rw [rule_eq]; rfl
  rw [coeff, Ex, h, pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp

lemma weight_eq {m k : ℕ} (hk : k ≤ m) : weight m k = (2 * m + 1) * cb m ^ 2 / (2 * k + 1) * share m k := by
  rw [weight, sum_congr rfl fun A hA => by rw [coefficient hk (mem_lev.1 hA)], sum_const, lev, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD : (0 : ℝ) < (2 * m).choose (2 * k) := by exact_mod_cast Nat.choose_pos (by omega)
  have hN : ((2 * m + 1 : ℕ) : ℝ) * (2 * m).choose (2 * k) = (2 * m + 1).choose (2 * k + 1) * ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (2 * m) (2 * k)
  have hq := middle hk
  have hq' : (core m k).coeff m = (-1) ^ k * (2 * m).choose m * m.choose k / (2 * m).choose (2 * k) := by
    rw [eq_div_iff hD.ne', ← hq]; ring
  have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hN' : ((2 * m + 1).choose (2 * k + 1) : ℝ) = (2 * m + 1) * (2 * m).choose (2 * k) / (2 * k + 1) := by
    rw [eq_div_iff (by positivity)]; push_cast at hN; linarith
  rw [hN', hq', share, cb, Nat.centralBinom_eq_two_mul_choose]
  simp only [div_pow, mul_pow, hs, one_mul]
  field_simp

lemma wallis (m : ℕ) : (2 * m + 1) * cb m ^ 2 = (Real.Wallis.W m)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  induction m with
  | zero => norm_num [cb, Real.Wallis.W]
  | succ m ih =>
    have h := cb_step m
    have h' : cb (m + 1) = (2 * m + 1) * cb m / (2 * ((m : ℝ) + 1)) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [Real.Wallis.W_succ, h']
    refine Eq.trans ?_ ih
    push_cast
    field_simp
    ring

lemma first_limit : Tendsto (fun m : ℕ => (2 * m + 1) * cb m ^ 2) atTop (𝓝 (2 / π)) := by
  simp only [wallis]
  have h := Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  rwa [inv_div] at h

lemma share_step {m k : ℕ} (hk : k < m) :
    share m (k + 1) = share m k * ((2 * k + 1) / (k + 1) * (1 / 2 + 1 / 2 * (1 / (2 * (m : ℝ) - 2 * k - 1)))) := by
  have h₁ : ((m.choose (k + 1) : ℝ)) * (k + 1) = m.choose k * (m - k) := by
    have := Nat.choose_succ_right_eq m k
    rw [← Nat.cast_sub hk.le]; exact_mod_cast this
  have h₂ : (((2 * m).choose (2 * k + 1) : ℝ)) * (2 * k + 1) = (2 * m).choose (2 * k) * (2 * m - 2 * k) := by
    have := Nat.choose_succ_right_eq (2 * m) (2 * k)
    have e : (2 * (m : ℝ) - 2 * k) = ((2 * m - 2 * k : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]; exact_mod_cast this
  have h₃ : (((2 * m).choose (2 * (k + 1)) : ℝ)) * (2 * k + 2) = (2 * m).choose (2 * k + 1) * (2 * m - 2 * k - 1) := by
    have := Nat.choose_succ_right_eq (2 * m) (2 * k + 1)
    have e : (2 * (m : ℝ) - 2 * k - 1) = ((2 * m - (2 * k + 1) : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]; exact_mod_cast this
  have hd : (0 : ℝ) < (2 * m).choose (2 * k) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have p₁ : (0 : ℝ) < m - k := by linarith
  have p₂ : (0 : ℝ) < 2 * m - 2 * k - 1 := by linarith
  have e₁ : (m.choose (k + 1) : ℝ) = m.choose k * (m - k) / (k + 1) := by rw [eq_div_iff (by positivity)]; exact h₁
  have e₂ : ((2 * m).choose (2 * k + 1) : ℝ) = (2 * m).choose (2 * k) * (2 * m - 2 * k) / (2 * k + 1) := by
    rw [eq_div_iff (by positivity)]; exact h₂
  have e₃ : ((2 * m).choose (2 * (k + 1)) : ℝ) = (2 * m).choose (2 * k) * (2 * m - 2 * k) / (2 * k + 1) * (2 * m - 2 * k - 1) / (2 * k + 2) := by
    rw [eq_div_iff (by positivity), ← e₂]; exact h₃
  have e₄ : (2 * (m : ℝ) - 2 * k) = 2 * (m - k) := by ring
  have e₅ : 1 / 2 + 1 / 2 * (1 / (2 * (m : ℝ) - 2 * k - 1)) = (m - k) / (2 * m - 2 * k - 1) := by
    rw [eq_div_iff p₂.ne']
    linear_combination (1 / 2) * one_div_mul_cancel p₂.ne'
  rw [share, share, e₁, e₃, e₅, e₄]
  field_simp

lemma share_limit (k : ℕ) : Tendsto (fun m => share m k) atTop (𝓝 (cb k)) := by
  induction k with
  | zero => simp [share, cb]
  | succ k ih =>
    have hz : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ) - 2 * k - 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      refine (tendsto_atTop_add_const_right atTop (-(2 * (k : ℝ) + 1)) h).congr fun m => by ring
    have h := ih.mul (((hz.const_mul (1 / 2)).const_add (1 / 2)).const_mul ((2 * (k : ℝ) + 1) / (k + 1)))
    have hv : cb k * ((2 * (k : ℝ) + 1) / (k + 1) * (1 / 2 + 1 / 2 * 0)) = cb (k + 1) := by
      have := cb_step k
      rw [mul_zero, add_zero]
      field_simp
      linarith
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    exact (share_step hm).symm

lemma weight_limit (k : ℕ) : Tendsto (fun m => weight m k) atTop (𝓝 (aj (2 * k + 1))) := by
  have h := (first_limit.div_const (2 * (k : ℝ) + 1)).mul (share_limit k)
  rw [← limit_weight] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (weight_eq hm).symm

lemma weight_le (m k : ℕ) : weight m k ≤ 1 := by
  have h : ∑ A : Finset (Fin (2 * m + 1)), coeff (rule (ones m)) A ^ 2 = 1 := by
    rw [sum_congr rfl fun A _ => sq _, ← parseval]
    have h1 (x : Cube (2 * m + 1)) : rule (ones m) x * rule (ones m) x = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero _ (noTies m x) with hx | hx <;> norm_num [rule, hx]
    simp only [h1, Ex, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast; field_simp
  rw [← h, weight]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma weight_big {m k : ℕ} (h : m < k) : weight m k = 0 := by
  rw [weight, lev, powersetCard_eq_empty.2 (by simp only [card_univ, Fintype.card_fin]; omega), sum_empty]

lemma stab_eq (m : ℕ) (r : ℝ) : HasSum (fun k => r ^ (2 * k + 1) * weight m k) (stab r (rule (ones m))) := by
  have e : stab r (rule (ones m)) = ∑ k ∈ range (m + 1), r ^ (2 * k + 1) * weight m k := by
    rw [stab, sum_levels, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_odd (F := fun j => ∑ A ∈ lev (2 * m + 1) j, r ^ A.card * coeff (rule (ones m)) A ^ 2)]
    · refine sum_congr rfl fun k _ => ?_
      rw [weight, mul_sum]
      exact sum_congr rfl fun A hA => by rw [mem_lev.1 hA]
    · intro j hj
      refine sum_eq_zero fun A hA => ?_
      rw [coeff_odd (fun x => flip_rule (ones m) x) (by rwa [mem_lev.1 hA]), sq, mul_zero, mul_zero]
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [weight_big (by simpa using hk), mul_zero]

theorem majorities_holds : majorities := by
  intro r hr hu
  have g : HasSum (fun k : ℕ => r ^ (2 * k + 1) * aj (2 * k + 1)) (2 / π * arcsin r) := by
    have h := (Every.Band.Copy.aj_sum' hr hu.le).mul_left r
    have e : r * (Every.Erasure.G r / r) = 2 / π * arcsin r := by rw [Every.Erasure.G]; field_simp
    rw [← e]
    exact h.congr_fun fun k => by rw [pow_succ, pow_mul]; ring
  have hs : Summable fun k : ℕ => r ^ (2 * k + 1) := by
    have h := (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r ^ 2 < 1)).mul_right r
    exact h.congr fun k => by rw [pow_succ r (2 * k), pow_mul]
  have h : Tendsto (fun m => stab r (rule (ones m))) atTop (𝓝 (2 / π * arcsin r)) := by
    rw [← g.tsum_eq]
    simp only [← (stab_eq _ r).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hs (fun k => (weight_limit k).const_mul _) ?_
    refine Eventually.of_forall fun m k => ?_
    have h₀ : 0 ≤ weight m k := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (weight_le m k)
  refine h.congr fun m => ?_
  rw [← half_eq (ones m) (noTies m)]
  rfl

/-- Equal weights reach the constant in the limit. -/
theorem condorcetLimit_holds : condorcetLimit := by
  have h := ((majorities_holds (1 / 3) (by norm_num) (by norm_num)).const_mul (3 / 4)).const_add (3 / 4)
  rw [show 3 / 4 + 3 / 4 * (2 / π * arcsin (1 / 3)) = guilbaud by rw [guilbaud]; ring] at h
  refine h.congr fun m => ?_
  have k := kalai _ (noTies m)
  rw [← half_eq _ (noTies m)] at k
  exact k.symm

theorem condorcetSharp_of (h : comparison) : condorcetSharp := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro p ⟨n, a, ha, rfl⟩
    exact (condorcet_of h n a ha).le
  · exact ge_of_tendsto' condorcetLimit_holds fun m => hb ⟨_, _, noTies m, rfl⟩

end EveryCorrelation.Vote
