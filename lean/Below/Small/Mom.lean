import Below.Small.MomErr

/-! # The absolute moments of every odd degree -/
namespace Every.Band.Small
open Real Finset Every.Erasure Every.Erasure.Wide Every.Band.Copy Noise MeasureTheory
open scoped Nat
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

theorem dbl_pos : ∀ m, 0 < dbl m
  | 0 => one_pos
  | m + 1 => by rw [dbl]; have := dbl_pos m; positivity
theorem one_le_dbl : ∀ m, 1 ≤ dbl m
  | 0 => le_rfl
  | m + 1 => by rw [dbl]; have := one_le_dbl m; nlinarith [show (0 : ℝ) ≤ m by positivity]

/-- `(2 (m + j) - 1)!! ≤ σ^j (2 m - 1)!!`. -/
theorem dbl_ratio {σ : ℝ} (m : ℕ) : ∀ j : ℕ, (2 * (m + j) : ℝ) ≤ σ → dbl (m + j) ≤ σ ^ j * dbl m
  | 0, _ => by simp
  | j + 1, h => by
    push_cast at h
    have h1 := dbl_ratio (σ := σ) m j (by linarith)
    have h0 : (0 : ℝ) ≤ m + j := by positivity
    rw [← add_assoc, dbl, pow_succ]
    calc _ ≤ σ * (σ ^ j * dbl m) := mul_le_mul (by push_cast; linarith) h1 (dbl_pos _).le (by linarith)
      _ = _ := by ring

/-- The integral form. -/
theorem mom_raw (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (hh : 1 ≤ h) :
    |(Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - ∑ k ∈ range (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k)| ≤
      tu v s h * s ^ (h + 2) + 2004 * s ^ (h + 6) + s ^ (h - 1) * (0.0239 * s ^ 3) := by
  -- the largest coordinate
  have hne : (univ : Finset (Fin n)).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 => ?_; rw [h0, sum_empty] at hv; exact zero_ne_one hv
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |v i|) hne
  have hvm : ∀ i, |v i| ≤ |v j| := fun i => hj i (mem_univ i)
  have hm : 0 < |v j| := by
    by_contra h0
    have h1 : ∀ i, v i = 0 := fun i => abs_nonpos_iff.1 ((hvm i).trans (not_lt.1 h0))
    simp [h1] at hv
  have hM : |v j| ^ 2 ≤ 0.02 := by rw [sq_abs]; exact (hvs j).trans s1
  have T4 := Tl_int hv hm hvm ⟨j, rfl⟩ hM (by norm_num)
  have hD : ∑ i, v i ^ 6 ≤ s ^ 3 := by
    calc ∑ i, v i ^ 6 ≤ ∑ i, s * v i ^ 4 := sum_le_sum fun i _ => by
          rw [show v i ^ 6 = v i ^ 2 * v i ^ 4 by ring]; exact mul_le_mul_of_nonneg_right (hvs i) (by positivity)
      _ = s * B4 v := by rw [B4, mul_sum]
      _ = s ^ 3 := by rw [hB]; ring
  have D0 : 0 ≤ ∑ i, v i ^ 6 := sum_nonneg fun i _ => by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = √(π / 2) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact sqrt_pos.2 (by positivity)
  have q2 : q ^ 2 = π / 2 := by rw [hq]; exact sq_sqrt (by positivity)
  have kq : k0 = 1 / q := by
    have := k0_half2; rw [← hq] at this
    rw [← this, eq_div_iff q0.ne']
    have := pi_pos
    rw [mul_assoc, ← sq, q2]; field_simp
  have tq : tauM 0.02 = q * Jm 0.02 := by
    have h1 := tauM_eq (M := 0.02)
    rw [kq] at h1
    have hp := pi_pos
    have h2 : tauM 0.02 = π / 2 * (2 / π * tauM 0.02) := by field_simp
    rw [h2, h1, ← q2]; field_simp
  -- the three integrals
  have m1 := RC_mean v h
  have g1 : HI (fun t => ∑ k ∈ range (h + 2), (-1) ^ k * cc v k * (GR (h + 1 - k) t / t ^ (2 * (h + 1 - k)))) (∑ k ∈ range (h + 2), (-1) ^ k * cc v k * (q / dbl (h + 1 - k))) :=
    HI.sum _ fun k _ => by rw [hq]; exact HI.mul (GR_int (h + 1 - k)) _
  have e1 : HI (fun t => (-1) ^ (h + 1) * (Er v h t / t ^ (2 * h + 2))) (π / 2 / (2 * h + 1).factorial * (Ex fun x => |lin v x| ^ (2 * h + 1)) - ∑ k ∈ range (h + 2), (-1) ^ k * cc v k * (q / dbl (h + 1 - k))) := by
    refine (m1.sub g1).congr fun t ht => ?_
    rw [RC_id hs (by linarith) hB hvs hv hh, add_div, sum_div]
    have : ∀ k ∈ range (h + 2), (-1) ^ k * cc v k * ((t ^ 2) ^ k * GR (h + 1 - k) t) / t ^ (2 * h + 2) = (-1) ^ k * cc v k * (GR (h + 1 - k) t / t ^ (2 * (h + 1 - k))) := fun k hk => by
      have hk' : k ≤ h + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [show 2 * h + 2 = 2 * k + 2 * (h + 1 - k) by omega, pow_add, ← pow_mul]; field_simp
    rw [sum_congr rfl this, add_sub_cancel_left, mul_div_assoc]
  have b1 := ((Mo2.mul (tu v s h * s ^ (h + 2))).add (Mo10.mul (2.12 * s ^ (h + 6)))).add (HI.mul ⟨T4.1, rfl⟩ (s ^ (h - 1)))
  have b2 := b1.mul (-1)
  have pt : ∀ t, 0 < t → |(-1) ^ (h + 1) * (Er v h t / t ^ (2 * h + 2))| ≤ tu v s h * s ^ (h + 2) * Mo 2 t + 2.12 * s ^ (h + 6) * Mo 10 t + s ^ (h - 1) * (Tl |v j| v t / t ^ 4) := fun t ht => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos (by positivity : 0 < t ^ (2 * h + 2))]
    exact Er_pt hs hB hvs hv hm hvm hh ht
  have c1 := e1.le b1 fun t ht => (abs_le.1 (pt t ht)).2
  have c2 := b2.le e1 fun t ht => by have := (abs_le.1 (pt t ht)).1; linarith
  have c3 : ∫ t in Set.Ioi 0, Tl |v j| v t / t ^ 4 ≤ q * (0.0239 * s ^ 3) := by
    refine T4.2.trans ?_
    rw [tq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul Jm_small hD D0 (by norm_num)) q0.le
  have c4 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ s ^ (h - 1) by positivity)
  have c5 : 0 ≤ s ^ (h + 6) * q := by positivity
  rw [← hq] at c1 c2
  have e2 : (Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - ∑ k ∈ range (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k) =
      (π / 2 / (2 * h + 1).factorial * (Ex fun x => |lin v x| ^ (2 * h + 1)) - ∑ k ∈ range (h + 2), (-1) ^ k * cc v k * (q / dbl (h + 1 - k))) / q := by
    rw [sub_div, sum_div]
    congr 1
    · rw [kq, ← q2]; field_simp
    · refine sum_congr rfl fun k _ => ?_; field_simp
  rw [e2, abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_le]
  constructor <;> nlinarith

/-- Every odd absolute moment. `dbl m = (2 m - 1)!!`. -/
theorem mom (hs : 0 < s) (s1 : s ≤ 0.02) (hB : B4 v = s ^ 2) (hvs : ∀ i, v i ^ 2 ≤ s) (hv : ∑ i, v i ^ 2 = 1) {h : ℕ} (hh : 1 ≤ h) (hhs : 2 * h * s ≤ 1) :
    |(Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - (1 / dbl (h + 1) - B4 v / 12 / dbl (h - 1))| ≤ 0.058 * s ^ 3 / dbl (h - 2) := by
  have h1 := mom_raw hs s1 hB hvs hv hh
  have w0 := dbl_pos (h - 2)
  have hhs' : (2 * h : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs]; exact hhs
  -- `ω s^(h-1) ≤ 1`
  have w1 : s ^ (h - 1) * dbl (h - 2) ≤ 1 := by
    rcases Nat.lt_or_ge h 2 with h2 | h2
    · have : h = 1 := by omega
      subst this; simp [dbl]
    have r := dbl_ratio (σ := 1 / s) 0 (h - 2) (by push_cast [Nat.cast_sub h2]; linarith)
    rw [zero_add, dbl, mul_one] at r
    calc s ^ (h - 1) * dbl (h - 2) ≤ s ^ (h - 1) * (1 / s) ^ (h - 2) := mul_le_mul_of_nonneg_left r (by positivity)
      _ = s := by rw [show h - 1 = (h - 2) + 1 by omega, pow_succ, one_div, inv_pow]; field_simp
      _ ≤ 1 := by linarith
  -- the terms from the order three
  have e1 : ∑ k ∈ range (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k) = 1 / dbl (h + 1) - B4 v / 12 / dbl (h - 1) + ∑ k ∈ Ico 3 (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k) := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ h + 2), ← range_eq_Ico]
    simp only [sum_range_succ, sum_range_zero, cc0, cc1, cc2]
    rw [show h + 1 - 2 = h - 1 by omega, Nat.sub_zero]; ring
  have h2 : |∑ k ∈ Ico 3 (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k)| * dbl (h - 2) ≤ s ^ 3 * ∑ i ∈ Ico 3 (h + 2), |cc v i| * (1 / s) ^ i := by
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) w0.le).trans ?_
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_Ico.1 hk
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (dbl_pos _), div_mul_eq_mul_div, div_le_iff₀ (dbl_pos _)]
    have r := dbl_ratio (σ := 1 / s) (h + 1 - k) (k - 3) (by push_cast [Nat.cast_sub (by omega : k ≤ h + 1), Nat.cast_sub hk'.1]; linarith)
    rw [show h + 1 - k + (k - 3) = h - 2 by omega] at r
    refine (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans (le_of_eq ?_)
    rw [show (1 / s) ^ k = (1 / s) ^ (k - 3) * (1 / s) ^ 3 by rw [← pow_add]; congr 1; omega]; field_simp
  rw [e1] at h1
  have h3 := abs_add_le ((Ex fun x => |lin v x| ^ (2 * h + 1)) / (k0 * ((2 * h + 1)! : ℝ)) - (1 / dbl (h + 1) - B4 v / 12 / dbl (h - 1) + ∑ k ∈ Ico 3 (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k)))
    (∑ k ∈ Ico 3 (h + 2), (-1) ^ k * cc v k / dbl (h + 1 - k))
  rw [show ∀ a b c : ℝ, a - (b + c) + c = a - b by intros; ring] at h3
  rw [le_div_iff₀ w0]
  refine (mul_le_mul_of_nonneg_right (h3.trans (add_le_add_left h1 _)) w0.le).trans ?_
  have u0 := tu_nonneg hs hB hvs h
  have k1 : tu v s h * s ^ (h + 2) * dbl (h - 2) ≤ s ^ 3 * tu v s h := by
    calc _ = tu v s h * s ^ 3 * (s ^ (h - 1) * dbl (h - 2)) := by rw [show h + 2 = h - 1 + 3 by omega, pow_add]; ring
      _ ≤ tu v s h * s ^ 3 * 1 := mul_le_mul_of_nonneg_left w1 (by positivity)
      _ = _ := by ring
  have k2 : 2004 * s ^ (h + 6) * dbl (h - 2) ≤ 0.0004 * s ^ 3 := by
    have s4 : s ^ 4 ≤ 0.02 ^ 4 := pow_le_pow_left₀ hs.le s1 4
    calc _ = 2004 * s ^ 3 * s ^ 4 * (s ^ (h - 1) * dbl (h - 2)) := by rw [show h + 6 = h - 1 + 7 by omega, pow_add]; ring
      _ ≤ 2004 * s ^ 3 * s ^ 4 * 1 := mul_le_mul_of_nonneg_left w1 (by positivity)
      _ ≤ 2004 * s ^ 3 * 0.02 ^ 4 * 1 := by gcongr
      _ ≤ _ := by have : 0 < s ^ 3 := by positivity
                  norm_num; linarith
  have k3 : s ^ (h - 1) * (0.0239 * s ^ 3) * dbl (h - 2) ≤ 0.0239 * s ^ 3 := by
    calc _ = 0.0239 * s ^ 3 * (s ^ (h - 1) * dbl (h - 2)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) w1
  have e3 : s ^ 3 * tu v s h = 0.033 * s ^ 3 - s ^ 3 * ∑ i ∈ Ico 3 (h + 2), |cc v i| * (1 / s) ^ i := by rw [tu]; ring
  have : 0 < s ^ 3 := by positivity
  rw [add_mul, add_mul, add_mul]; linarith

end
end Every.Band.Small
