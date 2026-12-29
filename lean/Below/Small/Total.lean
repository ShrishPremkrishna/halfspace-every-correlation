import Below.Small.Series

/-! # The budget, divided by `B = s²`, grows with `s`: two endpoints -/
namespace Every.Band.Small
open Real Every.Erasure
noncomputable section

/-- Everything but `ξ`, over `s²`. -/
def bud (K k s : ℝ) : ℝ := 4 * 1.16 * 1.4 / (64 * 0.91 ^ 7) * 0.24 + 200 * 0.0001 ^ 2 + K * (0.86 * s + 13.65 * s ^ 2) + K * (s * (0.66 + 0.2802 * s)) +
  2 * k * (0.0412 / 6 * (0.06 + 240 * 729 * s ^ 4) + 0.09 * 2187 * s ^ 5) + 0.0013

theorem bud_mono {K K' k k' s c : ℝ} (hK : 0 ≤ K) (hk : 0 ≤ k) (hs : 0 ≤ s) (h1 : K ≤ K') (h2 : k ≤ k') (h3 : s ≤ c) : bud K k s ≤ bud K' k' c := by
  have : 0 ≤ K' := hK.trans h1
  have : 0 ≤ k' := hk.trans h2
  have : 0 ≤ c := hs.trans h3
  unfold bud; gcongr

theorem K_le : 2 / π ≤ 0.63663 := by rw [div_le_iff₀ pi_pos]; nlinarith [pi_gt_d6]
theorem k0_le' : k0 ≤ 0.798 := k0_lt.le

theorem bud_le {s : ℝ} (hs : 0 < s) (s1 : s ≤ 0.02) : bud (2 / π) k0 s < if s ≤ 0.002 then 0.056 else 0.073 := by
  have k00 : 0 ≤ k0 := by unfold k0; positivity
  split_ifs with h
  · refine (bud_mono (by positivity) k00 hs.le K_le k0_le' h).trans_lt ?_
    unfold bud; norm_num
  · refine (bud_mono (by positivity) k00 hs.le K_le k0_le' s1).trans_lt ?_
    unfold bud; norm_num

end
end Every.Band.Small
