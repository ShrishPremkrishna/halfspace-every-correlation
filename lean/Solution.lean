import Challenge
import Band.First
import Below.Main
import Vote.Majority

/-! # The statements of `Challenge.lean` from the two theorems on low degrees

The definitions of the halfspace, the coefficients and the stability in the proof are those of `Challenge.lean` under other names. `Final.lean` puts in the two theorems. -/
namespace EveryCorrelation
open Real Finset

theorem comparison_of (h1 : firstTwoLevels) (h3 : firstFourLevels) : comparison := fun r h0 h n a t b hb =>
  Every.One.everyBound (Every.Band.levelOne_of_first h1) h3 r h0 h n a t b hb

theorem infimum_of (h : comparison) : infimum := fun r h0 h1 => by
  refine ⟨?_, fun c hc => ?_⟩
  · rintro s ⟨n, a, t, b, hb, rfl⟩
    exact (h r h0 h1 n a t b hb).le
  · exact ge_of_tendsto' (Vote.majorities_holds r h0 h1) fun m => hc ⟨_, _, _, _, Or.inl rfl, rfl⟩

/-- One bit: both sides are zero at `r = 0`. -/
theorem not_atZero : ¬ atZero := fun h => by
  have h1 := h 0 le_rfl one_pos 1 (fun _ => 1) 0 1 (Or.inl rfl)
  have h2 : stability 0 (half (fun _ : Fin 1 => (1 : ℝ)) 0 1) = 0 := by
    unfold stability
    refine Finset.sum_eq_zero fun A _ => ?_
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have e : mean (fun x => half (fun _ : Fin 1 => (1 : ℝ)) 0 1 x * ∏ i ∈ (∅ : Finset (Fin 1)), (if x i then (1 : ℝ) else -1)) = 0 := by
        rw [mean, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
        simp [half, Real.sign_of_neg]
      rw [e]; simp
    · rw [zero_pow hA.card_pos.ne', zero_mul]
  rw [h2, arcsin_zero, mul_zero] at h1
  exact lt_irrefl _ h1

end EveryCorrelation
