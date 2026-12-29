import Below.One.Join
import Erasure.Halfspace

/-! # Every correlation `0 < r < 1` from the three ranges

`HalfBound` for `0 < r ≤ 1/2`, `BandBound` (`Band/Main.lean`) for `1/2 ≤ r ≤ 9/10`, `halfspaceBound (9/10)` (`Wide/Join.lean`) above. -/
namespace Every.One
open Real Finset Noise Every.Erasure Band
noncomputable section

/-- The bound for every halfspace. -/
def EveryBound : Prop := ∀ r : ℝ, 0 < r → r < 1 → ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → 2 / π * arcsin r < stab r (threshold a s b)

theorem every_of (h : HalfBound) (g : BandBound) (w : ErasureStatement.halfspaceBound (9 / 10)) : EveryBound := fun r h0 h1 n a s b hb => by
  rcases le_total r (1 / 2) with h2 | h2
  · exact h r h0 h2 n a s b hb
  rcases le_total r (9 / 10) with h3 | h3
  · exact g r h2 h3 n a s b hb
  · exact w r h3 h1 n a s b hb

end
end Every.One
