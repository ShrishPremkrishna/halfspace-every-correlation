import Below.One.Every
import Band.Main
import Wide.Join

/-! # Every correlation, from the pieces of the groups A to D and the two theorems on low degrees -/
namespace Every.One
open Real Finset Noise Every.Erasure Every.Band

/-- `Three.Challenge.affine`, written out with mathlib alone, is `LevelThree` by unfolding. -/
theorem levelThree_of_text (h : ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → 7 / (3 * π) <
    ∑ A : Finset (Fin n) with A.card ≤ 3, ((∑ x : Fin n → Bool, (if ∑ i, a i * (if x i then (1 : ℝ) else -1) = s then b else
      Real.sign (∑ i, a i * (if x i then (1 : ℝ) else -1) - s)) * ∏ i ∈ A, (if x i then (1 : ℝ) else -1)) / (2 : ℝ) ^ n) ^ 2) : LevelThree := h

/-- The bound for every `0 < r < 1` from the parts. All of them are for `r < 1/2`. -/
theorem every_of_pieces (hT : TiltBound) (h6 : SixSmall) (h9 : UpperNine) (hs : NineShape) (hl : NineLarge) (hS : SmallTop) (hG : GridTop)
    (hL : LevelOne) (hC : LevelThree) : EveryBound :=
  every_of (half_of hT h6 h9 hs hl hS hG hL hC) (bandBound hL) ErasureStatement.halfspaces_ninetenths

end Every.One
